/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Hopcroft–Kerr (1971) Bilinear Tensor Rank Core

This module builds the algebraic foundation for exact **bilinear tensor rank** (also known as
*multiplicative complexity* of bilinear maps) over arbitrary commutative semirings and fields,
following:

- **Volker Strassen**, *"Gaussian elimination is not optimal"*, *Numerische Mathematik*
  13(4):354–356 (1969), `doi:10.1007/bf02165411`, and
- **J. E. Hopcroft & L. R. Kerr**, *"On Minimizing the Number of Multiplications Necessary for
  Matrix Multiplication"*, *SIAM Journal on Applied Mathematics* 20(1):30–36 (1971),
  `doi:10.1137/0120004`.

## Main Definitions & Structural Theorems

1. **3-Tensors, Bilinear Maps, and Exact Bilinear Rank (`Tensor3`, `rankOneTensor3`,
   `HasBilinearDecomp`, `bilinearRank`):**
   - A 3-tensor `T : Tensor3 F a b c` is a coordinate array `Fin a → Fin b → Fin c → F`,
     equivalently a bilinear map `evalBilinear T : (Fin a → F) → (Fin b → F) → (Fin c → F)` or a
     trilinear form `evalTrilinear T : (Fin a → F) → (Fin b → F) → (Fin c → F) → F`.
   - `HasBilinearDecomp T r` asserts that `T` is a sum of `r` rank-1 3-tensors
     `u_t ⊗ v_t ⊗ w_t`, equivalently that `evalBilinear T x y` is a linear combination of `r`
     bilinear products `(u_t · x) * (v_t · y)` (`hasBilinearDecomp_iff_evalBilinear`).
   - Every finite 3-tensor has a decomposition of rank at most `a * b`, `b * c`, and `a * c`,
     so `bilinearRank T := Nat.find (exists_hasBilinearDecomp T)` is unconditionally well-defined
     with exact characterizations `bilinearRank_le_iff` and `le_bilinearRank_iff`.
2. **Matrix-Multiplication Tensor `matMulTensor F m k n` (`⟨m, k, n⟩`):**
   - Defined over any `[CommSemiring F]` via `Fin (m * k) → Fin (k * n) → Fin (m * n) → F`
     encoding `C = A * B` (`evalBilinear_matMulTensor`, `evalTrilinear_matMulTensor_eq_trace`).
   - **Submultiplicativity under Kronecker product (`bilinearRank_kron_le`,
     `matMulTensor_kron_rank_le`):**
     `R(T₁ ⊗ T₂) ≤ R(T₁) · R(T₂)` and `R(⟨m₁ m₂, k₁ k₂, n₁ n₂⟩) ≤ R(⟨m₁, k₁, n₁⟩) · R(⟨m₂, k₂, n₂⟩)`.
   - **Cyclic & Transpose Symmetry (`matMulTensor_cyclic_rank`, `matMulTensor_transpose_rank`):**
     `R(⟨m, k, n⟩) = R(⟨k, n, m⟩) = R(⟨n, m, k⟩)` and `R(⟨m, k, n⟩) = R(⟨n, k, m⟩)`.
   - **Mode Restriction, Sandwiching, & `GL`-Basis Invariance (`bilinearRank_mapModes_le`,
     `bilinearRank_mapModes_eq_of_isUnit`, `matMulTensor_gl_invariance`):**
     Linear maps on any mode never increase rank, invertible linear changes of basis preserve
     exact `bilinearRank`, and `(P A Q)(Q⁻¹ B R)` preserves the matrix-multiplication tensor.
3. **Slice-Space & Substitution Method Toolkit (`leftSlice`, `midSlice`, `rightSlice`,
   `rank_ge_leftSliceDim`, `rank_ge_midSliceDim`, `rank_ge_rightSliceDim`,
   `matMulTensor_trivial_lower_bounds`, `substitution_drop_lemma`,
   `rank1_slice_substitution_drop`, `alder_strassen_slice_drop`):**
   - Lower-bounds `bilinearRank T` by the vector-space dimension of its left, middle, and right
     slice spaces, yielding `R(⟨m, k, n⟩) ≥ max(m * k, max(k * n, m * n))` over every field `F`.
   - Proves the Winograd / Hopcroft–Kerr **Substitution Method** for general matrix slice spaces
     and tensors: projecting along a nonzero functional annihilating one left factor drops the
     required number of rank-1 products by `1`, and eliminating a rank-1 matrix slice drops the
     matrix-family rank by `1` whenever the residual slices stay linearly independent.
-/

namespace PNP.HK71BilinearTensorRankCore

open scoped BigOperators Matrix

/-! ## Section 1: 3-Tensors, Bilinear Evaluation, and Exact Bilinear Rank -/

/-- A 3-tensor of shape `a × b × c` over `F`. -/
abbrev Tensor3 (F : Type*) (a b c : Nat) : Type _ :=
  Fin a → Fin b → Fin c → F

/-- Outer product (rank-1 3-tensor) `u ⊗ v ⊗ w`. -/
def rankOneTensor3 {F : Type*} [Mul F] {a b c : Nat}
    (u : Fin a → F) (v : Fin b → F) (w : Fin c → F) : Tensor3 F a b c :=
  fun i j k => u i * v j * w k

/-- Standard basis 3-tensor `e_{i,j,k}` supported at `(i, j, k)`. -/
def basisTensor3 {F : Type*} [Zero F] [One F] {a b c : Nat}
    (i₀ : Fin a) (j₀ : Fin b) (k₀ : Fin c) : Tensor3 F a b c :=
  fun i j k => if i = i₀ ∧ j = j₀ ∧ k = k₀ then 1 else 0

/-- Standard basis vector `e_{i₀} : Fin n → F`. -/
def stdBasisVec {F : Type*} [Zero F] [One F] {n : Nat} (i₀ : Fin n) : Fin n → F :=
  fun i => if i = i₀ then 1 else 0

/-- Every standard basis 3-tensor is rank-1. -/
theorem basisTensor3_eq_rankOne {F : Type*} [CommSemiring F] {a b c : Nat}
    (i₀ : Fin a) (j₀ : Fin b) (k₀ : Fin c) :
    basisTensor3 (F := F) i₀ j₀ k₀ =
      rankOneTensor3 (stdBasisVec i₀) (stdBasisVec j₀) (stdBasisVec k₀) := by
  funext i j k
  simp only [basisTensor3, rankOneTensor3, stdBasisVec]
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> by_cases hk : k = k₀ <;> simp [hi, hj, hk]

/-- Bilinear map `(x, y) ↦ (∑ i j, T i j k * x i * y j)_k` associated to a 3-tensor `T`. -/
def evalBilinear {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (x : Fin a → F) (y : Fin b → F) : Fin c → F :=
  fun k => ∑ i : Fin a, ∑ j : Fin b, T i j k * x i * y j

/-- Trilinear form `(x, y, z) ↦ ∑ i j k, T i j k * x i * y j * z k` associated to `T`. -/
def evalTrilinear {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (x : Fin a → F) (y : Fin b → F) (z : Fin c → F) : F :=
  ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, T i j k * x i * y j * z k

/-- Bilinear evaluation of a rank-1 tensor `u ⊗ v ⊗ w` factors as `(u · x) * (v · y) * w k`. -/
theorem evalBilinear_rankOneTensor3 {F : Type*} [CommSemiring F] {a b c : Nat}
    (u : Fin a → F) (v : Fin b → F) (w : Fin c → F)
    (x : Fin a → F) (y : Fin b → F) (k : Fin c) :
    evalBilinear (rankOneTensor3 u v w) x y k =
      (∑ i : Fin a, u i * x i) * (∑ j : Fin b, v j * y j) * w k := by
  simp only [evalBilinear, rankOneTensor3]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Trilinear evaluation of a rank-1 tensor `u ⊗ v ⊗ w` factors into three dot products. -/
theorem evalTrilinear_rankOneTensor3 {F : Type*} [CommSemiring F] {a b c : Nat}
    (u : Fin a → F) (v : Fin b → F) (w : Fin c → F)
    (x : Fin a → F) (y : Fin b → F) (z : Fin c → F) :
    evalTrilinear (rankOneTensor3 u v w) x y z =
      (∑ i : Fin a, u i * x i) * (∑ j : Fin b, v j * y j) * (∑ k : Fin c, w k * z k) := by
  simp only [evalTrilinear, rankOneTensor3]
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Recovering tensor coordinates from `evalBilinear` on standard basis vectors. -/
theorem evalBilinear_stdBasisVec {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (i₀ : Fin a) (j₀ : Fin b) (k₀ : Fin c) :
    evalBilinear T (stdBasisVec i₀) (stdBasisVec j₀) k₀ = T i₀ j₀ k₀ := by
  simp only [evalBilinear, stdBasisVec]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Recovering tensor coordinates from `evalTrilinear` on standard basis vectors. -/
theorem evalTrilinear_stdBasisVec {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (i₀ : Fin a) (j₀ : Fin b) (k₀ : Fin c) :
    evalTrilinear T (stdBasisVec i₀) (stdBasisVec j₀) (stdBasisVec k₀) = T i₀ j₀ k₀ := by
  simp only [evalTrilinear, stdBasisVec]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · intro j _ hne
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- A 3-tensor `T` is uniquely determined by its bilinear map `evalBilinear T`. -/
theorem tensor3_eq_of_evalBilinear_eq {F : Type*} [CommSemiring F] {a b c : Nat}
    {T₁ T₂ : Tensor3 F a b c}
    (h : ∀ x y, evalBilinear T₁ x y = evalBilinear T₂ x y) : T₁ = T₂ := by
  funext i j k
  have hijk := congrFun (h (stdBasisVec i) (stdBasisVec j)) k
  simpa [evalBilinear_stdBasisVec] using hijk

/-- A 3-tensor `T` is uniquely determined by its trilinear form `evalTrilinear T`. -/
theorem tensor3_eq_of_evalTrilinear_eq {F : Type*} [CommSemiring F] {a b c : Nat}
    {T₁ T₂ : Tensor3 F a b c}
    (h : ∀ x y z, evalTrilinear T₁ x y z = evalTrilinear T₂ x y z) : T₁ = T₂ := by
  funext i j k
  have hijk := h (stdBasisVec i) (stdBasisVec j) (stdBasisVec k)
  simpa [evalTrilinear_stdBasisVec] using hijk

/-- An explicit rank-`r` bilinear decomposition (bilinear algorithm of length `r`) of a 3-tensor,
storing left linear forms `left`, middle linear forms `mid`, right output weights `right`, and
the exact coordinate-wise identity `decomp`. -/
structure BilinearDecomp (F : Type*) [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (r : Nat) where
  -- Left linear forms `u_t : Fin a → F`.
  left : Fin r → (Fin a → F)
  -- Middle linear forms `v_t : Fin b → F`.
  mid : Fin r → (Fin b → F)
  -- Right output weight vectors `w_t : Fin c → F`.
  right : Fin r → (Fin c → F)
  -- Exact coordinate-wise decomposition identity `T = ∑ t, u_t ⊗ v_t ⊗ w_t`.
  decomp : ∀ i j k, T i j k = ∑ t : Fin r, left t i * mid t j * right t k

/-- Predicate asserting that `T` admits a rank-`r` bilinear decomposition. -/
def HasBilinearDecomp {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (r : Nat) : Prop :=
  Nonempty (BilinearDecomp F T r)

/-- Exact equivalence between `HasBilinearDecomp T r` and computing `evalBilinear T x y` as linear
combinations of `r` bilinear products `(u_t · x) * (v_t · y)`. -/
theorem hasBilinearDecomp_iff_evalBilinear {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (r : Nat) :
    HasBilinearDecomp T r ↔
      ∃ (u : Fin r → Fin a → F) (v : Fin r → Fin b → F) (w : Fin r → Fin c → F),
        ∀ x y k, evalBilinear T x y k =
          ∑ t : Fin r, (∑ i : Fin a, u t i * x i) * (∑ j : Fin b, v t j * y j) * w t k := by
  constructor
  · rintro ⟨D⟩
    refine ⟨D.left, D.mid, D.right, fun x y k => ?_⟩
    have hT : evalBilinear T x y k =
        ∑ t : Fin r, evalBilinear (rankOneTensor3 (D.left t) (D.mid t) (D.right t)) x y k := by
      simp only [evalBilinear, rankOneTensor3]
      calc
        ∑ i : Fin a, ∑ j : Fin b, T i j k * x i * y j
            = ∑ i : Fin a, ∑ j : Fin b,
                (∑ t : Fin r, D.left t i * D.mid t j * D.right t k) * x i * y j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [D.decomp i j k]
        _ = ∑ i : Fin a, ∑ j : Fin b,
              ∑ t : Fin r, D.left t i * D.mid t j * D.right t k * x i * y j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ t : Fin r, ∑ i : Fin a, ∑ j : Fin b,
              D.left t i * D.mid t j * D.right t k * x i * y j := by
              calc
                ∑ i : Fin a, ∑ j : Fin b, ∑ t : Fin r,
                    D.left t i * D.mid t j * D.right t k * x i * y j
                    = ∑ i : Fin a, ∑ t : Fin r, ∑ j : Fin b,
                        D.left t i * D.mid t j * D.right t k * x i * y j := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ t : Fin r, ∑ i : Fin a, ∑ j : Fin b,
                      D.left t i * D.mid t j * D.right t k * x i * y j := Finset.sum_comm
    rw [hT]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact evalBilinear_rankOneTensor3 (D.left t) (D.mid t) (D.right t) x y k
  · rintro ⟨u, v, w, h⟩
    refine ⟨⟨u, v, w, fun i j k => ?_⟩⟩
    have h' := h (stdBasisVec i) (stdBasisVec j) k
    rw [evalBilinear_stdBasisVec] at h'
    rw [h']
    refine Finset.sum_congr rfl fun t _ => ?_
    have hu : ∑ i' : Fin a, u t i' * stdBasisVec i i' = u t i := by
      rw [Finset.sum_eq_single i]
      · simp [stdBasisVec]
      · intro i' _ hne; simp [stdBasisVec, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hv : ∑ j' : Fin b, v t j' * stdBasisVec j j' = v t j := by
      rw [Finset.sum_eq_single j]
      · simp [stdBasisVec]
      · intro j' _ hne; simp [stdBasisVec, hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hu, hv]

/-- Exact equivalence between `HasBilinearDecomp T r` and trilinear rank-`r` factorization. -/
theorem hasBilinearDecomp_iff_evalTrilinear {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) (r : Nat) :
    HasBilinearDecomp T r ↔
      ∃ (u : Fin r → Fin a → F) (v : Fin r → Fin b → F) (w : Fin r → Fin c → F),
        ∀ x y z, evalTrilinear T x y z =
          ∑ t : Fin r,
            (∑ i : Fin a, u t i * x i) * (∑ j : Fin b, v t j * y j) *
              (∑ k : Fin c, w t k * z k) := by
  constructor
  · rintro ⟨D⟩
    refine ⟨D.left, D.mid, D.right, fun x y z => ?_⟩
    have hT : evalTrilinear T x y z =
        ∑ t : Fin r, evalTrilinear (rankOneTensor3 (D.left t) (D.mid t) (D.right t)) x y z := by
      simp only [evalTrilinear, rankOneTensor3]
      calc
        ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, T i j k * x i * y j * z k
            = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
                (∑ t : Fin r, D.left t i * D.mid t j * D.right t k) * x i * y j * z k := by
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => ?_
              rw [D.decomp i j k]
        _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
              ∑ t : Fin r, D.left t i * D.mid t j * D.right t k * x i * y j * z k := by
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        _ = ∑ i : Fin a, ∑ t : Fin r, ∑ j : Fin b, ∑ k : Fin c,
              D.left t i * D.mid t j * D.right t k * x i * y j * z k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc
                ∑ j : Fin b, ∑ k : Fin c, ∑ t : Fin r,
                    D.left t i * D.mid t j * D.right t k * x i * y j * z k
                    = ∑ j : Fin b, ∑ t : Fin r, ∑ k : Fin c,
                        D.left t i * D.mid t j * D.right t k * x i * y j * z k := by
                      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ t : Fin r, ∑ j : Fin b, ∑ k : Fin c,
                      D.left t i * D.mid t j * D.right t k * x i * y j * z k := Finset.sum_comm
        _ = ∑ t : Fin r, ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
              D.left t i * D.mid t j * D.right t k * x i * y j * z k := Finset.sum_comm
    rw [hT]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact evalTrilinear_rankOneTensor3 (D.left t) (D.mid t) (D.right t) x y z
  · rintro ⟨u, v, w, h⟩
    refine ⟨⟨u, v, w, fun i j k => ?_⟩⟩
    have h' := h (stdBasisVec i) (stdBasisVec j) (stdBasisVec k)
    rw [evalTrilinear_stdBasisVec] at h'
    rw [h']
    refine Finset.sum_congr rfl fun t _ => ?_
    have hu : ∑ i' : Fin a, u t i' * stdBasisVec i i' = u t i := by
      rw [Finset.sum_eq_single i]
      · simp [stdBasisVec]
      · intro i' _ hne; simp [stdBasisVec, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hv : ∑ j' : Fin b, v t j' * stdBasisVec j j' = v t j := by
      rw [Finset.sum_eq_single j]
      · simp [stdBasisVec]
      · intro j' _ hne; simp [stdBasisVec, hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hw : ∑ k' : Fin c, w t k' * stdBasisVec k k' = w t k := by
      rw [Finset.sum_eq_single k]
      · simp [stdBasisVec]
      · intro k' _ hne; simp [stdBasisVec, hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hu, hv, hw]

/-- Monotonicity of `HasBilinearDecomp` in the rank bound `r`: padding with zero terms preserves
the decomposition. -/
theorem HasBilinearDecomp.mono {F : Type*} [CommSemiring F] {a b c r₁ r₂ : Nat}
    {T : Tensor3 F a b c} (h : HasBilinearDecomp T r₁) (hle : r₁ ≤ r₂) :
    HasBilinearDecomp T r₂ := by
  obtain ⟨D⟩ := h
  refine ⟨⟨fun t => if ht : t.val < r₁ then D.left ⟨t.val, ht⟩ else 0,
    fun t => if ht : t.val < r₁ then D.mid ⟨t.val, ht⟩ else 0,
    fun t => if ht : t.val < r₁ then D.right ⟨t.val, ht⟩ else 0,
    fun i j k => ?_⟩⟩
  rw [D.decomp i j k]
  symm
  let f : Fin r₂ → F := fun t =>
    (if ht : t.val < r₁ then D.left ⟨t.val, ht⟩ else 0) i *
      (if ht : t.val < r₁ then D.mid ⟨t.val, ht⟩ else 0) j *
      (if ht : t.val < r₁ then D.right ⟨t.val, ht⟩ else 0) k
  change ∑ t : Fin r₂, f t = _
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin r₂ => t.val < r₁)]
  have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin r₂ => ¬ t.val < r₁), f t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hnt : ¬ t.val < r₁ := (Finset.mem_filter.mp ht).2
    simp [f, hnt]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun t : Fin r₁ => (⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩ : Fin r₂))
    ?_ ?_ ?_ ?_
  · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
  · intro t₁ _ t₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro t ht
    have hlt : t.val < r₁ := (Finset.mem_filter.mp ht).2
    exact ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro t _
    simp [f, t.isLt]

/-- Reindexing a bilinear decomposition by a bijection `e : Fin r ≃ Fin r'` preserves validity. -/
def BilinearDecomp.reindex {F : Type*} [CommSemiring F] {a b c r r' : Nat}
    {T : Tensor3 F a b c} (D : BilinearDecomp F T r) (e : Fin r ≃ Fin r') :
    BilinearDecomp F T r' where
  left := fun t => D.left (e.symm t)
  mid := fun t => D.mid (e.symm t)
  right := fun t => D.right (e.symm t)
  decomp := fun i j k => by
    rw [D.decomp i j k]
    exact (Equiv.sum_comp e.symm (fun t => D.left t i * D.mid t j * D.right t k)).symm

/-- Every `a × b × c` 3-tensor admits a trivial bilinear decomposition of rank `a * b`. -/
theorem hasBilinearDecomp_mul_left_mid {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) : HasBilinearDecomp T (a * b) := by
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  refine ⟨⟨fun t => stdBasisVec (e.symm t).1,
    fun t => stdBasisVec (e.symm t).2,
    fun t k => T (e.symm t).1 (e.symm t).2 k,
    fun i j k => ?_⟩⟩
  rw [Equiv.sum_comp e.symm (fun p : Fin a × Fin b =>
    stdBasisVec p.1 i * stdBasisVec p.2 j * T p.1 p.2 k)]
  rw [Finset.sum_eq_single (i, j)]
  · simp [stdBasisVec]
  · intro p _ hne
    rcases p with ⟨i', j'⟩
    by_cases hi : i = i'
    · have hj : j ≠ j' := fun hj => hne (Prod.ext hi.symm hj.symm)
      simp [stdBasisVec, hj]
    · simp [stdBasisVec, hi]
  · intro h; exact absurd (Finset.mem_univ (i, j)) h

/-- Every finite 3-tensor has some finite bilinear decomposition. -/
theorem exists_hasBilinearDecomp {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) : ∃ r : Nat, HasBilinearDecomp T r :=
  ⟨a * b, hasBilinearDecomp_mul_left_mid T⟩

/-- Exact **bilinear tensor rank** `R(T)` of a 3-tensor `T : Tensor3 F a b c`: the least natural
number `r` such that `T` is a sum of `r` rank-1 3-tensors. -/
noncomputable def bilinearRank {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) : Nat := by
  classical
  exact Nat.find (exists_hasBilinearDecomp T)

/-- `T` admits a bilinear decomposition of rank `bilinearRank T`. -/
theorem hasBilinearDecomp_bilinearRank {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) : HasBilinearDecomp T (bilinearRank T) := by
  classical
  exact Nat.find_spec (exists_hasBilinearDecomp T)

/-- `bilinearRank T ≤ r` iff `HasBilinearDecomp T r`. -/
theorem bilinearRank_le_iff {F : Type*} [CommSemiring F] {a b c r : Nat}
    (T : Tensor3 F a b c) : bilinearRank T ≤ r ↔ HasBilinearDecomp T r := by
  classical
  constructor
  · intro hle
    exact (hasBilinearDecomp_bilinearRank T).mono hle
  · intro h
    exact Nat.find_min' (exists_hasBilinearDecomp T) h

/-- `r ≤ bilinearRank T` iff every bilinear decomposition of `T` has length at least `r`. -/
theorem le_bilinearRank_iff {F : Type*} [CommSemiring F] {a b c r : Nat}
    (T : Tensor3 F a b c) : r ≤ bilinearRank T ↔ ∀ r', HasBilinearDecomp T r' → r ≤ r' := by
  constructor
  · intro h r' hr'
    exact le_trans h ((bilinearRank_le_iff T).mpr hr')
  · intro h
    exact h (bilinearRank T) (hasBilinearDecomp_bilinearRank T)

/-- Subadditivity of `HasBilinearDecomp`: summing two tensors adds their rank bounds. -/
theorem hasBilinearDecomp_add {F : Type*} [CommSemiring F] {a b c r₁ r₂ : Nat}
    {T₁ T₂ : Tensor3 F a b c}
    (h₁ : HasBilinearDecomp T₁ r₁) (h₂ : HasBilinearDecomp T₂ r₂) :
    HasBilinearDecomp (fun i j k => T₁ i j k + T₂ i j k) (r₁ + r₂) := by
  obtain ⟨D₁⟩ := h₁
  obtain ⟨D₂⟩ := h₂
  let e : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  refine ⟨⟨fun t => Sum.elim D₁.left D₂.left (e.symm t),
    fun t => Sum.elim D₁.mid D₂.mid (e.symm t),
    fun t => Sum.elim D₁.right D₂.right (e.symm t),
    fun i j k => ?_⟩⟩
  rw [Equiv.sum_comp e.symm (fun s : Fin r₁ ⊕ Fin r₂ =>
    Sum.elim D₁.left D₂.left s i * Sum.elim D₁.mid D₂.mid s j * Sum.elim D₁.right D₂.right s k)]
  rw [Fintype.sum_sum_type]
  simp [D₁.decomp, D₂.decomp]

/-- Subadditivity of `bilinearRank`: `R(T₁ + T₂) ≤ R(T₁) + R(T₂)`. -/
theorem bilinearRank_add_le {F : Type*} [CommSemiring F] {a b c : Nat}
    (T₁ T₂ : Tensor3 F a b c) :
    bilinearRank (fun i j k => T₁ i j k + T₂ i j k) ≤ bilinearRank T₁ + bilinearRank T₂ := by
  rw [bilinearRank_le_iff]
  exact hasBilinearDecomp_add (hasBilinearDecomp_bilinearRank T₁) (hasBilinearDecomp_bilinearRank T₂)

/-- The zero 3-tensor has bilinear rank `0`. -/
theorem bilinearRank_zero {F : Type*} [CommSemiring F] {a b c : Nat} :
    bilinearRank (fun (_ : Fin a) (_ : Fin b) (_ : Fin c) => (0 : F)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [bilinearRank_le_iff]
  exact ⟨⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun _ _ _ => by simp⟩⟩

/-! ## Section 2: Cyclic Permutations, Mode Maps, and Tensor Kronecker Product -/

/-- Cyclic shift `(i, j, k) ↦ (j, k, i)` on 3-tensors (`Tensor3 F a b c → Tensor3 F b c a`). -/
def cycleLeft {F : Type*} {a b c : Nat} (T : Tensor3 F a b c) : Tensor3 F b c a :=
  fun j k i => T i j k

/-- Swap the first two modes `(i, j, k) ↦ (j, i, k)` (`Tensor3 F a b c → Tensor3 F b a c`). -/
def swapLeftMid {F : Type*} {a b c : Nat} (T : Tensor3 F a b c) : Tensor3 F b a c :=
  fun j i k => T i j k

/-- Cyclic permutation preserves `HasBilinearDecomp`. -/
theorem hasBilinearDecomp_cycleLeft {F : Type*} [CommSemiring F] {a b c r : Nat}
    (T : Tensor3 F a b c) :
    HasBilinearDecomp (cycleLeft T) r ↔ HasBilinearDecomp T r := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨D.right, D.left, D.mid, fun i j k => ?_⟩⟩
    have h := D.decomp j k i
    simp only [cycleLeft] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => by ring
  · rintro ⟨D⟩
    refine ⟨⟨D.mid, D.right, D.left, fun j k i => ?_⟩⟩
    simp only [cycleLeft, D.decomp i j k]
    refine Finset.sum_congr rfl fun t _ => by ring

/-- Cyclic permutation preserves exact `bilinearRank`. -/
theorem bilinearRank_cycleLeft {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) : bilinearRank (cycleLeft T) = bilinearRank T := by
  apply le_antisymm
  · rw [bilinearRank_le_iff, hasBilinearDecomp_cycleLeft]
    exact hasBilinearDecomp_bilinearRank T
  · rw [bilinearRank_le_iff, ← hasBilinearDecomp_cycleLeft]
    exact hasBilinearDecomp_bilinearRank (cycleLeft T)

/-- Swapping the left and middle modes preserves `HasBilinearDecomp`. -/
theorem hasBilinearDecomp_swapLeftMid {F : Type*} [CommSemiring F] {a b c r : Nat}
    (T : Tensor3 F a b c) :
    HasBilinearDecomp (swapLeftMid T) r ↔ HasBilinearDecomp T r := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨D.mid, D.left, D.right, fun i j k => ?_⟩⟩
    have h := D.decomp j i k
    simp only [swapLeftMid] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => by ring
  · rintro ⟨D⟩
    refine ⟨⟨D.mid, D.left, D.right, fun j i k => ?_⟩⟩
    simp only [swapLeftMid, D.decomp i j k]
    refine Finset.sum_congr rfl fun t _ => by ring

/-- Swapping the left and middle modes preserves exact `bilinearRank`. -/
theorem bilinearRank_swapLeftMid {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) : bilinearRank (swapLeftMid T) = bilinearRank T := by
  apply le_antisymm
  · rw [bilinearRank_le_iff, hasBilinearDecomp_swapLeftMid]
    exact hasBilinearDecomp_bilinearRank T
  · rw [bilinearRank_le_iff, ← hasBilinearDecomp_swapLeftMid]
    exact hasBilinearDecomp_bilinearRank (swapLeftMid T)

/-- Applying linear maps (matrices) `M₁, M₂, M₃` along the three tensor modes:
`(mapModes M₁ M₂ M₃ T) i' j' k' = ∑ i j k, M₁ i' i * M₂ j' j * M₃ k' k * T i j k`. -/
def mapModes {F : Type*} [CommSemiring F] {a b c a' b' c' : Nat}
    (M₁ : Matrix (Fin a') (Fin a) F)
    (M₂ : Matrix (Fin b') (Fin b) F)
    (M₃ : Matrix (Fin c') (Fin c) F)
    (T : Tensor3 F a b c) : Tensor3 F a' b' c' :=
  fun i' j' k' =>
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, M₁ i' i * M₂ j' j * M₃ k' k * T i j k

/-- `mapModes` composes functorially with matrix multiplication. -/
theorem mapModes_mapModes {F : Type*} [CommSemiring F]
    {a b c a' b' c' a'' b'' c'' : Nat}
    (N₁ : Matrix (Fin a'') (Fin a') F) (N₂ : Matrix (Fin b'') (Fin b') F)
    (N₃ : Matrix (Fin c'') (Fin c') F)
    (M₁ : Matrix (Fin a') (Fin a) F) (M₂ : Matrix (Fin b') (Fin b) F)
    (M₃ : Matrix (Fin c') (Fin c) F)
    (T : Tensor3 F a b c) :
    mapModes N₁ N₂ N₃ (mapModes M₁ M₂ M₃ T) = mapModes (N₁ * M₁) (N₂ * M₂) (N₃ * M₃) T := by
  funext i'' j'' k''
  simp only [mapModes, Matrix.mul_apply]
  calc
    ∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
        N₁ i'' i' * N₂ j'' j' * N₃ k'' k' *
          ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, M₁ i' i * M₂ j' j * M₃ k' k * T i j k
        = ∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
            ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
              (N₁ i'' i' * M₁ i' i) * (N₂ j'' j' * M₂ j' j) * (N₃ k'' k' * M₃ k' k) * T i j k := by
          refine Finset.sum_congr rfl fun i' _ =>
            Finset.sum_congr rfl fun j' _ =>
              Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          ∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
            (N₁ i'' i' * M₁ i' i) * (N₂ j'' j' * M₂ j' j) * (N₃ k'' k' * M₃ k' k) * T i j k := by
          -- Swap the outer `(i', j', k')` triple with the inner `(i, j, k)` triple via `Fintype.sum_prod_type`.
          let f : (Fin a' × Fin b' × Fin c') → (Fin a × Fin b × Fin c) → F :=
            fun p q =>
              (N₁ i'' p.1 * M₁ p.1 q.1) * (N₂ j'' p.2.1 * M₂ p.2.1 q.2.1) *
                (N₃ k'' p.2.2 * M₃ p.2.2 q.2.2) * T q.1 q.2.1 q.2.2
          have hL :
              (∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
                ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
                  (N₁ i'' i' * M₁ i' i) * (N₂ j'' j' * M₂ j' j) * (N₃ k'' k' * M₃ k' k) * T i j k) =
              ∑ p : Fin a' × Fin b' × Fin c', ∑ q : Fin a × Fin b × Fin c, f p q := by
            simp only [f, Fintype.sum_prod_type]
          have hR :
              (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
                ∑ i' : Fin a', ∑ j' : Fin b', ∑ k' : Fin c',
                  (N₁ i'' i' * M₁ i' i) * (N₂ j'' j' * M₂ j' j) * (N₃ k'' k' * M₃ k' k) * T i j k) =
              ∑ q : Fin a × Fin b × Fin c, ∑ p : Fin a' × Fin b' × Fin c', f p q := by
            simp only [f, Fintype.sum_prod_type]
          rw [hL, hR, Finset.sum_comm]
    _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          (∑ i' : Fin a', N₁ i'' i' * M₁ i' i) *
            (∑ j' : Fin b', N₂ j'' j' * M₂ j' j) *
            (∑ k' : Fin c', N₃ k'' k' * M₃ k' k) * T i j k := by
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => by ring

/-- Identity matrices act as the identity under `mapModes`. -/
theorem mapModes_one {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) :
    mapModes (1 : Matrix (Fin a) (Fin a) F) 1 1 T = T := by
  funext i' j' k'
  simp only [mapModes, Matrix.one_apply]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single k']
      · simp
      · intro k _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ k') h
    · intro j _ hne
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ j') h
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ i') h

/-- Linear mode maps preserve `HasBilinearDecomp` (tensor restriction never increases rank). -/
theorem HasBilinearDecomp.mapModes {F : Type*} [CommSemiring F] {a b c a' b' c' r : Nat}
    {T : Tensor3 F a b c}
    (M₁ : Matrix (Fin a') (Fin a) F)
    (M₂ : Matrix (Fin b') (Fin b) F)
    (M₃ : Matrix (Fin c') (Fin c) F)
    (h : HasBilinearDecomp T r) :
    HasBilinearDecomp (mapModes M₁ M₂ M₃ T) r := by
  obtain ⟨D⟩ := h
  refine ⟨⟨fun t => M₁.mulVec (D.left t),
    fun t => M₂.mulVec (D.mid t),
    fun t => M₃.mulVec (D.right t),
    fun i' j' k' => ?_⟩⟩
  simp only [HK71BilinearTensorRankCore.mapModes, Matrix.mulVec, dotProduct]
  calc
    ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, M₁ i' i * M₂ j' j * M₃ k' k * T i j k
        = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
            ∑ t : Fin r,
              (M₁ i' i * D.left t i) * (M₂ j' j * D.mid t j) * (M₃ k' k * D.right t k) := by
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => ?_
          rw [D.decomp i j k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin r, ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
          (M₁ i' i * D.left t i) * (M₂ j' j * D.mid t j) * (M₃ k' k * D.right t k) := by
          let f : (Fin a × Fin b × Fin c) → Fin r → F :=
            fun p t =>
              (M₁ i' p.1 * D.left t p.1) * (M₂ j' p.2.1 * D.mid t p.2.1) *
                (M₃ k' p.2.2 * D.right t p.2.2)
          have hL :
              (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ∑ t : Fin r,
                (M₁ i' i * D.left t i) * (M₂ j' j * D.mid t j) * (M₃ k' k * D.right t k)) =
              ∑ p : Fin a × Fin b × Fin c, ∑ t : Fin r, f p t := by
            simp only [f, Fintype.sum_prod_type]
          have hR :
              (∑ t : Fin r, ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c,
                (M₁ i' i * D.left t i) * (M₂ j' j * D.mid t j) * (M₃ k' k * D.right t k)) =
              ∑ t : Fin r, ∑ p : Fin a × Fin b × Fin c, f p t := by
            simp only [f, Fintype.sum_prod_type]
          rw [hL, hR, Finset.sum_comm]
    _ = ∑ t : Fin r,
          (∑ i : Fin a, M₁ i' i * D.left t i) *
            (∑ j : Fin b, M₂ j' j * D.mid t j) *
            (∑ k : Fin c, M₃ k' k * D.right t k) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring

/-- Mode restriction monotonicity: `R(mapModes M₁ M₂ M₃ T) ≤ R(T)`. -/
theorem bilinearRank_mapModes_le {F : Type*} [CommSemiring F] {a b c a' b' c' : Nat}
    (M₁ : Matrix (Fin a') (Fin a) F)
    (M₂ : Matrix (Fin b') (Fin b) F)
    (M₃ : Matrix (Fin c') (Fin c) F)
    (T : Tensor3 F a b c) :
    bilinearRank (mapModes M₁ M₂ M₃ T) ≤ bilinearRank T := by
  rw [bilinearRank_le_iff]
  exact (hasBilinearDecomp_bilinearRank T).mapModes M₁ M₂ M₃

/-- Invertible basis changes along all three modes preserve exact `bilinearRank`. -/
theorem bilinearRank_mapModes_eq_of_inv {F : Type*} [CommSemiring F] {a b c : Nat}
    (M₁ N₁ : Matrix (Fin a) (Fin a) F)
    (M₂ N₂ : Matrix (Fin b) (Fin b) F)
    (M₃ N₃ : Matrix (Fin c) (Fin c) F)
    (h₁ : N₁ * M₁ = 1) (h₂ : N₂ * M₂ = 1) (h₃ : N₃ * M₃ = 1)
    (T : Tensor3 F a b c) :
    bilinearRank (mapModes M₁ M₂ M₃ T) = bilinearRank T := by
  apply le_antisymm
  · exact bilinearRank_mapModes_le M₁ M₂ M₃ T
  · have hback : mapModes N₁ N₂ N₃ (mapModes M₁ M₂ M₃ T) = T := by
      rw [mapModes_mapModes, h₁, h₂, h₃, mapModes_one]
    calc
      bilinearRank T = bilinearRank (mapModes N₁ N₂ N₃ (mapModes M₁ M₂ M₃ T)) := by rw [hback]
      _ ≤ bilinearRank (mapModes M₁ M₂ M₃ T) := bilinearRank_mapModes_le N₁ N₂ N₃ _

/-- Reindexing the three tensor modes by arbitrary equivalences. -/
def reindexTensor3 {F : Type*} {a b c a' b' c' : Nat}
    (e₁ : Fin a' ≃ Fin a) (e₂ : Fin b' ≃ Fin b) (e₃ : Fin c' ≃ Fin c)
    (T : Tensor3 F a b c) : Tensor3 F a' b' c' :=
  fun i' j' k' => T (e₁ i') (e₂ j') (e₃ k')

/-- Mode reindexing preserves `HasBilinearDecomp`. -/
theorem hasBilinearDecomp_reindexTensor3 {F : Type*} [CommSemiring F]
    {a b c a' b' c' r : Nat}
    (e₁ : Fin a' ≃ Fin a) (e₂ : Fin b' ≃ Fin b) (e₃ : Fin c' ≃ Fin c)
    (T : Tensor3 F a b c) :
    HasBilinearDecomp (reindexTensor3 e₁ e₂ e₃ T) r ↔ HasBilinearDecomp T r := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨fun t i => D.left t (e₁.symm i),
      fun t j => D.mid t (e₂.symm j),
      fun t k => D.right t (e₃.symm k),
      fun i j k => ?_⟩⟩
    simpa [reindexTensor3] using D.decomp (e₁.symm i) (e₂.symm j) (e₃.symm k)
  · rintro ⟨D⟩
    refine ⟨⟨fun t i' => D.left t (e₁ i'),
      fun t j' => D.mid t (e₂ j'),
      fun t k' => D.right t (e₃ k'),
      fun i' j' k' => D.decomp (e₁ i') (e₂ j') (e₃ k')⟩⟩

/-- Mode reindexing preserves exact `bilinearRank`. -/
theorem bilinearRank_reindexTensor3 {F : Type*} [CommSemiring F]
    {a b c a' b' c' : Nat}
    (e₁ : Fin a' ≃ Fin a) (e₂ : Fin b' ≃ Fin b) (e₃ : Fin c' ≃ Fin c)
    (T : Tensor3 F a b c) :
    bilinearRank (reindexTensor3 e₁ e₂ e₃ T) = bilinearRank T := by
  apply le_antisymm
  · rw [bilinearRank_le_iff, hasBilinearDecomp_reindexTensor3]
    exact hasBilinearDecomp_bilinearRank T
  · rw [bilinearRank_le_iff, ← hasBilinearDecomp_reindexTensor3 e₁ e₂ e₃]
    exact hasBilinearDecomp_bilinearRank (reindexTensor3 e₁ e₂ e₃ T)

/-- Kronecker product `T₁ ⊗ T₂` of two 3-tensors. -/
def kronTensor3 {F : Type*} [Mul F] {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (T₁ : Tensor3 F a₁ b₁ c₁) (T₂ : Tensor3 F a₂ b₂ c₂) :
    Tensor3 F (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) :=
  fun i j k =>
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    let pk := finProdFinEquiv.symm k
    T₁ pi.1 pj.1 pk.1 * T₂ pi.2 pj.2 pk.2

/-- Helper: split a sum over `Fin (m * n)` into a nested sum via `finProdFinEquiv`. -/
theorem sum_fin_mul {α : Type*} [AddCommMonoid α] {m n : Nat} (f : Fin (m * n) → α) :
    ∑ idx : Fin (m * n), f idx = ∑ i : Fin m, ∑ j : Fin n, f (finProdFinEquiv (i, j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]

/-- Kronecker product multiplies bilinear decomposition lengths:
`HasBilinearDecomp T₁ r₁ → HasBilinearDecomp T₂ r₂ → HasBilinearDecomp (T₁ ⊗ T₂) (r₁ * r₂)`. -/
theorem HasBilinearDecomp.kron {F : Type*} [CommSemiring F]
    {a₁ b₁ c₁ a₂ b₂ c₂ r₁ r₂ : Nat}
    {T₁ : Tensor3 F a₁ b₁ c₁} {T₂ : Tensor3 F a₂ b₂ c₂}
    (h₁ : HasBilinearDecomp T₁ r₁) (h₂ : HasBilinearDecomp T₂ r₂) :
    HasBilinearDecomp (kronTensor3 T₁ T₂) (r₁ * r₂) := by
  obtain ⟨D₁⟩ := h₁
  obtain ⟨D₂⟩ := h₂
  refine ⟨⟨fun t i =>
      let pt := finProdFinEquiv.symm t
      let pi := finProdFinEquiv.symm i
      D₁.left pt.1 pi.1 * D₂.left pt.2 pi.2,
    fun t j =>
      let pt := finProdFinEquiv.symm t
      let pj := finProdFinEquiv.symm j
      D₁.mid pt.1 pj.1 * D₂.mid pt.2 pj.2,
    fun t k =>
      let pt := finProdFinEquiv.symm t
      let pk := finProdFinEquiv.symm k
      D₁.right pt.1 pk.1 * D₂.right pt.2 pk.2,
    fun i j k => ?_⟩⟩
  simp only [kronTensor3]
  rw [D₁.decomp, D₂.decomp, sum_fin_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- **Submultiplicativity of Bilinear Rank (`bilinearRank_kron_le`):**
`R(T₁ ⊗ T₂) ≤ R(T₁) * R(T₂)` over any commutative semiring `F`. -/
theorem bilinearRank_kron_le {F : Type*} [CommSemiring F] {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (T₁ : Tensor3 F a₁ b₁ c₁) (T₂ : Tensor3 F a₂ b₂ c₂) :
    bilinearRank (kronTensor3 T₁ T₂) ≤ bilinearRank T₁ * bilinearRank T₂ := by
  rw [bilinearRank_le_iff]
  exact (hasBilinearDecomp_bilinearRank T₁).kron (hasBilinearDecomp_bilinearRank T₂)

/-! ## Section 3: The Matrix-Multiplication Tensor `⟨m, k, n⟩` and Its Symmetries -/

/-- Flatten an `m × n` matrix into a vector of length `m * n` via `finProdFinEquiv`. -/
def flattenMat {F : Type*} {m n : Nat} (A : Matrix (Fin m) (Fin n) F) : Fin (m * n) → F :=
  fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unflatten a vector of length `m * n` into an `m × n` matrix via `finProdFinEquiv`. -/
def unflattenMat {F : Type*} {m n : Nat} (x : Fin (m * n) → F) : Matrix (Fin m) (Fin n) F :=
  fun i j => x (finProdFinEquiv (i, j))

/-- `unflattenMat (flattenMat A) = A`. -/
@[simp] theorem unflattenMat_flattenMat {F : Type*} {m n : Nat}
    (A : Matrix (Fin m) (Fin n) F) : unflattenMat (flattenMat A) = A := by
  ext i j
  simp [unflattenMat, flattenMat]

/-- `flattenMat (unflattenMat x) = x`. -/
@[simp] theorem flattenMat_unflattenMat {F : Type*} {m n : Nat}
    (x : Fin (m * n) → F) : flattenMat (unflattenMat x) = x := by
  funext idx
  simp only [flattenMat, unflattenMat, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The **matrix-multiplication 3-tensor `⟨m, k, n⟩`** (`matMulTensor F m k n`):
entry `((i₁, j₁), (j₂, l₂), (i₃, l₃))` is `1` iff `i₁ = i₃ ∧ j₁ = j₂ ∧ l₂ = l₃`, else `0`. -/
def matMulTensor (F : Type*) [Zero F] [One F] (m k n : Nat) :
    Tensor3 F (m * k) (k * n) (m * n) :=
  fun idxA idxB idxC =>
    let pA := finProdFinEquiv.symm idxA
    let pB := finProdFinEquiv.symm idxB
    let pC := finProdFinEquiv.symm idxC
    if pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 then 1 else 0

/-- `evalBilinear (matMulTensor F m k n)` computes exact matrix multiplication `A * B`. -/
theorem evalBilinear_matMulTensor {F : Type*} [CommSemiring F] {m k n : Nat}
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    evalBilinear (matMulTensor F m k n) (flattenMat A) (flattenMat B) = flattenMat (A * B) := by
  funext idxC
  simp only [evalBilinear, matMulTensor, flattenMat, Matrix.mul_apply]
  rw [sum_fin_mul]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm idxC).1]
  · refine Finset.sum_congr rfl fun j₀ _ => ?_
    rw [sum_fin_mul]
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single (finProdFinEquiv.symm idxC).2]
      · simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte, one_mul]
      · intro l _ hne
        simp only [Equiv.symm_apply_apply, hne, and_false, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hne
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [Equiv.symm_apply_apply, hne.symm, false_and, and_false, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j₀ _ => Finset.sum_eq_zero fun idxB _ => ?_
    simp only [Equiv.symm_apply_apply, hne, false_and, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `evalTrilinear (matMulTensor F m k n)` computes the trace `Tr(A * B * Cᵀ)` (i.e. `∑ i j l,
A i j * B j l * C i l`). -/
theorem evalTrilinear_matMulTensor_eq_trace {F : Type*} [CommSemiring F] {m k n : Nat}
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F)
    (C : Matrix (Fin m) (Fin n) F) :
    evalTrilinear (matMulTensor F m k n) (flattenMat A) (flattenMat B) (flattenMat C) =
      (A * B * Cᵀ).trace := by
  have h1 : evalTrilinear (matMulTensor F m k n) (flattenMat A) (flattenMat B) (flattenMat C) =
      ∑ idxC : Fin (m * n),
        evalBilinear (matMulTensor F m k n) (flattenMat A) (flattenMat B) idxC *
          flattenMat C idxC := by
    simp only [evalTrilinear, evalBilinear]
    calc
      ∑ idxA : Fin (m * k), ∑ idxB : Fin (k * n), ∑ idxC : Fin (m * n),
          matMulTensor F m k n idxA idxB idxC * flattenMat A idxA * flattenMat B idxB *
            flattenMat C idxC
          = ∑ idxA : Fin (m * k), ∑ idxC : Fin (m * n), ∑ idxB : Fin (k * n),
              matMulTensor F m k n idxA idxB idxC * flattenMat A idxA * flattenMat B idxB *
                flattenMat C idxC := by
            refine Finset.sum_congr rfl fun idxA _ => Finset.sum_comm
      _ = ∑ idxC : Fin (m * n), ∑ idxA : Fin (m * k), ∑ idxB : Fin (k * n),
            matMulTensor F m k n idxA idxB idxC * flattenMat A idxA * flattenMat B idxB *
              flattenMat C idxC := Finset.sum_comm
      _ = ∑ idxC : Fin (m * n),
            (∑ idxA : Fin (m * k), ∑ idxB : Fin (k * n),
              matMulTensor F m k n idxA idxB idxC * flattenMat A idxA * flattenMat B idxB) *
              flattenMat C idxC := by
            refine Finset.sum_congr rfl fun idxC _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun idxA _ => ?_
            rw [Finset.sum_mul]
  rw [h1, evalBilinear_matMulTensor]
  simp only [flattenMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_fin_mul]
  simp only [Equiv.symm_apply_apply]

/-- Explicit characterization of `HasBilinearDecomp (matMulTensor F m k n) r` in terms of `r`
bilinear products of linear forms `U_t(A)` and `V_t(B)` computing `A * B`. -/
theorem hasBilinearDecomp_matMulTensor_iff {F : Type*} [CommSemiring F] {m k n r : Nat} :
    HasBilinearDecomp (matMulTensor F m k n) r ↔
      ∃ (U : Fin r → Matrix (Fin m) (Fin k) F)
        (V : Fin r → Matrix (Fin k) (Fin n) F)
        (W : Fin r → Matrix (Fin m) (Fin n) F),
        ∀ (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F)
          (i : Fin m) (l : Fin n),
          (A * B) i l =
            ∑ t : Fin r,
              (∑ i' : Fin m, ∑ j' : Fin k, U t i' j' * A i' j') *
                (∑ j' : Fin k, ∑ l' : Fin n, V t j' l' * B j' l') * W t i l := by
  rw [hasBilinearDecomp_iff_evalBilinear]
  constructor
  · rintro ⟨u, v, w, h⟩
    refine ⟨fun t => unflattenMat (u t), fun t => unflattenMat (v t), fun t => unflattenMat (w t),
      fun A B i l => ?_⟩
    have h' := h (flattenMat A) (flattenMat B) (finProdFinEquiv (i, l))
    rw [evalBilinear_matMulTensor] at h'
    have hLHS : flattenMat (A * B) (finProdFinEquiv (i, l)) = (A * B) i l := by
      simp [flattenMat]
    rw [hLHS] at h'
    rw [h']
    refine Finset.sum_congr rfl fun t _ => ?_
    have hu : ∑ idxA : Fin (m * k), u t idxA * flattenMat A idxA =
        ∑ i' : Fin m, ∑ j' : Fin k, unflattenMat (u t) i' j' * A i' j' := by
      rw [sum_fin_mul]
      simp [unflattenMat, flattenMat]
    have hv : ∑ idxB : Fin (k * n), v t idxB * flattenMat B idxB =
        ∑ j' : Fin k, ∑ l' : Fin n, unflattenMat (v t) j' l' * B j' l' := by
      rw [sum_fin_mul]
      simp [unflattenMat, flattenMat]
    rw [hu, hv]
    simp [unflattenMat]
  · rintro ⟨U, V, W, h⟩
    refine ⟨fun t => flattenMat (U t), fun t => flattenMat (V t), fun t => flattenMat (W t),
      fun x y idxC => ?_⟩
    have hx : x = flattenMat (unflattenMat x) := (flattenMat_unflattenMat x).symm
    have hy : y = flattenMat (unflattenMat y) := (flattenMat_unflattenMat y).symm
    rw [hx, hy, evalBilinear_matMulTensor]
    set pC := finProdFinEquiv.symm idxC
    have hL : flattenMat (unflattenMat x * unflattenMat y) idxC =
        (unflattenMat x * unflattenMat y) pC.1 pC.2 := rfl
    rw [hL, h (unflattenMat x) (unflattenMat y) pC.1 pC.2]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hu : ∑ idxA : Fin (m * k), flattenMat (U t) idxA * flattenMat (unflattenMat x) idxA =
        ∑ i' : Fin m, ∑ j' : Fin k, U t i' j' * unflattenMat x i' j' := by
      rw [sum_fin_mul]
      simp [flattenMat]
    have hv : ∑ idxB : Fin (k * n), flattenMat (V t) idxB * flattenMat (unflattenMat y) idxB =
        ∑ j' : Fin k, ∑ l' : Fin n, V t j' l' * unflattenMat y j' l' := by
      rw [sum_fin_mul]
      simp [flattenMat]
    rw [hu, hv]
    rfl

/-- Coordinate-level Kronecker isomorphism:
`kronTensor3 (matMulTensor F m₁ k₁ n₁) (matMulTensor F m₂ k₂ n₂)` is a mode-reindexing of
`matMulTensor F (m₁ * m₂) (k₁ * k₂) (n₁ * n₂)`. -/
private def kronMatIdxEquiv (a₁ b₁ a₂ b₂ : Nat) :
    Fin ((a₁ * a₂) * (b₁ * b₂)) ≃ Fin ((a₁ * b₁) * (a₂ * b₂)) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans <|
      (Equiv.prodProdProdComm (Fin a₁) (Fin a₂) (Fin b₁) (Fin b₂)).trans <|
        (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- **Kronecker Submultiplicativity for Matrix Multiplication (`matMulTensor_kron_rank_le`):**
`R(⟨m₁ m₂, k₁ k₂, n₁ n₂⟩) ≤ R(⟨m₁, k₁, n₁⟩) * R(⟨m₂, k₂, n₂⟩)` over every commutative semiring. -/
theorem matMulTensor_kron_rank_le {F : Type*} [CommSemiring F]
    (m₁ k₁ n₁ m₂ k₂ n₂ : Nat) :
    bilinearRank (matMulTensor F (m₁ * m₂) (k₁ * k₂) (n₁ * n₂)) ≤
      bilinearRank (matMulTensor F m₁ k₁ n₁) * bilinearRank (matMulTensor F m₂ k₂ n₂) := by
  let eA := kronMatIdxEquiv m₁ k₁ m₂ k₂
  let eB := kronMatIdxEquiv k₁ n₁ k₂ n₂
  let eC := kronMatIdxEquiv m₁ n₁ m₂ n₂
  have hre : matMulTensor F (m₁ * m₂) (k₁ * k₂) (n₁ * n₂) =
      reindexTensor3 eA eB eC
        (kronTensor3 (matMulTensor F m₁ k₁ n₁) (matMulTensor F m₂ k₂ n₂)) := by
    funext idxA idxB idxC
    simp only [reindexTensor3, kronTensor3, matMulTensor, eA, eB, eC, kronMatIdxEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
      Equiv.prodProdProdComm_apply, Prod.map_fst, Prod.map_snd]
    set pA := finProdFinEquiv.symm idxA
    set pB := finProdFinEquiv.symm idxB
    set pC := finProdFinEquiv.symm idxC
    have h1 : pA.1 = pC.1 ↔
        (finProdFinEquiv.symm pA.1).1 = (finProdFinEquiv.symm pC.1).1 ∧
        (finProdFinEquiv.symm pA.1).2 = (finProdFinEquiv.symm pC.1).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have h2 : pA.2 = pB.1 ↔
        (finProdFinEquiv.symm pA.2).1 = (finProdFinEquiv.symm pB.1).1 ∧
        (finProdFinEquiv.symm pA.2).2 = (finProdFinEquiv.symm pB.1).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have h3 : pB.2 = pC.2 ↔
        (finProdFinEquiv.symm pB.2).1 = (finProdFinEquiv.symm pC.2).1 ∧
        (finProdFinEquiv.symm pB.2).2 = (finProdFinEquiv.symm pC.2).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    by_cases ha : (finProdFinEquiv.symm pA.1).1 = (finProdFinEquiv.symm pC.1).1 ∧
        (finProdFinEquiv.symm pA.2).1 = (finProdFinEquiv.symm pB.1).1 ∧
        (finProdFinEquiv.symm pB.2).1 = (finProdFinEquiv.symm pC.2).1 <;>
    by_cases hb : (finProdFinEquiv.symm pA.1).2 = (finProdFinEquiv.symm pC.1).2 ∧
        (finProdFinEquiv.symm pA.2).2 = (finProdFinEquiv.symm pB.1).2 ∧
        (finProdFinEquiv.symm pB.2).2 = (finProdFinEquiv.symm pC.2).2
    · have hc : pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 :=
        ⟨h1.mpr ⟨ha.1, hb.1⟩, h2.mpr ⟨ha.2.1, hb.2.1⟩, h3.mpr ⟨ha.2.2, hb.2.2⟩⟩
      split_ifs
      exact (mul_one (1 : F)).symm
    · simp only [hb, ↓reduceIte, mul_zero]
      split_ifs with h
      · exfalso
        exact hb ⟨(h1.mp h.1).2, (h2.mp h.2.1).2, (h3.mp h.2.2).2⟩
      · rfl
    · simp only [ha, ↓reduceIte, zero_mul]
      split_ifs with h
      · exfalso
        exact ha ⟨(h1.mp h.1).1, (h2.mp h.2.1).1, (h3.mp h.2.2).1⟩
      · rfl
    · simp only [ha, hb, ↓reduceIte, mul_zero]
      split_ifs with h
      · exfalso
        exact ha ⟨(h1.mp h.1).1, (h2.mp h.2.1).1, (h3.mp h.2.2).1⟩
      · rfl
  rw [hre, bilinearRank_reindexTensor3]
  exact bilinearRank_kron_le (matMulTensor F m₁ k₁ n₁) (matMulTensor F m₂ k₂ n₂)

/-- Coordinate swap equivalence `Fin (m * n) ≃ Fin (n * m)` corresponding to matrix transpose. -/
private def transposeIdxEquiv (m n : Nat) : Fin (m * n) ≃ Fin (n * m) :=
  finProdFinEquiv.symm.trans <| (Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv

/-- **Cyclic Symmetry of Matrix-Multiplication Tensor Rank (`matMulTensor_cyclic_rank`):**
`R(⟨m, k, n⟩) = R(⟨k, n, m⟩)` over every commutative semiring `F` (via `Tr(A B C) = Tr(B C A)`). -/
theorem matMulTensor_cyclic_rank {F : Type*} [CommSemiring F] (m k n : Nat) :
    bilinearRank (matMulTensor F m k n) = bilinearRank (matMulTensor F k n m) := by
  let e₁ : Fin (k * n) ≃ Fin (k * n) := Equiv.refl _
  let e₂ : Fin (n * m) ≃ Fin (m * n) := transposeIdxEquiv n m
  let e₃ : Fin (k * m) ≃ Fin (m * k) := transposeIdxEquiv k m
  have hEq : matMulTensor F k n m =
      reindexTensor3 e₁ e₂ e₃ (cycleLeft (matMulTensor F m k n)) := by
    funext idxB idxC idxA
    simp only [reindexTensor3, cycleLeft, matMulTensor, e₁, e₂, e₃, transposeIdxEquiv,
      Equiv.refl_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap]
    refine if_congr ?_ rfl rfl
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3.symm, h1.symm, h2⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h2.symm, h3, h1.symm⟩⟩
  rw [hEq, bilinearRank_reindexTensor3, bilinearRank_cycleLeft]

/-- **Full Cyclic Invariance (`matMulTensor_cyclic_triple`):**
`R(⟨m, k, n⟩) = R(⟨k, n, m⟩) ∧ R(⟨m, k, n⟩) = R(⟨n, m, k⟩)`. -/
theorem matMulTensor_cyclic_triple {F : Type*} [CommSemiring F] (m k n : Nat) :
    bilinearRank (matMulTensor F m k n) = bilinearRank (matMulTensor F k n m) ∧
    bilinearRank (matMulTensor F m k n) = bilinearRank (matMulTensor F n m k) :=
  ⟨matMulTensor_cyclic_rank m k n,
    (matMulTensor_cyclic_rank m k n).trans (matMulTensor_cyclic_rank k n m)⟩

/-- **Transpose Symmetry (`matMulTensor_transpose_rank`):**
`R(⟨m, k, n⟩) = R(⟨n, k, m⟩)` via `(A * B)ᵀ = Bᵀ * Aᵀ`. -/
theorem matMulTensor_transpose_rank {F : Type*} [CommSemiring F] (m k n : Nat) :
    bilinearRank (matMulTensor F m k n) = bilinearRank (matMulTensor F n k m) := by
  let e₁ : Fin (n * k) ≃ Fin (k * n) := transposeIdxEquiv n k
  let e₂ : Fin (k * m) ≃ Fin (m * k) := transposeIdxEquiv k m
  let e₃ : Fin (n * m) ≃ Fin (m * n) := transposeIdxEquiv n m
  have hEq : matMulTensor F n k m =
      reindexTensor3 e₁ e₂ e₃ (swapLeftMid (matMulTensor F m k n)) := by
    funext idxA idxB idxC
    simp only [reindexTensor3, swapLeftMid, matMulTensor, e₁, e₂, e₃, transposeIdxEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap]
    refine if_congr ?_ rfl rfl
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩⟩
  rw [hEq, bilinearRank_reindexTensor3, bilinearRank_swapLeftMid]

/-- Matrix representation of the linear map `X ↦ P * X * Q` on flattened `m × k` matrices:
row `(i', j')`, column `(i, j)` has entry `P i' i * Q j j'`. -/
def sandwichMapMat {F : Type*} [Mul F] {m k : Nat}
    (P : Matrix (Fin m) (Fin m) F) (Q : Matrix (Fin k) (Fin k) F) :
    Matrix (Fin (m * k)) (Fin (m * k)) F :=
  fun idx' idx =>
    let p' := finProdFinEquiv.symm idx'
    let p := finProdFinEquiv.symm idx
    P p'.1 p.1 * Q p.2 p'.2

/-- `sandwichMapMat` acts on flattened matrices as `(P * A * Q)`. -/
theorem sandwichMapMat_mulVec {F : Type*} [CommSemiring F] {m k : Nat}
    (P : Matrix (Fin m) (Fin m) F) (Q : Matrix (Fin k) (Fin k) F)
    (A : Matrix (Fin m) (Fin k) F) :
    (sandwichMapMat P Q).mulVec (flattenMat A) = flattenMat (P * A * Q) := by
  funext idx'
  simp only [Matrix.mulVec, dotProduct, sandwichMapMat, flattenMat, Matrix.mul_apply]
  rw [sum_fin_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring

/-- **`GL`-Sandwiching Invariance of `matMulTensor` (`matMulTensor_gl_invariance`):**
For invertible matrices `P ∈ GL_m(F)`, `Q ∈ GL_k(F)`, `R ∈ GL_n(F)` (witnessed by inverses
`P', Q', R'`), the triple basis change `A ↦ P A Q'`, `B ↦ Q B R'`, `C ↦ P' C R` leaves
`matMulTensor F m k n` identically invariant, and any invertible basis change on the three
matrix spaces preserves `bilinearRank (matMulTensor F m k n)`. -/
theorem matMulTensor_gl_invariance {F : Type*} [CommSemiring F] {m k n : Nat}
    (P P' : Matrix (Fin m) (Fin m) F)
    (Q Q' : Matrix (Fin k) (Fin k) F)
    (R R' : Matrix (Fin n) (Fin n) F)
    (hP : P' * P = 1) (hQ : Q' * Q = 1) (hR : R' * R = 1) :
    mapModes (sandwichMapMat Pᵀ Q'ᵀ) (sandwichMapMat Qᵀ R'ᵀ) (sandwichMapMat P' R)
      (matMulTensor F m k n) = matMulTensor F m k n := by
  apply tensor3_eq_of_evalBilinear_eq
  intro x y
  let A := unflattenMat x
  let B := unflattenMat y
  have hx : x = flattenMat A := (flattenMat_unflattenMat x).symm
  have hy : y = flattenMat B := (flattenMat_unflattenMat y).symm
  rw [hx, hy, evalBilinear_matMulTensor]
  have hEval : ∀ (M₁ : Matrix (Fin (m * k)) (Fin (m * k)) F)
      (M₂ : Matrix (Fin (k * n)) (Fin (k * n)) F)
      (M₃ : Matrix (Fin (m * n)) (Fin (m * n)) F)
      (T : Tensor3 F (m * k) (k * n) (m * n))
      (u : Fin (m * k) → F) (v : Fin (k * n) → F),
      evalBilinear (mapModes M₁ M₂ M₃ T) u v =
        M₃.mulVec (evalBilinear T (M₁ᵀ.mulVec u) (M₂ᵀ.mulVec v)) := by
    intro M₁ M₂ M₃ T u v
    funext l'
    simp only [evalBilinear, mapModes, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc
      ∑ i' : Fin (m * k), ∑ j' : Fin (k * n),
          (∑ i : Fin (m * k), ∑ j : Fin (k * n), ∑ l : Fin (m * n),
            M₁ i' i * M₂ j' j * M₃ l' l * T i j l) * u i' * v j'
          = ∑ i' : Fin (m * k), ∑ j' : Fin (k * n),
              ∑ i : Fin (m * k), ∑ j : Fin (k * n), ∑ l : Fin (m * n),
                M₃ l' l * (T i j l * (M₁ i' i * u i') * (M₂ j' j * v j')) := by
            refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin (m * n), ∑ i : Fin (m * k), ∑ j : Fin (k * n),
            ∑ i' : Fin (m * k), ∑ j' : Fin (k * n),
              M₃ l' l * (T i j l * (M₁ i' i * u i') * (M₂ j' j * v j')) := by
            let f : (Fin (m * k) × Fin (k * n)) → (Fin (m * n) × Fin (m * k) × Fin (k * n)) → F :=
              fun p q =>
                M₃ l' q.1 * (T q.2.1 q.2.2 q.1 * (M₁ p.1 q.2.1 * u p.1) * (M₂ p.2 q.2.2 * v p.2))
            have hL :
                (∑ i' : Fin (m * k), ∑ j' : Fin (k * n),
                  ∑ i : Fin (m * k), ∑ j : Fin (k * n), ∑ l : Fin (m * n),
                    M₃ l' l * (T i j l * (M₁ i' i * u i') * (M₂ j' j * v j'))) =
                ∑ p : Fin (m * k) × Fin (k * n),
                  ∑ q : Fin (m * n) × Fin (m * k) × Fin (k * n), f p q := by
              simp only [f, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
              calc
                ∑ i : Fin (m * k), ∑ j : Fin (k * n), ∑ l : Fin (m * n),
                    M₃ l' l * (T i j l * (M₁ i' i * u i') * (M₂ j' j * v j'))
                    = ∑ i : Fin (m * k), ∑ l : Fin (m * n), ∑ j : Fin (k * n),
                        M₃ l' l * (T i j l * (M₁ i' i * u i') * (M₂ j' j * v j')) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ l : Fin (m * n), ∑ i : Fin (m * k), ∑ j : Fin (k * n),
                      M₃ l' l * (T i j l * (M₁ i' i * u i') * (M₂ j' j * v j')) := Finset.sum_comm
            have hR :
                (∑ l : Fin (m * n), ∑ i : Fin (m * k), ∑ j : Fin (k * n),
                  ∑ i' : Fin (m * k), ∑ j' : Fin (k * n),
                    M₃ l' l * (T i j l * (M₁ i' i * u i') * (M₂ j' j * v j'))) =
                ∑ q : Fin (m * n) × Fin (m * k) × Fin (k * n),
                  ∑ p : Fin (m * k) × Fin (k * n), f p q := by
              simp only [f, Fintype.sum_prod_type]
            rw [hL, hR, Finset.sum_comm]
      _ = ∑ l : Fin (m * n), M₃ l' l *
            ∑ i : Fin (m * k), ∑ j : Fin (k * n),
              T i j l * (∑ i' : Fin (m * k), M₁ i' i * u i') *
                (∑ j' : Fin (k * n), M₂ j' j * v j') := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc (T i j l), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => by ring
  rw [hEval]
  have hT1 : (sandwichMapMat Pᵀ Q'ᵀ)ᵀ = sandwichMapMat P Q' := by
    ext idx' idx
    simp [sandwichMapMat, Matrix.transpose_apply]
  have hT2 : (sandwichMapMat Qᵀ R'ᵀ)ᵀ = sandwichMapMat Q R' := by
    ext idx' idx
    simp [sandwichMapMat, Matrix.transpose_apply]
  rw [hT1, hT2, sandwichMapMat_mulVec, sandwichMapMat_mulVec, evalBilinear_matMulTensor,
    sandwichMapMat_mulVec]
  congr 1
  calc
    P' * (P * A * Q' * (Q * B * R')) * R
        = (P' * P) * A * (Q' * Q) * B * (R' * R) := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin m) (Fin m) F) * A * (1 : Matrix (Fin k) (Fin k) F) * B *
          (1 : Matrix (Fin n) (Fin n) F) := by rw [hP, hQ, hR]
    _ = A * B := by simp only [Matrix.one_mul, Matrix.mul_one]

/-! ## Section 4: Slice Spaces, Matrix-Family Rank, and the Substitution Method -/

/-- Left slice `L_i : Matrix (Fin b) (Fin c) F` of a 3-tensor `T : Tensor3 F a b c`. -/
def leftSlice {F : Type*} {a b c : Nat} (T : Tensor3 F a b c) (i : Fin a) :
    Matrix (Fin b) (Fin c) F :=
  fun j k => T i j k

/-- Middle slice `M_j : Matrix (Fin a) (Fin c) F` of a 3-tensor `T : Tensor3 F a b c`. -/
def midSlice {F : Type*} {a b c : Nat} (T : Tensor3 F a b c) (j : Fin b) :
    Matrix (Fin a) (Fin c) F :=
  fun i k => T i j k

/-- Right slice `R_k : Matrix (Fin a) (Fin b) F` of a 3-tensor `T : Tensor3 F a b c`. -/
def rightSlice {F : Type*} {a b c : Nat} (T : Tensor3 F a b c) (k : Fin c) :
    Matrix (Fin a) (Fin b) F :=
  fun i j => T i j k

/-- Rank-1 matrix `u ⊗ v` (`Matrix.vecMulVec u v`). -/
def rankOneMat {F : Type*} [Mul F] {m n : Nat} (u : Fin m → F) (v : Fin n → F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j => u i * v j

/-- A family of `s` matrices `S : Fin s → Matrix (Fin m) (Fin n) F` has **simultaneous rank at most
`r`** (`HasMatrixFamilyRank S r`) if every slice `S l` lies in the span of `r` rank-1 matrices
`u_t ⊗ v_t` (equivalently, the 3-tensor `l ↦ S l` has bilinear rank `≤ r`). -/
def HasMatrixFamilyRank {F : Type*} [CommSemiring F] {s m n : Nat}
    (S : Fin s → Matrix (Fin m) (Fin n) F) (r : Nat) : Prop :=
  HasBilinearDecomp (fun l i j => S l i j) r

/-- Reformulation of `HasMatrixFamilyRank S r`: there exist `r` rank-1 matrices `u_t ⊗ v_t` and
coefficients `c : Fin s → Fin r → F` such that `S l = ∑ t, c l t • rankOneMat (u t) (v t)`. -/
theorem hasMatrixFamilyRank_iff {F : Type*} [CommSemiring F] {s m n r : Nat}
    (S : Fin s → Matrix (Fin m) (Fin n) F) :
    HasMatrixFamilyRank S r ↔
      ∃ (u : Fin r → Fin m → F) (v : Fin r → Fin n → F) (c : Fin s → Fin r → F),
        ∀ l : Fin s, S l = ∑ t : Fin r, c l t • rankOneMat (u t) (v t) := by
  constructor
  · rintro ⟨D⟩
    refine ⟨D.mid, D.right, fun l t => D.left t l, fun l => ?_⟩
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat]
    rw [D.decomp l i j]
    refine Finset.sum_congr rfl fun t _ => by ring
  · rintro ⟨u, v, c, h⟩
    refine ⟨⟨fun t l => c l t, u, v, fun l i j => ?_⟩⟩
    have hl := congrFun (congrFun (h l) i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat] at hl
    rw [hl]
    refine Finset.sum_congr rfl fun t _ => by ring

/-- **Left-Right Multiplication Invariance on Matrix-Family Rank (`HasMatrixFamilyRank.mul_left_right`):**
Multiplying every slice `S l` on the left by `L` and on the right by `R` preserves
`HasMatrixFamilyRank · r`. -/
theorem HasMatrixFamilyRank.mul_left_right {F : Type*} [CommSemiring F] {s m n m' n' r : Nat}
    {S : Fin s → Matrix (Fin m) (Fin n) F}
    (h : HasMatrixFamilyRank S r)
    (L : Matrix (Fin m') (Fin m) F) (R : Matrix (Fin n) (Fin n') F) :
    HasMatrixFamilyRank (fun l => L * S l * R) r := by
  rw [hasMatrixFamilyRank_iff] at h ⊢
  obtain ⟨u, v, c, hc⟩ := h
  refine ⟨fun t => L.mulVec (u t), fun t => Rᵀ.mulVec (v t), c, fun l => ?_⟩
  ext i' j'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ j : Fin n, (∑ i : Fin m, L i' i * S l i j) * R j j'
        = ∑ j : Fin n, (∑ i : Fin m, L i' i * ∑ t : Fin r, c l t * (u t i * v t j)) * R j j' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hij := congrFun (congrFun (hc l) i) j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat] at hij
          rw [hij]
    _ = ∑ j : Fin n, ∑ i : Fin m, ∑ t : Fin r,
          c l t * (L i' i * u t i) * (R j j' * v t j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin r, ∑ i : Fin m, ∑ j : Fin n,
          c l t * (L i' i * u t i) * (R j j' * v t j) := by
          calc
            ∑ j : Fin n, ∑ i : Fin m, ∑ t : Fin r,
                c l t * (L i' i * u t i) * (R j j' * v t j)
                = ∑ j : Fin n, ∑ t : Fin r, ∑ i : Fin m,
                    c l t * (L i' i * u t i) * (R j j' * v t j) := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ t : Fin r, ∑ j : Fin n, ∑ i : Fin m,
                  c l t * (L i' i * u t i) * (R j j' * v t j) := Finset.sum_comm
            _ = ∑ t : Fin r, ∑ i : Fin m, ∑ j : Fin n,
                  c l t * (L i' i * u t i) * (R j j' * v t j) := by
                  refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t : Fin r, c l t *
          ((∑ i : Fin m, L i' i * u t i) * (∑ j : Fin n, R j j' * v t j)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Every left slice `leftSlice T i` of a rank-`r` tensor lies in the `F`-span of `r` rank-1
matrices `D.mid t ⊗ D.right t`. -/
theorem leftSlice_mem_span_of_decomp {F : Type*} [Field F] {a b c r : Nat}
    {T : Tensor3 F a b c} (D : BilinearDecomp F T r) (i : Fin a) :
    leftSlice T i ∈ Submodule.span F (Set.range fun t : Fin r => rankOneMat (D.mid t) (D.right t)) := by
  have hEq : leftSlice T i = ∑ t : Fin r, D.left t i • rankOneMat (D.mid t) (D.right t) := by
    ext j k
    simp only [leftSlice, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat, D.decomp]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hEq]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨t, rfl⟩

/-- **Left Slice Dimension Lower Bound (`rank_ge_leftSliceDim`):**
Over any field `F`, `Module.finrank F (Submodule.span F (Set.range (leftSlice T))) ≤ bilinearRank T`. -/
theorem rank_ge_leftSliceDim {F : Type*} [Field F] {a b c : Nat} (T : Tensor3 F a b c) :
    Module.finrank F (Submodule.span F (Set.range (leftSlice T))) ≤ bilinearRank T := by
  classical
  obtain ⟨D⟩ := hasBilinearDecomp_bilinearRank T
  let g : Fin (bilinearRank T) → Matrix (Fin b) (Fin c) F :=
    fun t => rankOneMat (D.mid t) (D.right t)
  let V := Submodule.span F (Set.range g)
  have hle : Submodule.span F (Set.range (leftSlice T)) ≤ V := by
    rw [Submodule.span_le]
    rintro M ⟨i, rfl⟩
    exact leftSlice_mem_span_of_decomp D i
  calc
    Module.finrank F (Submodule.span F (Set.range (leftSlice T)))
        ≤ Module.finrank F V := Submodule.finrank_mono hle
    _ ≤ (Set.range g).toFinset.card := finrank_span_le_card _
    _ = (Finset.univ.image g).card := by rw [Set.toFinset_range]
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = bilinearRank T := Fintype.card_fin _

/-- **Middle Slice Dimension Lower Bound (`rank_ge_midSliceDim`):**
Over any field `F`, `Module.finrank F (Submodule.span F (Set.range (midSlice T))) ≤ bilinearRank T`. -/
theorem rank_ge_midSliceDim {F : Type*} [Field F] {a b c : Nat} (T : Tensor3 F a b c) :
    Module.finrank F (Submodule.span F (Set.range (midSlice T))) ≤ bilinearRank T := by
  have hEq : midSlice T = leftSlice (swapLeftMid T) := rfl
  rw [hEq, ← bilinearRank_swapLeftMid T]
  exact rank_ge_leftSliceDim (swapLeftMid T)

/-- **Right Slice Dimension Lower Bound (`rank_ge_rightSliceDim`):**
Over any field `F`, `Module.finrank F (Submodule.span F (Set.range (rightSlice T))) ≤ bilinearRank T`. -/
theorem rank_ge_rightSliceDim {F : Type*} [Field F] {a b c : Nat} (T : Tensor3 F a b c) :
    Module.finrank F (Submodule.span F (Set.range (rightSlice T))) ≤ bilinearRank T := by
  have hEq : rightSlice T = leftSlice (cycleLeft (cycleLeft T)) := rfl
  rw [hEq, ← bilinearRank_cycleLeft T, ← bilinearRank_cycleLeft (cycleLeft T)]
  exact rank_ge_leftSliceDim (cycleLeft (cycleLeft T))

/-- If the left slices of `T` are linearly independent over `F`, then `a ≤ bilinearRank T`. -/
theorem rank_ge_of_linearIndependent_leftSlice {F : Type*} [Field F] {a b c : Nat}
    (T : Tensor3 F a b c) (hli : LinearIndependent F (leftSlice T)) :
    a ≤ bilinearRank T := by
  have hdim : Module.finrank F (Submodule.span F (Set.range (leftSlice T))) = a := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hlb := rank_ge_leftSliceDim T
  rw [hdim] at hlb
  exact hlb

/-- The left slices of `matMulTensor F m k n` are linearly independent over any `[Field F]`
whenever `1 ≤ n`. -/
theorem linearIndependent_leftSlice_matMulTensor {F : Type*} [Field F] {m k n : Nat}
    (hn : 1 ≤ n) :
    LinearIndependent F (leftSlice (matMulTensor F m k n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idxA
  set pA := finProdFinEquiv.symm idxA
  let l₀ : Fin n := ⟨0, hn⟩
  have hEntry := congrFun (congrFun hg (finProdFinEquiv (pA.2, l₀))) (finProdFinEquiv (pA.1, l₀))
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, leftSlice,
    matMulTensor] at hEntry
  rw [Finset.sum_eq_single idxA] at hEntry
  · simpa [pA] using hEntry
  · intro idx' _ hne
    have hneqPair : finProdFinEquiv.symm idx' ≠ pA := by
      intro hpair
      apply hne
      exact finProdFinEquiv.symm.injective hpair
    simp only [Equiv.symm_apply_apply]
    split_ifs with hcond
    · exfalso
      apply hneqPair
      exact Prod.ext hcond.1 hcond.2.1
    · ring
  · intro h; exact absurd (Finset.mem_univ idxA) h

/-- **Trivial Slice Lower Bounds for `⟨m, k, n⟩` (`matMulTensor_trivial_lower_bounds`):**
Over every field `F`, for positive `m, k, n`:
`max (m * k) (max (k * n) (m * n)) ≤ bilinearRank (matMulTensor F m k n)`. -/
theorem matMulTensor_trivial_lower_bounds {F : Type*} [Field F] {m k n : Nat}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    max (m * k) (max (k * n) (m * n)) ≤ bilinearRank (matMulTensor F m k n) := by
  have h1 : m * k ≤ bilinearRank (matMulTensor F m k n) :=
    rank_ge_of_linearIndependent_leftSlice _ (linearIndependent_leftSlice_matMulTensor hn)
  have h2 : k * n ≤ bilinearRank (matMulTensor F m k n) := by
    rw [matMulTensor_cyclic_rank m k n]
    exact rank_ge_of_linearIndependent_leftSlice _ (linearIndependent_leftSlice_matMulTensor hm)
  have h3 : m * n ≤ bilinearRank (matMulTensor F m k n) := by
    rw [(matMulTensor_cyclic_triple m k n).2, Nat.mul_comm m n]
    exact rank_ge_of_linearIndependent_leftSlice _ (linearIndependent_leftSlice_matMulTensor hk)
  omega

/-- **Exact Rank of Matrix–Vector Multiplication (`matMulTensor_rank_vec`):**
For every field `F` and positive `m, k`, `R(⟨m, k, 1⟩) = m * k` (and by symmetry
`R(⟨1, k, n⟩) = k * n` and `R(⟨m, 1, n⟩) = m * n`). -/
theorem matMulTensor_rank_vec {F : Type*} [Field F] {m k : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    bilinearRank (matMulTensor F m k 1) = m * k := by
  apply le_antisymm
  · rw [bilinearRank_le_iff]
    refine ⟨⟨fun t => stdBasisVec t,
      fun t => stdBasisVec (finProdFinEquiv ((finProdFinEquiv.symm t).2, 0)),
      fun t => stdBasisVec (finProdFinEquiv ((finProdFinEquiv.symm t).1, 0)),
      fun idxA idxB idxC => ?_⟩⟩
    rw [Finset.sum_eq_single idxA]
    · simp only [matMulTensor, stdBasisVec, ↓reduceIte, one_mul]
      have hb : idxB = finProdFinEquiv ((finProdFinEquiv.symm idxA).2, 0) ↔
          (finProdFinEquiv.symm idxA).2 = (finProdFinEquiv.symm idxB).1 := by
        constructor
        · intro h; rw [h, Equiv.symm_apply_apply]
        · intro h
          apply finProdFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext h.symm (Subsingleton.elim _ _)
      have hc : idxC = finProdFinEquiv ((finProdFinEquiv.symm idxA).1, 0) ↔
          (finProdFinEquiv.symm idxA).1 = (finProdFinEquiv.symm idxC).1 := by
        constructor
        · intro h; rw [h, Equiv.symm_apply_apply]
        · intro h
          apply finProdFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext h.symm (Subsingleton.elim _ _)
      have hlast : (finProdFinEquiv.symm idxB).2 = (finProdFinEquiv.symm idxC).2 :=
        Subsingleton.elim _ _
      by_cases h1 : (finProdFinEquiv.symm idxA).1 = (finProdFinEquiv.symm idxC).1 <;>
      by_cases h2 : (finProdFinEquiv.symm idxA).2 = (finProdFinEquiv.symm idxB).1
      · have h123 : (finProdFinEquiv.symm idxA).1 = (finProdFinEquiv.symm idxC).1 ∧
            (finProdFinEquiv.symm idxA).2 = (finProdFinEquiv.symm idxB).1 ∧
            (finProdFinEquiv.symm idxB).2 = (finProdFinEquiv.symm idxC).2 := ⟨h1, h2, hlast⟩
        split_ifs <;> first | exact (mul_one (1 : F)).symm | (exfalso; tauto)
      · have hnb : idxB ≠ finProdFinEquiv ((finProdFinEquiv.symm idxA).2, 0) := mt hb.mp h2
        split_ifs <;> first | exact (zero_mul _).symm | rfl | (exfalso; tauto)
      · have hnc : idxC ≠ finProdFinEquiv ((finProdFinEquiv.symm idxA).1, 0) := mt hc.mp h1
        split_ifs <;> first | exact (mul_zero _).symm | rfl | (exfalso; tauto)
      · have hnb : idxB ≠ finProdFinEquiv ((finProdFinEquiv.symm idxA).2, 0) := mt hb.mp h2
        split_ifs <;> first | exact (zero_mul _).symm | rfl | (exfalso; tauto)
    · intro t _ hne
      simp [stdBasisVec, hne.symm]
    · intro h; exact absurd (Finset.mem_univ idxA) h
  · have h := matMulTensor_trivial_lower_bounds (F := F) hm hk (le_refl 1)
    omega

/-- **Winograd / Hopcroft–Kerr Core Substitution Lemma (`substitution_drop_lemma`):**
Suppose a subspace `W ⊆ Matrix (Fin m) (Fin n) F` is spanned by `r + 1` rank-1 matrices
`u_t ⊗ v_t`, and `A = ∑ t, α_t • (u_t ⊗ v_t)` has `α_{t₀} ≠ 0`. Then for every `B ∈ W` there
exists `c : F` such that `B - c • A` lies in the span of the remaining `r` rank-1 matrices
`{u_t ⊗ v_t : t ≠ t₀}`. -/
theorem substitution_drop_lemma {F : Type*} [Field F] {m n r : Nat}
    (u : Fin (r + 1) → Fin m → F) (v : Fin (r + 1) → Fin n → F)
    (α : Fin (r + 1) → F) (t₀ : Fin (r + 1)) (hα : α t₀ ≠ 0)
    (A : Matrix (Fin m) (Fin n) F)
    (hA : A = ∑ t : Fin (r + 1), α t • rankOneMat (u t) (v t))
    (B : Matrix (Fin m) (Fin n) F)
    (hB : B ∈ Submodule.span F (Set.range fun t : Fin (r + 1) => rankOneMat (u t) (v t))) :
    ∃ (c : F) (β : Fin r → F),
      B - c • A = ∑ s : Fin r, β s • rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hB
  obtain ⟨γ, hγ⟩ := hB
  let c : F := γ t₀ * (α t₀)⁻¹
  refine ⟨c, fun s => γ (t₀.succAbove s) - c * α (t₀.succAbove s), ?_⟩
  rw [← hγ, hA, Fin.sum_univ_succAbove _ t₀, Fin.sum_univ_succAbove _ t₀]
  have hcancel : γ t₀ - c * α t₀ = 0 := by
    simp only [c, mul_assoc, inv_mul_cancel₀ hα, mul_one, sub_self]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
  have hsum :
      (∑ s : Fin r, (γ (t₀.succAbove s) - c * α (t₀.succAbove s)) *
          rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) i j) =
      (∑ s : Fin r, γ (t₀.succAbove s) * rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) i j) -
        ∑ s : Fin r, c * (α (t₀.succAbove s) *
          rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsum]
  have hterm0 : γ t₀ * rankOneMat (u t₀) (v t₀) i j - c * (α t₀ * rankOneMat (u t₀) (v t₀) i j) = 0 := by
    calc
      γ t₀ * rankOneMat (u t₀) (v t₀) i j - c * (α t₀ * rankOneMat (u t₀) (v t₀) i j)
          = (γ t₀ - c * α t₀) * rankOneMat (u t₀) (v t₀) i j := by ring
      _ = 0 := by rw [hcancel, zero_mul]
  calc
    γ t₀ * rankOneMat (u t₀) (v t₀) i j +
        (∑ s : Fin r, γ (t₀.succAbove s) * rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) i j) -
      c * (α t₀ * rankOneMat (u t₀) (v t₀) i j +
        ∑ s : Fin r, α (t₀.succAbove s) * rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) i j)
        = (γ t₀ * rankOneMat (u t₀) (v t₀) i j - c * (α t₀ * rankOneMat (u t₀) (v t₀) i j)) +
          ((∑ s : Fin r, γ (t₀.succAbove s) * rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) i j) -
            ∑ s : Fin r, c * (α (t₀.succAbove s) *
              rankOneMat (u (t₀.succAbove s)) (v (t₀.succAbove s)) i j)) := by
          rw [mul_add, Finset.mul_sum]; ring
    _ = _ := by rw [hterm0, zero_add]

/-- **Quotient / Subspace Slice-Elimination Lemma (`matrixFamily_substitution_step`):**
If a finite family of `s + 1` matrices `S : Fin (s + 1) → Matrix (Fin m) (Fin n) F` has
`HasMatrixFamilyRank S (r + 1)` and `S 0 ≠ 0`, then there exist scalars `c : Fin s → F` such that
the residual family `i ↦ S i.succ - c i • S 0` has `HasMatrixFamilyRank · r`. -/
theorem matrixFamily_substitution_step {F : Type*} [Field F] {s m n r : Nat}
    (S : Fin (s + 1) → Matrix (Fin m) (Fin n) F)
    (hS0 : S 0 ≠ 0)
    (hrank : HasMatrixFamilyRank S (r + 1)) :
    ∃ c : Fin s → F,
      HasMatrixFamilyRank (fun i : Fin s => S i.succ - c i • S 0) r := by
  rw [hasMatrixFamilyRank_iff] at hrank
  obtain ⟨u, v, coeff, hdecomp⟩ := hrank
  have hnonzero : ∃ t₀ : Fin (r + 1), coeff 0 t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hS0
    rw [hdecomp 0]
    exact Finset.sum_eq_zero fun t _ => by simp [hall t]
  obtain ⟨t₀, ht₀⟩ := hnonzero
  have hstep : ∀ i : Fin s, ∃ (ci : F) (β : Fin r → F),
      S i.succ - ci • S 0 =
        ∑ j : Fin r, β j • rankOneMat (u (t₀.succAbove j)) (v (t₀.succAbove j)) := by
    intro i
    have hmem : S i.succ ∈
        Submodule.span F (Set.range fun t : Fin (r + 1) => rankOneMat (u t) (v t)) := by
      rw [hdecomp i.succ]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨t, rfl⟩
    exact substitution_drop_lemma u v (coeff 0) t₀ ht₀ (S 0) (hdecomp 0) (S i.succ) hmem
  choose c β hβ using hstep
  refine ⟨c, ?_⟩
  rw [hasMatrixFamilyRank_iff]
  exact ⟨fun j => u (t₀.succAbove j), fun j => v (t₀.succAbove j), β, hβ⟩

/-- **Alder–Strassen / Brockett–Dobkin Slice Drop (`alder_strassen_slice_drop`):**
If `S : Fin (s + 1) → Matrix (Fin m) (Fin n) F` has `S 0 ≠ 0` and `HasMatrixFamilyRank S r`, then
`1 ≤ r` and there exist `c : Fin s → F` such that `i ↦ S i.succ - c i • S 0` has
`HasMatrixFamilyRank · (r - 1)`. -/
theorem alder_strassen_slice_drop {F : Type*} [Field F] {s m n r : Nat}
    (S : Fin (s + 1) → Matrix (Fin m) (Fin n) F)
    (hS0 : S 0 ≠ 0)
    (hrank : HasMatrixFamilyRank S r) :
    1 ≤ r ∧ ∃ c : Fin s → F,
      HasMatrixFamilyRank (fun i : Fin s => S i.succ - c i • S 0) (r - 1) := by
  cases r with
  | zero =>
    rw [hasMatrixFamilyRank_iff] at hrank
    obtain ⟨_, _, _, hc⟩ := hrank
    exfalso
    apply hS0
    simpa using hc 0
  | succ r' =>
    exact ⟨Nat.succ_pos r', matrixFamily_substitution_step S hS0 hrank⟩

/-- **Hopcroft–Kerr / Winograd Row-Substitution Lemma (`row_substitution_drop`):**
Suppose a family of `s` matrices `S : Fin s → Matrix (Fin (m + 1)) (Fin n) F` has
`HasMatrixFamilyRank S r`, and row `0` is not identically zero across the family. Then `1 ≤ r` and
there exists `d : Fin m → F` such that the reduced `m × n` family
`(l, i, j) ↦ S l i.succ j - d i * S l 0 j` has `HasMatrixFamilyRank · (r - 1)`. -/
theorem row_substitution_drop {F : Type*} [Field F] {s m n r : Nat}
    (S : Fin s → Matrix (Fin (m + 1)) (Fin n) F)
    (hrank : HasMatrixFamilyRank S r)
    (hrow0 : ∃ (l₀ : Fin s) (j₀ : Fin n), S l₀ 0 j₀ ≠ 0) :
    1 ≤ r ∧ ∃ d : Fin m → F,
      HasMatrixFamilyRank
        (fun l : Fin s => Matrix.of fun (i : Fin m) (j : Fin n) => S l i.succ j - d i * S l 0 j)
        (r - 1) := by
  rw [hasMatrixFamilyRank_iff] at hrank
  obtain ⟨u, v, coeff, hdecomp⟩ := hrank
  have hex : ∃ t₀ : Fin r, u t₀ 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hrow0 with ⟨l₀, j₀, hlj⟩
    apply hlj
    have h0 := congrFun (congrFun (hdecomp l₀) 0) j₀
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat] at h0
    rw [h0]
    exact Finset.sum_eq_zero fun t _ => by simp [hall t]
  obtain ⟨t₀, ht₀⟩ := hex
  cases r with
  | zero => exact t₀.elim0
  | succ r' =>
    refine ⟨Nat.succ_pos r', ?_⟩
    let d : Fin m → F := fun i => u t₀ i.succ * (u t₀ 0)⁻¹
    refine ⟨d, ?_⟩
    simp only [Nat.add_sub_cancel]
    rw [hasMatrixFamilyRank_iff]
    refine ⟨fun t i => u (t₀.succAbove t) i.succ - d i * u (t₀.succAbove t) 0,
      fun t => v (t₀.succAbove t),
      fun l t => coeff l (t₀.succAbove t),
      fun l => ?_⟩
    ext i j
    have hsucc := congrFun (congrFun (hdecomp l) i.succ) j
    have hzero := congrFun (congrFun (hdecomp l) 0) j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat]
      at hsucc hzero ⊢
    rw [hsucc, hzero, Fin.sum_univ_succAbove _ t₀, Fin.sum_univ_succAbove _ t₀]
    have hkill : u t₀ i.succ - d i * u t₀ 0 = 0 := by
      simp only [d, mul_assoc, inv_mul_cancel₀ ht₀, mul_one, sub_self]
    rw [mul_add, Finset.mul_sum]
    have hterm0 : coeff l t₀ * (u t₀ i.succ * v t₀ j) -
        d i * (coeff l t₀ * (u t₀ 0 * v t₀ j)) = 0 := by
      calc
        coeff l t₀ * (u t₀ i.succ * v t₀ j) - d i * (coeff l t₀ * (u t₀ 0 * v t₀ j))
            = coeff l t₀ * (u t₀ i.succ - d i * u t₀ 0) * v t₀ j := by ring
        _ = 0 := by rw [hkill, mul_zero, zero_mul]
    calc
      coeff l t₀ * (u t₀ i.succ * v t₀ j) +
          (∑ x : Fin r', coeff l (t₀.succAbove x) * (u (t₀.succAbove x) i.succ * v (t₀.succAbove x) j)) -
        (d i * (coeff l t₀ * (u t₀ 0 * v t₀ j)) +
          ∑ x : Fin r', d i * (coeff l (t₀.succAbove x) * (u (t₀.succAbove x) 0 * v (t₀.succAbove x) j)))
          = (coeff l t₀ * (u t₀ i.succ * v t₀ j) - d i * (coeff l t₀ * (u t₀ 0 * v t₀ j))) +
            ((∑ x : Fin r', coeff l (t₀.succAbove x) * (u (t₀.succAbove x) i.succ * v (t₀.succAbove x) j)) -
              ∑ x : Fin r', d i * (coeff l (t₀.succAbove x) * (u (t₀.succAbove x) 0 * v (t₀.succAbove x) j))) := by
            ring
      _ = ∑ x : Fin r',
            coeff l (t₀.succAbove x) *
              ((u (t₀.succAbove x) i.succ - d i * u (t₀.succAbove x) 0) * v (t₀.succAbove x) j) := by
            rw [hterm0, zero_add, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring

/-- **Column-Substitution Dual (`col_substitution_drop`):**
If column `0` is not identically zero across `S : Fin s → Matrix (Fin m) (Fin (n + 1)) F` and
`HasMatrixFamilyRank S r`, then `1 ≤ r` and there exists `d : Fin n → F` such that the reduced
`m × n` family `(l, i, j) ↦ S l i j.succ - d j * S l i 0` has `HasMatrixFamilyRank · (r - 1)`. -/
theorem col_substitution_drop {F : Type*} [Field F] {s m n r : Nat}
    (S : Fin s → Matrix (Fin m) (Fin (n + 1)) F)
    (hrank : HasMatrixFamilyRank S r)
    (hcol0 : ∃ (l₀ : Fin s) (i₀ : Fin m), S l₀ i₀ 0 ≠ 0) :
    1 ≤ r ∧ ∃ d : Fin n → F,
      HasMatrixFamilyRank
        (fun l : Fin s => Matrix.of fun (i : Fin m) (j : Fin n) => S l i j.succ - d j * S l i 0)
        (r - 1) := by
  have hT : HasMatrixFamilyRank (fun l => (S l)ᵀ) r := by
    rw [hasMatrixFamilyRank_iff] at hrank ⊢
    obtain ⟨u, v, c, hc⟩ := hrank
    refine ⟨v, u, c, fun l => ?_⟩
    ext i j
    have hij := congrFun (congrFun (hc l) j) i
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      rankOneMat] at hij ⊢
    rw [hij]
    refine Finset.sum_congr rfl fun t _ => by ring
  rcases hcol0 with ⟨l₀, i₀, hli⟩
  obtain ⟨hpos, d, hd⟩ := row_substitution_drop (fun l => (S l)ᵀ) hT ⟨l₀, i₀, hli⟩
  refine ⟨hpos, d, ?_⟩
  rw [hasMatrixFamilyRank_iff] at hd ⊢
  obtain ⟨u, v, c, hc⟩ := hd
  refine ⟨v, u, c, fun l => ?_⟩
  ext i j
  have hij := congrFun (congrFun (hc l) j) i
  simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, rankOneMat] at hij ⊢
  rw [hij]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- **Lower Bound by Matrix-Family Dimension (`rank_ge_row_col_space_dim`):**
Over any field `F`, if a matrix family `S : Fin s → Matrix (Fin m) (Fin n) F` has
`HasMatrixFamilyRank S r`, then `r` is at least:
1. the dimension of `span {S l : l ∈ Fin s}`, and
2. the matrix rank of every linear combination `∑ l, α l • S l`. -/
theorem rank_ge_row_col_space_dim {F : Type*} [Field F] {s m n r : Nat}
    (S : Fin s → Matrix (Fin m) (Fin n) F)
    (hrank : HasMatrixFamilyRank S r) :
    Module.finrank F (Submodule.span F (Set.range S)) ≤ r ∧
    (∀ α : Fin s → F, (∑ l : Fin s, α l • S l).rank ≤ r) := by
  constructor
  · have h1 := rank_ge_leftSliceDim (fun l i j => S l i j)
    have h2 : bilinearRank (fun l i j => S l i j) ≤ r :=
      (bilinearRank_le_iff _).mpr hrank
    have hEq : leftSlice (fun l i j => S l i j) = S := rfl
    rw [hEq] at h1
    exact le_trans h1 h2
  · intro α
    rw [hasMatrixFamilyRank_iff] at hrank
    obtain ⟨u, v, c, hc⟩ := hrank
    let M : Matrix (Fin m) (Fin n) F := ∑ l : Fin s, α l • S l
    let U : Matrix (Fin m) (Fin r) F := fun i t => (∑ l : Fin s, α l * c l t) * u t i
    let V : Matrix (Fin r) (Fin n) F := fun t j => v t j
    have hUV : M = U * V := by
      ext i j
      simp only [M, U, V, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ l : Fin s, α l * S l i j
            = ∑ l : Fin s, α l * ∑ t : Fin r, c l t * (u t i * v t j) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hij := congrFun (congrFun (hc l) i) j
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat] at hij
              rw [hij]
        _ = ∑ l : Fin s, ∑ t : Fin r, (α l * c l t) * u t i * v t j := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : Fin r, ∑ l : Fin s, (α l * c l t) * u t i * v t j := Finset.sum_comm
        _ = ∑ t : Fin r, (∑ l : Fin s, α l * c l t) * u t i * v t j := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
    change M.rank ≤ r
    rw [hUV]
    calc
      (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ r := Matrix.rank_le_width U

/-- **Iterated Slice-Substitution Lower Bound for `⟨2, 2, n⟩` (`matMulTensor_two_by_two_by_n_ge`):**
For every field `F` and `n ≥ 1`, eliminating the two top-row left slices via
`alder_strassen_slice_drop` and projecting onto the untouched bottom row of `C` yields
`2 * n + 2 ≤ bilinearRank (matMulTensor F 2 2 n)` (giving `≥ 6` at `n = 2`). -/
theorem matMulTensor_two_by_two_by_n_ge {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n) :
    2 * n + 2 ≤ bilinearRank (matMulTensor F 2 2 n) := by
  set r := bilinearRank (matMulTensor F 2 2 n)
  have hr : HasMatrixFamilyRank (leftSlice (matMulTensor F 2 2 n)) r :=
    hasBilinearDecomp_bilinearRank (matMulTensor F 2 2 n)
  let S : Fin 4 → Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
    leftSlice (matMulTensor F 2 2 n)
  have hsym0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = (0, 0) := by decide
  have hsym1 : finProdFinEquiv.symm (1 : Fin (2 * 2)) = (0, 1) := by decide
  have hsym2 : finProdFinEquiv.symm (2 : Fin (2 * 2)) = (1, 0) := by decide
  have hsym3 : finProdFinEquiv.symm (3 : Fin (2 * 2)) = (1, 1) := by decide
  have hS0 : S 0 ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 (finProdFinEquiv (0, ⟨0, hn⟩)))
      (finProdFinEquiv (0, ⟨0, hn⟩))
    simp [S, leftSlice, matMulTensor, hsym0] at hEntry
  obtain ⟨hr1, c₁, hstep1⟩ := alder_strassen_slice_drop S hS0 hr
  let S₁ : Fin 3 → Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
    fun i => S i.succ - c₁ i • S 0
  have hS1 : S₁ 0 ≠ 0 := by
    intro h0
    have hEntry := congrFun (congrFun h0 (finProdFinEquiv (1, ⟨0, hn⟩)))
      (finProdFinEquiv (0, ⟨0, hn⟩))
    have h0succ : ((0 : Fin 3).succ : Fin 4) = (1 : Fin (2 * 2)) := rfl
    simp [S₁, S, leftSlice, matMulTensor, h0succ, hsym0, hsym1] at hEntry
  obtain ⟨hr2, c₂, hstep2⟩ := alder_strassen_slice_drop S₁ hS1 hstep1
  let R : Matrix (Fin (2 * n)) (Fin (1 * n)) F :=
    fun idxC idxL => if idxC = finProdFinEquiv (1, (finProdFinEquiv.symm idxL).2) then 1 else 0
  have hproj := hstep2.mul_left_right (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F) R
  have hEqMat :
      (fun i : Fin (1 * 2) =>
        (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F) *
          (S₁ i.succ - c₂ i • S₁ 0) * R) =
      leftSlice (matMulTensor F 1 2 n) := by
    funext i
    ext idxB idxL
    rw [Matrix.one_mul, Matrix.mul_apply]
    have hsumR :
        (∑ x : Fin (2 * n), (S₁ i.succ - c₂ i • S₁ 0) idxB x * R x idxL) =
        (S₁ i.succ - c₂ i • S₁ 0) idxB (finProdFinEquiv (1, (finProdFinEquiv.symm idxL).2)) := by
      simp only [R, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsumR]
    have hkill0 : S 0 idxB (finProdFinEquiv (1, (finProdFinEquiv.symm idxL).2)) = 0 := by
      simp [S, leftSlice, matMulTensor, hsym0]
    have h0succ : ((0 : Fin 3).succ : Fin 4) = (1 : Fin (2 * 2)) := rfl
    have hkill1 : S (0 : Fin 3).succ idxB (finProdFinEquiv (1, (finProdFinEquiv.symm idxL).2)) = 0 := by
      simp [S, leftSlice, matMulTensor, h0succ, hsym1]
    simp only [S₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hkill0, hkill1,
      mul_zero, sub_zero]
    have hL1 : (finProdFinEquiv.symm idxL).1 = 0 := Subsingleton.elim _ _
    fin_cases i
    · have hA : finProdFinEquiv.symm (0 : Fin (1 * 2)) = (0, 0) := by decide
      have hidx : ((0 : Fin 2).succ.succ : Fin 4) = (2 : Fin (2 * 2)) := rfl
      change S ((0 : Fin 2).succ.succ) idxB (finProdFinEquiv (1, (finProdFinEquiv.symm idxL).2)) =
        leftSlice (matMulTensor F 1 2 n) (0 : Fin (1 * 2)) idxB idxL
      rw [hidx]
      simp only [S, leftSlice, matMulTensor, hsym2, hA, hL1, Equiv.symm_apply_apply, true_and]
    · have hA : finProdFinEquiv.symm (1 : Fin (1 * 2)) = (0, 1) := by decide
      have hidx : ((1 : Fin 2).succ.succ : Fin 4) = (3 : Fin (2 * 2)) := rfl
      change S ((1 : Fin 2).succ.succ) idxB (finProdFinEquiv (1, (finProdFinEquiv.symm idxL).2)) =
        leftSlice (matMulTensor F 1 2 n) (1 : Fin (1 * 2)) idxB idxL
      rw [hidx]
      simp only [S, leftSlice, matMulTensor, hsym3, hA, hL1, Equiv.symm_apply_apply, true_and]
  rw [hEqMat] at hproj
  have hge : 2 * n ≤ r - 1 - 1 := by
    have hlb := matMulTensor_trivial_lower_bounds (F := F) (m := 1) (k := 2) (n := n)
      (le_refl 1) (by omega) hn
    have hle : bilinearRank (matMulTensor F 1 2 n) ≤ r - 1 - 1 :=
      (bilinearRank_le_iff _).mpr hproj
    omega
  omega

end PNP.HK71BilinearTensorRankCore
