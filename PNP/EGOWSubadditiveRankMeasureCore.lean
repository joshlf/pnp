/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialDerivMatrixRankBounds
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic

/-!
# EGOW Subadditive Matrix-Rank Measures and Multilinear Rank Ceilings

This module develops the foundational linear-algebraic machinery for Efremenko, Garg, Oliveira,
and Wigderson (*ITCS 2018*, `doi:10.4230/LIPIcs.ITCS.2018.1`), *Barriers for Rank Methods in
Arithmetic Complexity*:

1. **Subadditive and Linear Matrix-Rank Measures (`Section 1`):**
   - Defines general subadditive complexity measures `SubadditiveMeasure F V` (`val 0 = 0`,
     subadditivity, scalar monotonicity) and linear matrix-rank measures
     `LinearRankMeasure F V I J` (`μ(v) = (M.mat v).rank` for a linear map
     `M.mat : V →ₗ[F] Matrix I J F`).
   - Proves the generic subadditivity lower-bound template (`subadditive_lb_mul`,
     `subadditive_lb_div`), scalar invariance (`smul_eq` for nonzero scalars), dimension upper
     bounds (`rank_le_min_card`), field-extension rank invariance (`rank_map_fieldHom`), and
     concrete instances for evaluation matrices and `partMatrix`.
2. **Tensor Spaces, Rank-1 Tensors, and Invertible Rank Minors (`Section 2`):**
   - Defines `TensorSpace F d n` (`(Fin d → Fin n) → F`), rank-1 tensors `rankOneTensor`, and
     standard basis tensors `basisTensor`, proving finite generation by rank-1 tensors and
     polynomial vanishing (`mvPoly_eq_zero_of_eval_zero_grid`).
   - Proves `exists_invertible_submatrix_of_rank_eq`: every matrix of rank `k` over a field `F`
     has a `k × k` invertible submatrix `A.submatrix r c`.
3. **Schur Block Reduction (`Section 3`):**
   - Constructs explicit constant Schur-elimination matrices `schurLeft`, `schurScale`, and
     `schurRight` reducing a rank-`k` matrix `A₀` to `[[1_k, 0], [0, 0]]` while preserving matrix
     rank.
4. **EGOW `d`-Linear Schur-Complement Rank-Ceiling Theorem (`Section 4`):**
   - Proves the core multilinear rank ceiling (`egow_multilinear_rank_ceiling` and
     `egow_tensor_rank_ceiling`): for any `d`-multilinear map into `Matrix I J F` whose rank on
     all `d`-tuples is at most `r`, under `Infinite F` or `r + 2 ≤ Fintype.card F` (and
     unconditionally over any field `F` via `AlgebraicClosure F` symbolic rank), every element
     in the span of `m^d` basis products has rank at most
     `2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), C(d, s) * m ^ s)`.
   - Specializes to EGOW's `subspace_rank_drop` lemma (`d = 1`) and `TensorSpace F d n`
     (`egow_tensor_rank_ceiling`, `egow_3tensor_rank_ceiling`).
-/

namespace PNP.EGOWSubadditiveRankMeasureCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Subadditive and Linear Matrix-Rank Measures -/

/-- Universe-polymorphic matrix rank subadditivity over any field `F`. -/
theorem rank_add_le_univ {I J F : Type*} [Fintype J] [Field F] (A B : Matrix I J F) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hsub : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  exact (Submodule.finrank_mono hsub).trans (by omega)

/-- Universe-polymorphic matrix rank scalar monotonicity over any field `F`. -/
theorem rank_smul_le_univ {I J F : Type*} [Fintype J] [Field F] (c : F) (A : Matrix I J F) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp [Matrix.rank_zero]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Universe-polymorphic minor vanishing for matrices of rank strictly less than `Fintype.card α`. -/
theorem submatrix_det_eq_zero_of_rank_lt {I J α F : Type*} [Fintype J] [Fintype α] [DecidableEq α]
    [Field F] {M : Matrix I J F} (hrank : M.rank < Fintype.card α)
    (rowMap : α → I) (colMap : α → J) :
    (M.submatrix rowMap colMap).det = 0 := by
  classical
  by_contra hnz
  have hfull := Matrix.rank_of_det_ne_zero hnz
  have hle : (M.submatrix rowMap colMap).rank ≤ M.rank := Matrix.rank_submatrix_le M rowMap colMap
  omega

/-- A subadditive, scalar-monotone complexity measure on an `F`-module `V`, modeling the abstract
axioms satisfied by every matrix-rank lower-bound method. -/
structure SubadditiveMeasure (F V : Type*) [Semiring F] [AddCommMonoid V] [Module F V] where
  -- Complexity value assigned to each element of `V`.
  val : V → Nat
  -- Normalization: the zero element has measure `0`.
  zero_eq : val 0 = 0
  -- Subadditivity: `val (x + y) ≤ val x + val y`.
  add_le : ∀ x y : V, val (x + y) ≤ val x + val y
  -- Scalar monotonicity: `val (c • x) ≤ val x`.
  smul_le : ∀ (c : F) (x : V), val (c • x) ≤ val x

namespace SubadditiveMeasure

/-- Finite-sum subadditivity for a `SubadditiveMeasure`. -/
theorem finset_sum_le {F V ι : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (μ : SubadditiveMeasure F V) (s : Finset ι) (f : ι → V) :
    μ.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, μ.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ.zero_eq]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (μ.add_le _ _).trans (Nat.add_le_add_left ih _)

/-- List-sum subadditivity for a `SubadditiveMeasure`. -/
theorem list_sum_le {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (μ : SubadditiveMeasure F V) (xs : List V) :
    μ.val xs.sum ≤ (xs.map μ.val).sum := by
  induction xs with
  | nil => simp [μ.zero_eq]
  | cons x xs ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (μ.add_le x xs.sum).trans (Nat.add_le_add_left ih _)

/-- **Generic Subadditivity Lower-Bound Template (Multiplicative Form):**
if `f` is a linear combination of `r` terms drawn from `S` and `μ.val g ≤ B` for all `g ∈ S`,
then `μ.val f ≤ r * B`. -/
theorem subadditive_lb_mul {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (μ : SubadditiveMeasure F V) (S : Set V) (B : Nat) (hB : ∀ g ∈ S, μ.val g ≤ B)
    (terms : List (F × V)) (hmem : ∀ p ∈ terms, p.2 ∈ S)
    {f : V} (hf : f = (terms.map fun p => p.1 • p.2).sum) :
    μ.val f ≤ terms.length * B := by
  rw [hf]
  refine (μ.list_sum_le _).trans ?_
  clear hf f
  induction terms with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : μ.val (p.1 • p.2) ≤ B :=
        (μ.smul_le p.1 p.2).trans (hB p.2 (hmem p (by simp)))
      have h2 := ih fun q hq => hmem q (by simp [hq])
      rw [List.map_map] at h2 ⊢
      calc μ.val (p.1 • p.2) + (ps.map (μ.val ∘ fun q => q.1 • q.2)).sum
          ≤ B + ps.length * B := Nat.add_le_add h1 h2
        _ = (ps.length + 1) * B := by ring

/-- **Generic Subadditivity Lower-Bound Template (Division Form):**
whenever `B > 0`, any `S`-decomposition of `f` uses at least `μ.val f / B` (and `(μ.val f + B - 1) / B`)
elements from `S`. -/
theorem subadditive_lb_div {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (μ : SubadditiveMeasure F V) (S : Set V) (B : Nat) (hBpos : 0 < B)
    (hB : ∀ g ∈ S, μ.val g ≤ B) (terms : List (F × V)) (hmem : ∀ p ∈ terms, p.2 ∈ S)
    {f : V} (hf : f = (terms.map fun p => p.1 • p.2).sum) :
    μ.val f / B ≤ terms.length ∧ (μ.val f + B - 1) / B ≤ terms.length := by
  have hmul := μ.subadditive_lb_mul S B hB terms hmem hf
  refine ⟨Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hmul), ?_⟩
  have hlt : μ.val f + B - 1 < B * (terms.length + 1) := by
    calc μ.val f + B - 1 ≤ terms.length * B + (B - 1) := by omega
      _ < terms.length * B + B := by omega
      _ = B * (terms.length + 1) := by ring
  have hdiv_lt : (μ.val f + B - 1) / B < terms.length + 1 := by
    rw [Nat.div_lt_iff_lt_mul hBpos]
    simpa [Nat.mul_comm] using hlt
  omega

end SubadditiveMeasure

/-- A **Linear Matrix-Rank Measure** `μ(v) := (M.mat v).rank` induced by an `F`-linear map
`mat : V →ₗ[F] Matrix I J F` over a field `F`. This unifies partial-derivative spaces,
shifted partial derivatives, partition matrices, tensor flattenings, and evaluation matrices. -/
structure LinearRankMeasure (F V I J : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] where
  -- Linear map sending objects in `V` to `I × J` matrices over `F`.
  mat : V →ₗ[F] Matrix I J F

namespace LinearRankMeasure

/-- Matrix-rank value `rank(M.mat v)` of a `LinearRankMeasure`. -/
noncomputable def rank {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (M : LinearRankMeasure F V I J) (v : V) : Nat :=
  (M.mat v).rank

/-- `M.rank 0 = 0`. -/
@[simp] theorem rank_zero {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (M : LinearRankMeasure F V I J) :
    M.rank 0 = 0 := by
  simp [rank, Matrix.rank_zero]

/-- Subadditivity of `M.rank`: `M.rank (x + y) ≤ M.rank x + M.rank y`. -/
theorem rank_add_le {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (M : LinearRankMeasure F V I J) (x y : V) :
    M.rank (x + y) ≤ M.rank x + M.rank y := by
  unfold rank
  rw [map_add]
  exact rank_add_le_univ _ _

/-- Scalar monotonicity of `M.rank`: `M.rank (c • x) ≤ M.rank x`. -/
theorem rank_smul_le {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (M : LinearRankMeasure F V I J) (c : F) (x : V) :
    M.rank (c • x) ≤ M.rank x := by
  unfold rank
  rw [map_smul]
  exact rank_smul_le_univ c _

/-- Nonzero scalar invariance: `c ≠ 0 → M.rank (c • x) = M.rank x`. -/
theorem rank_smul_eq {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (M : LinearRankMeasure F V I J) {c : F} (hc : c ≠ 0) (x : V) :
    M.rank (c • x) = M.rank x := by
  unfold rank
  rw [map_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)

/-- Dimension upper bound: `M.rank v ≤ min (Fintype.card I) (Fintype.card J)`. -/
theorem rank_le_min_card {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (M : LinearRankMeasure F V I J) (v : V) :
    M.rank v ≤ min (Fintype.card I) (Fintype.card J) := by
  unfold rank
  exact le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)

/-- Every `LinearRankMeasure` induces a `SubadditiveMeasure`. -/
noncomputable def toSubadditiveMeasure {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (M : LinearRankMeasure F V I J) : SubadditiveMeasure F V where
  val := M.rank
  zero_eq := M.rank_zero
  add_le := M.rank_add_le
  smul_le := M.rank_smul_le

/-- Concrete `LinearRankMeasure` realization of `partMatrix Y Z` from
`PNP.PartialDerivMatrixRankBounds`. -/
noncomputable def ofPartMatrix {n : Nat} (F : Type) [Field F] (Y Z : Finset (Fin n)) :
    LinearRankMeasure F (MvPolynomial (Fin n) F) ↥(Y.powerset) ↥(Z.powerset) where
  mat :=
    { toFun := partMatrix Y Z
      map_add' := fun P Q => by rw [partMatrix_add]
      map_smul' := fun c P => by rw [partMatrix_smul]; rfl }

/-- Concrete `LinearRankMeasure` for pointwise evaluation of `I`-indexed families on `J`-indexed
evaluation points via linear functionals `evalEntry i j : V →ₗ[F] F`. -/
def ofPointwiseEval {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (evalEntry : I → J → V →ₗ[F] F) :
    LinearRankMeasure F V I J where
  mat :=
    { toFun := fun v => Matrix.of fun i j => evalEntry i j v
      map_add' := fun x y => by ext i j; simp
      map_smul' := fun c x => by ext i j; simp }

/-- Symbolic evaluation rank bound: for any evaluation linear measure, the rank is bounded by
`min |I| |J|`. -/
theorem ofPointwiseEval_rank_le_finrank {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [Fintype J] (evalEntry : I → J → V →ₗ[F] F) (v : V) :
    (ofPointwiseEval evalEntry).rank v ≤ min (Fintype.card I) (Fintype.card J) :=
  (ofPointwiseEval evalEntry).rank_le_min_card v

end LinearRankMeasure

/-! ## Section 2: Tensor Spaces, Invertible Minors, and Polynomial Vanishing -/

/-- Space of `d`-tensors of side length `n` over `F`, modeled as functions `(Fin d → Fin n) → F`. -/
abbrev TensorSpace (F : Type*) (d n : Nat) : Type _ :=
  (Fin d → Fin n) → F

/-- Rank-1 `d`-tensor `v 0 ⊗ v 1 ⊗ ... ⊗ v (d - 1)` formed from `d` vectors `v m : Fin n → F`. -/
def rankOneTensor {F : Type*} [CommSemiring F] {d n : Nat}
    (v : Fin d → (Fin n → F)) : TensorSpace F d n :=
  fun idx => ∏ m : Fin d, v m (idx m)

/-- Standard basis `d`-tensor `e_{idx}` supported at a single multi-index `idx : Fin d → Fin n`. -/
def basisTensor {F : Type*} [Zero F] [One F] {d n : Nat}
    (idx : Fin d → Fin n) : TensorSpace F d n :=
  fun j => if j = idx then 1 else 0

/-- Standard-basis vector `e_a : Fin n → F` with `1` at `a` and `0` elsewhere. -/
def basisVec {F : Type*} [Zero F] [One F] {n : Nat} (a : Fin n) : Fin n → F :=
  fun i => if i = a then 1 else 0

/-- `basisTensor idx` is a rank-1 tensor built from `basisVec (idx m)`. -/
theorem basisTensor_eq_rankOneTensor {F : Type*} [CommSemiring F] [DecidableEq F] {d n : Nat}
    (idx : Fin d → Fin n) :
    basisTensor (F := F) idx = rankOneTensor (fun m => basisVec (idx m)) := by
  classical
  funext j
  simp only [basisTensor, rankOneTensor, basisVec]
  by_cases hj : j = idx
  · subst hj; simp
  · have hne : ∃ m : Fin d, j m ≠ idx m := by
      by_contra hall
      push Not at hall
      exact hj (funext hall)
    obtain ⟨m₀, hm₀⟩ := hne
    simp only [hj, ↓reduceIte]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])

/-- Every `T : TensorSpace F d n` is a finite linear combination of `basisTensor idx`. -/
theorem eq_sum_basisTensor {F : Type*} [CommSemiring F] {d n : Nat} (T : TensorSpace F d n) :
    T = ∑ idx : (Fin d → Fin n), T idx • basisTensor (F := F) idx := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [basisTensor]
  · intro idx _ hne
    simp [basisTensor, hne.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Tensor rank upper bound predicate: `HasTensorRankAtMost T r` holds when `T` is a sum of at
most `r` rank-1 `d`-tensors. -/
def HasTensorRankAtMost {F : Type*} [CommSemiring F] {d n : Nat}
    (T : TensorSpace F d n) (r : Nat) : Prop :=
  ∃ vs : Fin r → Fin d → (Fin n → F), T = ∑ t : Fin r, rankOneTensor (vs t)

/-- `rankOneTensor` as a `MultilinearMap` on `Fin d → (Fin n → F)`. -/
def rankOneMultilinear {F : Type*} [CommSemiring F] (d n : Nat) :
    MultilinearMap F (fun _ : Fin d => (Fin n → F)) (TensorSpace F d n) where
  toFun := rankOneTensor
  map_update_add' := fun v m₀ u w => by
    classical
    funext idx
    simp only [rankOneTensor, Pi.add_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have hrest : ∀ x ∈ (Finset.univ : Finset (Fin d)).erase m₀,
        Function.update v m₀ (u + w) x (idx x) = Function.update v m₀ u x (idx x) ∧
        Function.update v m₀ (u + w) x (idx x) = Function.update v m₀ w x (idx x) := by
      intro x hx
      have hne : x ≠ m₀ := (Finset.mem_erase.mp hx).1
      simp [Function.update_of_ne hne]
    have h1 : ∏ x ∈ Finset.univ.erase m₀, Function.update v m₀ (u + w) x (idx x) =
        ∏ x ∈ Finset.univ.erase m₀, Function.update v m₀ u x (idx x) :=
      Finset.prod_congr rfl fun x hx => (hrest x hx).1
    have h2 : ∏ x ∈ Finset.univ.erase m₀, Function.update v m₀ (u + w) x (idx x) =
        ∏ x ∈ Finset.univ.erase m₀, Function.update v m₀ w x (idx x) :=
      Finset.prod_congr rfl fun x hx => (hrest x hx).2
    simp only [Function.update_self, Pi.add_apply]
    rw [← h1, ← h2]
    ring
  map_update_smul' := fun v m₀ c u => by
    classical
    funext idx
    simp only [rankOneTensor, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have hrest : ∏ x ∈ Finset.univ.erase m₀, Function.update v m₀ (c • u) x (idx x) =
        ∏ x ∈ Finset.univ.erase m₀, Function.update v m₀ u x (idx x) :=
      Finset.prod_congr rfl fun x hx => by
        simp [Function.update_of_ne (Finset.mem_erase.mp hx).1]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
    rw [hrest]
    ring

/-- Multilinear expansion of `ψ (fun m => v0 m + t m • v m)` over subsets `U : Finset (Fin d)`. -/
theorem multilinear_add_smul_expand {F W V : Type*} [CommSemiring F] [AddCommMonoid W]
    [Module F W] [AddCommMonoid V] [Module F V] {d : Nat}
    (ψ : MultilinearMap F (fun _ : Fin d => W) V) (v0 v : Fin d → W) (t : Fin d → F) :
    ψ (fun m => v0 m + t m • v m) =
      ∑ U : Finset (Fin d), (∏ m ∈ U, t m) • ψ (fun m => if m ∈ U then v m else v0 m) := by
  classical
  have haux : ∀ (s : Finset (Fin d)) (u : Fin d → W),
      ψ (fun m => if m ∈ s then v0 m + t m • v m else u m) =
        ∑ U ∈ s.powerset, (∏ m ∈ U, t m) •
          ψ (fun m => if m ∈ U then v m else if m ∈ s then v0 m else u m) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro u
        simp
    | insert a s ha ih =>
        intro u
        have hupd : (fun m => if m ∈ insert a s then v0 m + t m • v m else u m) =
            Function.update (fun m => if m ∈ s then v0 m + t m • v m else u m) a
              (v0 a + t a • v a) := by
          ext m
          by_cases hm : m = a
          · subst hm; simp
          · simp [hm]
        rw [hupd, ψ.map_update_add, ψ.map_update_smul]
        have hbase0 : Function.update (fun m => if m ∈ s then v0 m + t m • v m else u m) a (v0 a) =
            (fun m => if m ∈ s then v0 m + t m • v m else (Function.update u a (v0 a)) m) := by
          ext m
          by_cases hm : m = a
          · subst hm; simp [ha]
          · simp [hm]
        have hbase1 : Function.update (fun m => if m ∈ s then v0 m + t m • v m else u m) a (v a) =
            (fun m => if m ∈ s then v0 m + t m • v m else (Function.update u a (v a)) m) := by
          ext m
          by_cases hm : m = a
          · subst hm; simp [ha]
          · simp [hm]
        rw [hbase0, hbase1, ih (Function.update u a (v0 a)), ih (Function.update u a (v a))]
        rw [Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.smul_sum, Finset.sum_image]
          · congr 1
            · refine Finset.sum_congr rfl fun U hU => ?_
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              congr 1
              refine congrArg ψ (funext fun m => ?_)
              by_cases hm : m = a
              · subst hm; simp [haU, ha]
              · simp [hm]
            · refine Finset.sum_congr rfl fun U hU => ?_
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              rw [Finset.prod_insert haU, mul_smul]
              congr 1
              refine congrArg (fun f_w => (∏ j ∈ U, t j) • ψ f_w) (funext fun m => ?_)
              by_cases hm : m = a
              · subst hm; simp [haU, ha]
              · simp [hm]
          · intro U₁ hU₁ U₂ hU₂ heq
            have ha₁ : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
            have ha₂ : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
            ext m
            by_cases hm : m = a
            · subst hm; simp [ha₁, ha₂]
            · have := congrArg (fun T : Finset (Fin d) => m ∈ T) heq
              simpa [hm] using this
        · rw [Finset.disjoint_left]
          intro U hU himg
          rw [Finset.mem_image] at himg
          obtain ⟨V, _, rfl⟩ := himg
          exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))
  simpa [Finset.powerset_univ] using haux Finset.univ v0

/-- Helper: any finite-indexed family of vectors in a vector space over `F` extracts an injective
sub-family of size `finrank(span)` that is `F`-linearly independent with identical span. -/
private theorem exists_linearIndependent_sub_range {F M ι : Type*} [Field F] [AddCommGroup M]
    [Module F M] [Finite ι] (f : ι → M) :
    ∃ (k : Nat) (g : Fin k → ι),
      k = Module.finrank F (Submodule.span F (Set.range f)) ∧
      Function.Injective g ∧
      LinearIndependent F (fun a => f (g a)) ∧
      Submodule.span F (Set.range (fun a => f (g a))) = Submodule.span F (Set.range f) := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' F f
  have hfin : Finite κ := Finite.of_injective a ha_inj
  let hft : Fintype κ := Fintype.ofFinite κ
  let k := @Fintype.card κ hft
  let e : Fin k ≃ κ := (@Fintype.equivFin κ hft).symm
  let g : Fin k → ι := a ∘ e
  have hg_inj : Function.Injective g := ha_inj.comp e.injective
  have hli_g : LinearIndependent F (fun i => f (g i)) := by
    change LinearIndependent F ((f ∘ a) ∘ e)
    exact hli.comp e e.injective
  have hspan_g : Submodule.span F (Set.range (fun i => f (g i))) = Submodule.span F (Set.range f) := by
    have hr : Set.range (fun i => f (g i)) = Set.range (f ∘ a) := by
      ext x
      simp only [Set.mem_range, Function.comp_apply, g]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨e i, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨e.symm y, by simp⟩
    rw [hr, hspan]
  have hfin_eq : k = Module.finrank F (Submodule.span F (Set.range f)) := by
    have hcard : @Fintype.card κ hft = Module.finrank F (Submodule.span F (Set.range (f ∘ a))) := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank]
    rw [hspan] at hcard
    exact hcard
  exact ⟨k, g, hfin_eq, hg_inj, hli_g, hspan_g⟩

/-- **Invertible `k × k` Minor Extraction:** every matrix `A : Matrix I J F` over a field `F`
with `A.rank = k` has injective row and column maps `r : Fin k → I` and `c : Fin k → J` such that
the rows `A.row ∘ r` span `A.row` and `A.submatrix r c` has nonzero determinant (is invertible). -/
theorem exists_invertible_submatrix_of_rank_eq {I J F : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    (A : Matrix I J F) :
    ∃ (r : Fin A.rank → I) (c : Fin A.rank → J),
      Function.Injective r ∧
      Function.Injective c ∧
      Submodule.span F (Set.range (fun a => A.row (r a))) = Submodule.span F (Set.range A.row) ∧
      IsUnit (A.submatrix r c).det := by
  classical
  obtain ⟨k₁, r, hk₁, hr_inj, hr_li, hr_span⟩ :=
    exists_linearIndependent_sub_range (F := F) (M := J → F) A.row
  have hk₁_eq : k₁ = A.rank := by
    rw [hk₁, ← Matrix.rank_eq_finrank_span_row]
  subst hk₁_eq
  let Ar : Matrix (Fin A.rank) J F := A.submatrix r id
  have hAr_row_li : LinearIndependent F Ar.row := hr_li
  have hAr_rank : Ar.rank = A.rank := by
    simpa [Fintype.card_fin] using hAr_row_li.rank_matrix
  obtain ⟨k₂, c, hk₂, hc_inj, hc_li, _⟩ :=
    exists_linearIndependent_sub_range (F := F) (M := Fin A.rank → F) Ar.col
  have hk₂_eq : k₂ = A.rank := by
    rw [hk₂, ← Matrix.rank_eq_finrank_span_cols, hAr_rank]
  subst hk₂_eq
  let B : Matrix (Fin A.rank) (Fin A.rank) F := A.submatrix r c
  have hB_col_li : LinearIndependent F B.col := hc_li
  have hB_det : B.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum : (∑ j : Fin A.rank, v j • B.col j) = 0 := by
      ext i
      have hi := congrFun hv_zero i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, mul_comm] using hi
    exact hv_ne (funext ((Fintype.linearIndependent_iff.mp hB_col_li) v hsum))
  exact ⟨r, c, hr_inj, hc_inj, hr_span, isUnit_iff_ne_zero.mpr hB_det⟩

/-- Rank invariance under field homomorphisms `φ : F →+* K`: `(A.map φ).rank = A.rank`. -/
theorem rank_map_fieldHom {I J F K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F] [Field K]
    (φ : F →+* K) (A : Matrix I J F) :
    (A.map φ).rank = A.rank := by
  classical
  apply le_antisymm
  · obtain ⟨r, c, _, _, _, hunit⟩ := exists_invertible_submatrix_of_rank_eq (A.map φ)
    have hdet_phi : φ (A.submatrix r c).det ≠ 0 := by
      have h1 : (A.map φ).submatrix r c = φ.mapMatrix (A.submatrix r c) := rfl
      rw [h1, ← RingHom.map_det] at hunit
      exact hunit.ne_zero
    have hdet : (A.submatrix r c).det ≠ 0 := fun hz => hdet_phi (by rw [hz, map_zero])
    have hfull := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_fin] at hfull
    calc (A.map φ).rank = (A.submatrix r c).rank := hfull.symm
      _ ≤ A.rank := Matrix.rank_submatrix_le _ r c
  · obtain ⟨r, c, _, _, _, hunit⟩ := exists_invertible_submatrix_of_rank_eq A
    have hdet : ((A.map φ).submatrix r c).det ≠ 0 := by
      have h1 : (A.map φ).submatrix r c = φ.mapMatrix (A.submatrix r c) := rfl
      rw [h1, ← RingHom.map_det]
      exact (map_ne_zero φ).mpr hunit.ne_zero
    have hfull := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_fin] at hfull
    calc A.rank = ((A.map φ).submatrix r c).rank := hfull.symm
      _ ≤ (A.map φ).rank := Matrix.rank_submatrix_le _ r c

/-- **Combinatorial Nullstellensatz / Grid Vanishing:** if `p : MvPolynomial (Fin d) F` has
individual degree `p.degreeOf m < S.card` for every variable `m : Fin d` (`S.Nonempty`) and
evaluates to `0` on every grid point `t : Fin d → F` with `∀ m, t m ∈ S`, then `p = 0`. -/
theorem mvPoly_eq_zero_of_eval_zero_grid {F : Type*} [Field F] :
    ∀ {d : Nat} (p : MvPolynomial (Fin d) F) (S : Finset F),
      S.Nonempty →
      (∀ m : Fin d, p.degreeOf m < S.card) →
      (∀ t : Fin d → F, (∀ m, t m ∈ S) → MvPolynomial.eval t p = 0) →
      p = 0
  | 0, p, S, _, _, heval => by
      rw [MvPolynomial.eq_C_of_isEmpty p]
      have h0 := heval (fun m => Fin.elim0 m) (fun m => Fin.elim0 m)
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eval_C] at h0
      rw [h0, map_zero]
  | d + 1, p, S, hSne, hdeg, heval => by
      classical
      by_contra hp0
      set p' : Polynomial (MvPolynomial (Fin d) F) := MvPolynomial.finSuccEquiv F d p
      have hp'0 : p' ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp0
      have hlead0 : p'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'0
      have hdeg_lead : ∀ m : Fin d, p'.leadingCoeff.degreeOf m < S.card := by
        intro m
        exact lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv p m p'.natDegree)
          (hdeg m.succ)
      have hex : ∃ xt : Fin d → F, (∀ m, xt m ∈ S) ∧
          MvPolynomial.eval xt p'.leadingCoeff ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hlead0 (mvPoly_eq_zero_of_eval_zero_grid p'.leadingCoeff S hSne hdeg_lead hno)
      obtain ⟨xt, hxtS, hxt_ne⟩ := hex
      let q : Polynomial F := p'.map (MvPolynomial.eval xt)
      have hq_deg : q.natDegree = p'.natDegree :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hxt_ne
      have hq_ne : q ≠ 0 := by
        intro hqz
        apply hxt_ne
        have h1 : q.coeff p'.natDegree = MvPolynomial.eval xt (p'.coeff p'.natDegree) :=
          Polynomial.coeff_map _ _
        rw [hqz, Polynomial.coeff_zero] at h1
        exact h1.symm
      have hdeg0 : q.natDegree ≤ p.degreeOf 0 := by
        rw [hq_deg, MvPolynomial.natDegree_finSuccEquiv]
      have hroots_sub : S ⊆ q.roots.toFinset := by
        intro x₀ hx₀
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
        change Polynomial.eval x₀ (p'.map (MvPolynomial.eval xt)) = 0
        rw [← MvPolynomial.eval_eq_eval_mv_eval']
        refine heval (Fin.cons x₀ xt) ?_
        intro m
        cases m using Fin.cases with
        | zero => exact hx₀
        | succ j => exact hxtS j
      have hcard_le : S.card ≤ q.natDegree :=
        (Finset.card_le_card hroots_sub).trans
          ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q))
      have hlt0 := hdeg 0
      omega

/-- Helper: extract a subset `S : Finset F` of cardinality `k` whenever `Infinite F` or
`k ≤ Fintype.card F`. -/
theorem exists_finset_card_of_infinite_or_le {F : Type*} (k : Nat)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), k ≤ @Fintype.card F hFin) :
    ∃ S : Finset F, S.card = k := by
  rcases hF with hInf | ⟨hFin, hle⟩
  · exact @Infinite.exists_subset_card_eq F hInf k
  · obtain ⟨S, hS⟩ := @Finset.exists_subset_card_eq F (@Finset.univ F hFin) k (by simpa using hle)
    exact ⟨S, hS.2⟩

/-! ## Section 3: Schur Block Reduction -/

/-- Partial inverse of an injective indexing map `f : Fin k → α`, returning `some x` iff `f x = a`. -/
def findIdx {α : Type*} [DecidableEq α] {k : Nat} (f : Fin k → α) (a : α) : Option (Fin k) :=
  (List.finRange k).find? (fun x => decide (f x = a))

/-- `findIdx f a = some x` implies `f x = a`. -/
theorem eq_of_findIdx_eq_some {α : Type*} [DecidableEq α] {k : Nat} {f : Fin k → α}
    {a : α} {x : Fin k} (h : findIdx f a = some x) : f x = a := by
  have hp := List.find?_some h
  simpa using hp

/-- `findIdx f (f x) = some x` whenever `f` is injective. -/
theorem findIdx_self_eq_some {α : Type*} [DecidableEq α] {k : Nat} {f : Fin k → α}
    (hf : Function.Injective f) (x : Fin k) : findIdx f (f x) = some x := by
  unfold findIdx
  cases h : (List.finRange k).find? (fun y => decide (f y = f x)) with
  | none =>
      have hno := List.find?_eq_none.mp h x (List.mem_finRange x)
      simp at hno
  | some y =>
      have hp : f y = f x := by simpa using List.find?_some h
      exact congrArg some (hf hp)

/-- `findIdx f a = none` implies `a` is outside the range of `f`. -/
theorem forall_ne_of_findIdx_eq_none {α : Type*} [DecidableEq α] {k : Nat} {f : Fin k → α}
    {a : α} (h : findIdx f a = none) (x : Fin k) : f x ≠ a := by
  have hno := List.find?_eq_none.mp h x (List.mem_finRange x)
  simpa using hno

/-- Explicit constant row-elimination matrix `E_L` clearing rows outside `range r` of `A₀`. -/
noncomputable def schurLeft {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) : Matrix I I F :=
  let B₀inv := (A₀.submatrix r c)⁻¹
  Matrix.of fun i i' =>
    (if i = i' then (1 : F) else 0) -
      match findIdx r i, findIdx r i' with
      | none, some b => (A₀.submatrix id c * B₀inv) i b
      | _, _ => 0

/-- Explicit inverse of `schurLeft`. -/
noncomputable def schurLeftInv {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) : Matrix I I F :=
  let B₀inv := (A₀.submatrix r c)⁻¹
  Matrix.of fun i i' =>
    (if i = i' then (1 : F) else 0) +
      match findIdx r i, findIdx r i' with
      | none, some b => (A₀.submatrix id c * B₀inv) i b
      | _, _ => 0

/-- Explicit constant column-elimination matrix `E_R` clearing columns outside `range c` of `A₀`. -/
noncomputable def schurRight {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) : Matrix J J F :=
  let B₀inv := (A₀.submatrix r c)⁻¹
  Matrix.of fun j' j =>
    (if j' = j then (1 : F) else 0) -
      match findIdx c j', findIdx c j with
      | some a, none => (B₀inv * A₀.submatrix r id) a j
      | _, _ => 0

/-- Explicit inverse of `schurRight`. -/
noncomputable def schurRightInv {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) : Matrix J J F :=
  let B₀inv := (A₀.submatrix r c)⁻¹
  Matrix.of fun j' j =>
    (if j' = j then (1 : F) else 0) +
      match findIdx c j', findIdx c j with
      | some a, none => (B₀inv * A₀.submatrix r id) a j
      | _, _ => 0

/-- Explicit constant block scaling matrix `E_B` applying `B₀⁻¹` to the `r`-indexed rows. -/
noncomputable def schurScale {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) : Matrix I I F :=
  let B₀inv := (A₀.submatrix r c)⁻¹
  Matrix.of fun i i' =>
    match findIdx r i, findIdx r i' with
    | some a, some b => B₀inv a b
    | none, none => if i = i' then (1 : F) else 0
    | _, _ => 0

/-- Explicit inverse of `schurScale`. -/
noncomputable def schurScaleInv {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) : Matrix I I F :=
  let B₀ := A₀.submatrix r c
  Matrix.of fun i i' =>
    match findIdx r i, findIdx r i' with
    | some a, some b => B₀ a b
    | none, none => if i = i' then (1 : F) else 0
    | _, _ => 0

/-- `schurLeftInv * schurLeft = 1`. -/
theorem schurLeftInv_mul_schurLeft {I J F : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) :
    schurLeftInv A₀ r c * schurLeft A₀ r c = 1 := by
  classical
  let E : Matrix I I F := Matrix.of fun i j =>
    match findIdx r i, findIdx r j with
    | none, some b => (A₀.submatrix id c * (A₀.submatrix r c)⁻¹) i b
    | _, _ => 0
  have hEE : E * E = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    cases hrx : findIdx r x with
    | none =>
        have hi0 : E i x = 0 := by
          cases hri : findIdx r i <;> simp [E, hri, hrx]
        rw [hi0, zero_mul]
    | some _ =>
        have hx0 : E x j = 0 := by
          cases hrj : findIdx r j <;> simp [E, hrx, hrj]
        rw [hx0, mul_zero]
  have hLI : schurLeftInv A₀ r c = 1 + E := by
    ext i j
    simp [schurLeftInv, E, Matrix.one_apply]
  have hL : schurLeft A₀ r c = 1 - E := by
    ext i j
    simp [schurLeft, E, Matrix.one_apply]
  rw [hLI, hL, mul_sub, Matrix.mul_one, add_mul, Matrix.one_mul, hEE, add_zero]
  exact add_sub_cancel_right 1 E

/-- `schurRight * schurRightInv = 1`. -/
theorem schurRight_mul_schurRightInv {I J F : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J) :
    schurRight A₀ r c * schurRightInv A₀ r c = 1 := by
  classical
  let R : Matrix J J F := Matrix.of fun i j =>
    match findIdx c i, findIdx c j with
    | some a, none => ((A₀.submatrix r c)⁻¹ * A₀.submatrix r id) a j
    | _, _ => 0
  have hRR : R * R = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    cases hcx : findIdx c x with
    | none =>
        have hx0 : R x j = 0 := by
          cases hcj : findIdx c j <;> simp [R, hcx, hcj]
        rw [hx0, mul_zero]
    | some _ =>
        have hi0 : R i x = 0 := by
          cases hci : findIdx c i <;> simp [R, hci, hcx]
        rw [hi0, zero_mul]
  have hR : schurRight A₀ r c = 1 - R := by
    ext i j
    simp [schurRight, R, Matrix.one_apply]
  have hRI : schurRightInv A₀ r c = 1 + R := by
    ext i j
    simp [schurRightInv, R, Matrix.one_apply]
  rw [hR, hRI, mul_add, Matrix.mul_one, sub_mul, Matrix.one_mul, hRR, sub_zero]
  exact sub_add_cancel 1 R

/-- `schurScaleInv * schurScale = 1` whenever `A₀.submatrix r c` is invertible. -/
theorem schurScaleInv_mul_schurScale {I J F : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J)
    (hr : Function.Injective r) (hunit : IsUnit (A₀.submatrix r c).det) :
    schurScaleInv A₀ r c * schurScale A₀ r c = 1 := by
  classical
  ext i j
  simp only [schurScaleInv, schurScale, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hmul : A₀.submatrix r c * (A₀.submatrix r c)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  cases hri : findIdx r i with
  | none =>
      cases hrj : findIdx r j with
      | none =>
          rw [Finset.sum_eq_single i]
          · simp [hri]
          · intro x _ hxi
            cases findIdx r x <;> simp [Ne.symm hxi]
          · intro hm; exact absurd (Finset.mem_univ i) hm
      | some b =>
          have hij : i ≠ j := by
            intro h; subst h; rw [hri] at hrj; cases hrj
          simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          cases findIdx r x <;> simp
  | some a =>
      cases hrj : findIdx r j with
      | none =>
          have hij : i ≠ j := by
            intro h; subst h; rw [hri] at hrj; cases hrj
          simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          cases findIdx r x <;> simp
      | some b =>
          have hia : r a = i := eq_of_findIdx_eq_some hri
          have hjb : r b = j := eq_of_findIdx_eq_some hrj
          have hsub : ∑ x : I,
              (match some a, findIdx r x with
              | some a', some b' => A₀.submatrix r c a' b'
              | none, none => if i = x then 1 else 0
              | _, _ => 0) *
              (match findIdx r x, some b with
              | some a', some b' => (A₀.submatrix r c)⁻¹ a' b'
              | none, none => if x = j then 1 else 0
              | _, _ => 0) =
              ∑ d : Fin k, A₀.submatrix r c a d * (A₀.submatrix r c)⁻¹ d b := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : I => (findIdx r x).isSome)]
            have hnone : ∑ x ∈ Finset.univ.filter (fun x : I => ¬ (findIdx r x).isSome),
                (match some a, findIdx r x with
                | some a', some b' => A₀.submatrix r c a' b'
                | none, none => if i = x then 1 else 0
                | _, _ => 0) *
                (match findIdx r x, some b with
                | some a', some b' => (A₀.submatrix r c)⁻¹ a' b'
                | none, none => if x = j then 1 else 0
                | _, _ => 0) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hfx : findIdx r x = none := by
                have := (Finset.mem_filter.mp hx).2
                cases h : findIdx r x <;> simp_all
              simp [hfx]
            rw [hnone, add_zero]
            refine Finset.sum_bij (fun x hx => Option.get (findIdx r x) (Finset.mem_filter.mp hx).2)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 : findIdx r x₁ = some (Option.get _ (Finset.mem_filter.mp hx₁).2) := by
                simp
              have h2 : findIdx r x₂ = some (Option.get _ (Finset.mem_filter.mp hx₂).2) := by
                simp
              rw [heq] at h1
              exact (eq_of_findIdx_eq_some h1).symm.trans (eq_of_findIdx_eq_some h2)
            · intro d _
              refine ⟨r d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [findIdx_self_eq_some hr d]⟩, ?_⟩
              simp [findIdx_self_eq_some hr d]
            · intro x hx
              have hfx : ∃ d, findIdx r x = some d := by
                cases h : findIdx r x with
                | none => exfalso; simp [h] at hx
                | some d => exact ⟨d, rfl⟩
              obtain ⟨d, hd⟩ := hfx
              simp [hd]
          rw [hsub]
          have hentry := congrFun (congrFun hmul a) b
          simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
          rw [hentry]
          by_cases hab : a = b
          · subst hab; rw [← hia, ← hjb]; simp
          · have hij : i ≠ j := fun h => hab (hr (hia.trans (h.trans hjb.symm)))
            simp [hij, hab]

/-- Conjugating any matrix `X` by the constant invertible Schur matrices preserves `X.rank`. -/
theorem schur_conj_rank_eq {I J F : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    {k : Nat} (A₀ : Matrix I J F) (r : Fin k → I) (c : Fin k → J)
    (hr : Function.Injective r) (hunit : IsUnit (A₀.submatrix r c).det)
    (X : Matrix I J F) :
    (schurScale A₀ r c * schurLeft A₀ r c * X * schurRight A₀ r c).rank = X.rank := by
  have h1 : ∀ Y : Matrix I J F, (schurLeft A₀ r c * Y).rank = Y.rank := fun Y => by
    apply le_antisymm (Matrix.rank_mul_le_right _ _)
    calc Y.rank = ((schurLeftInv A₀ r c * schurLeft A₀ r c) * Y).rank := by
          rw [schurLeftInv_mul_schurLeft, Matrix.one_mul]
      _ = (schurLeftInv A₀ r c * (schurLeft A₀ r c * Y)).rank := by rw [Matrix.mul_assoc]
      _ ≤ (schurLeft A₀ r c * Y).rank := Matrix.rank_mul_le_right _ _
  have h2 : ∀ Y : Matrix I J F, (schurScale A₀ r c * Y).rank = Y.rank := fun Y => by
    apply le_antisymm (Matrix.rank_mul_le_right _ _)
    calc Y.rank = ((schurScaleInv A₀ r c * schurScale A₀ r c) * Y).rank := by
          rw [schurScaleInv_mul_schurScale A₀ r c hr hunit, Matrix.one_mul]
      _ = (schurScaleInv A₀ r c * (schurScale A₀ r c * Y)).rank := by rw [Matrix.mul_assoc]
      _ ≤ (schurScale A₀ r c * Y).rank := Matrix.rank_mul_le_right _ _
  have h3 : ∀ Y : Matrix I J F, (Y * schurRight A₀ r c).rank = Y.rank := fun Y => by
    apply le_antisymm (Matrix.rank_mul_le_left _ _)
    calc Y.rank = (Y * (schurRight A₀ r c * schurRightInv A₀ r c)).rank := by
          rw [schurRight_mul_schurRightInv, Matrix.mul_one]
      _ = ((Y * schurRight A₀ r c) * schurRightInv A₀ r c).rank := by rw [Matrix.mul_assoc]
      _ ≤ (Y * schurRight A₀ r c).rank := Matrix.rank_mul_le_left _ _
  rw [h3, Matrix.mul_assoc, h2, h1]

/-- Key property of the reduced matrix `A₀' = schurScale * schurLeft * A₀ * schurRight`:
on `(r a, c b)` it equals `1` if `a = b` and `0` otherwise, and every entry with `i ∉ range r` or
`j ∉ range c` vanishes. -/
theorem schur_reduce_base {I J F : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
    (A₀ : Matrix I J F) (r : Fin A₀.rank → I) (c : Fin A₀.rank → J)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hspan : Submodule.span F (Set.range (fun a => A₀.row (r a))) = Submodule.span F (Set.range A₀.row))
    (hunit : IsUnit (A₀.submatrix r c).det) :
    let A₀' := schurScale A₀ r c * schurLeft A₀ r c * A₀ * schurRight A₀ r c
    (∀ a b : Fin A₀.rank, A₀' (r a) (c b) = if a = b then 1 else 0) ∧
    (∀ i j, findIdx r i = none → A₀' i j = 0) ∧
    (∀ i j, findIdx c j = none → A₀' i j = 0) := by
  classical
  let B₀ := A₀.submatrix r c
  let B₀inv := B₀⁻¹
  have hmulL : B₀inv * B₀ = 1 := Matrix.nonsing_inv_mul _ hunit
  have hmulR : B₀ * B₀inv = 1 := Matrix.mul_nonsing_inv _ hunit
  have hLA : ∀ i j,
      (schurLeft A₀ r c * A₀) i j =
        match findIdx r i with
        | some a => A₀ (r a) j
        | none => 0 := by
    intro i j
    rw [Matrix.mul_apply]
    cases hri : findIdx r i with
    | some a =>
        simp only [schurLeft, Matrix.of_apply, hri]
        have hia : r a = i := eq_of_findIdx_eq_some hri
        rw [Finset.sum_eq_single i]
        · simp [hia]
        · intro x _ hxi
          simp [hxi.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm
    | none =>
        have hrow_mem : A₀.row i ∈ Submodule.span F (Set.range (fun a => A₀.row (r a))) := by
          rw [hspan]
          exact Submodule.subset_span ⟨i, rfl⟩
        obtain ⟨coeffs, hcoeffs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (by
          simpa using hrow_mem)
        have hrow_eq : ∀ y : J, A₀ i y = ∑ a : Fin A₀.rank, coeffs a * A₀ (r a) y := by
          intro y
          have hy := congrFun hcoeffs y
          simpa [Finsupp.sum_fintype, smul_eq_mul] using hy.symm
        have hcoeffs_eq : ∀ b : Fin A₀.rank,
            coeffs b = (A₀.submatrix id c * B₀inv) i b := by
          intro b
          have hc_eq : (A₀.submatrix id c) i = fun d => ∑ a, coeffs a * B₀ a d := by
            ext d
            simpa [B₀, Matrix.submatrix_apply] using hrow_eq (c d)
          calc coeffs b = ∑ a : Fin A₀.rank, coeffs a * (1 : Matrix (Fin A₀.rank) (Fin A₀.rank) F) a b := by
                rw [Finset.sum_eq_single b]
                · simp
                · intro a _ hab; simp [hab]
                · intro hb; exact absurd (Finset.mem_univ b) hb
            _ = ∑ a : Fin A₀.rank, coeffs a * (B₀ * B₀inv) a b := by rw [hmulR]
            _ = ∑ d : Fin A₀.rank, (∑ a : Fin A₀.rank, coeffs a * B₀ a d) * B₀inv d b := by
                simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
            _ = (A₀.submatrix id c * B₀inv) i b := by
                simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
                exact Finset.sum_congr rfl fun d _ => by
                  have := congrFun hc_eq d
                  simp only [Matrix.submatrix_apply, id_eq] at this
                  rw [this]
        have hsum_L : ∑ x : I, schurLeft A₀ r c i x * A₀ x j =
            A₀ i j - ∑ b : Fin A₀.rank, (A₀.submatrix id c * B₀inv) i b * A₀ (r b) j := by
          simp only [schurLeft, Matrix.of_apply, hri]
          rw [Finset.sum_congr rfl (fun x _ => sub_mul _ _ _), Finset.sum_sub_distrib]
          congr 1
          · simp
          · refine Eq.symm (Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (Finset.image r Finset.univ)) ?_))
            · rw [Finset.sum_image (fun a _ b _ hab => hr hab)]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp [findIdx_self_eq_some hr b, B₀inv, B₀]
            · intro x _ hnx
              have hfx : findIdx r x = none := by
                by_contra hne
                cases h : findIdx r x with
                | none => exact hne h
                | some b => exact hnx (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, eq_of_findIdx_eq_some h⟩)
              simp [hfx]
        rw [hsum_L, hrow_eq j]
        simp_rw [hcoeffs_eq]
        exact sub_self _
  have hSLA : ∀ i j,
      (schurScale A₀ r c * (schurLeft A₀ r c * A₀)) i j =
        match findIdx r i with
        | some a => (B₀inv * A₀.submatrix r id) a j
        | none => 0 := by
    intro i j
    cases hri : findIdx r i with
    | none =>
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        cases hrx : findIdx r x with
        | none =>
            have hLx := hLA x j
            rw [hrx] at hLx
            rw [hLx, mul_zero]
        | some b =>
            simp [schurScale, hri, hrx]
    | some a =>
        rw [Matrix.mul_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : I => (findIdx r x).isSome)]
        have hnone : ∑ x ∈ Finset.univ.filter (fun x : I => ¬ (findIdx r x).isSome),
            schurScale A₀ r c i x * (schurLeft A₀ r c * A₀) x j = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hfx : findIdx r x = none := by
            have := (Finset.mem_filter.mp hx).2
            cases h : findIdx r x <;> simp_all
          simp [schurScale, hri, hfx]
        rw [hnone, add_zero]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        refine Finset.sum_bij (fun x hx => Option.get (findIdx r x) (Finset.mem_filter.mp hx).2)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : findIdx r x₁ = some (Option.get _ (Finset.mem_filter.mp hx₁).2) := by simp
          have h2 : findIdx r x₂ = some (Option.get _ (Finset.mem_filter.mp hx₂).2) := by simp
          rw [heq] at h1
          exact (eq_of_findIdx_eq_some h1).symm.trans (eq_of_findIdx_eq_some h2)
        · intro b _
          refine ⟨r b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [findIdx_self_eq_some hr b]⟩, ?_⟩
          simp [findIdx_self_eq_some hr b]
        · intro x hx
          have hfx : ∃ b, findIdx r x = some b := by
            cases h : findIdx r x with
            | none => exfalso; simp [h] at hx
            | some b => exact ⟨b, rfl⟩
          obtain ⟨b, hb⟩ := hfx
          have hLx := hLA x j
          rw [hb] at hLx
          rw [Matrix.mul_apply] at hLx
          have hsc : schurScale A₀ r c i x = B₀inv a b := by
            dsimp [schurScale, B₀inv, B₀]
            rw [hri, hb]
          rw [hsc, hLx]
          simp [hb]
  dsimp only
  rw [Matrix.mul_assoc (schurScale A₀ r c) (schurLeft A₀ r c) A₀]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [Matrix.mul_apply]
    have hca : findIdx c (c b) = some b := findIdx_self_eq_some hc b
    rw [Finset.sum_eq_single (c b)]
    · rw [hSLA (r a) (c b), findIdx_self_eq_some hr a]
      simp only [schurRight, Matrix.of_apply, hca, ↓reduceIte]
      have hsub : (B₀inv * A₀.submatrix r id) a (c b) = (B₀inv * B₀) a b := rfl
      rw [hsub, hmulL, Matrix.one_apply]
      simp
    · intro x _ hxc
      simp [schurRight, hca, hxc]
    · intro hm; exact absurd (Finset.mem_univ (c b)) hm
  · intro i j hi
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hSLA i x, hi, zero_mul]
  · intro i j hj
    rw [Matrix.mul_apply]
    cases hri : findIdx r i with
    | none =>
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hSLA i x, hri, zero_mul]
    | some a =>
        have hsum_R : ∑ x : J, (B₀inv * A₀.submatrix r id) a x * schurRight A₀ r c x j =
            (B₀inv * A₀.submatrix r id) a j -
              ∑ d : Fin A₀.rank, (B₀inv * A₀.submatrix r id) a (c d) *
                (B₀inv * A₀.submatrix r id) d j := by
          simp only [schurRight, Matrix.of_apply]
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
          congr 1
          · simp
          · refine Eq.symm (Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (Finset.image c Finset.univ)) ?_))
            · rw [Finset.sum_image (fun a _ b _ hab => hc hab)]
              refine Finset.sum_congr rfl fun d _ => ?_
              simp [hj, findIdx_self_eq_some hc d, B₀inv, B₀]
            · intro x _ hnx
              have hfx : findIdx c x = none := by
                by_contra hne
                cases h : findIdx c x with
                | none => exact hne h
                | some d => exact hnx (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, eq_of_findIdx_eq_some h⟩)
              simp [hfx, hj]
        have hmul_B : ∀ d : Fin A₀.rank, (B₀inv * A₀.submatrix r id) a (c d) = (B₀inv * B₀) a d :=
          fun d => rfl
        have heq_sum : ∑ x : J, (schurScale A₀ r c * (schurLeft A₀ r c * A₀)) i x *
            schurRight A₀ r c x j =
            ∑ x : J, (B₀inv * A₀.submatrix r id) a x * schurRight A₀ r c x j := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hSLA i x, hri]
        rw [heq_sum, hsum_R]
        simp_rw [hmul_B, hmulL, Matrix.one_apply]
        simp

/-! ## Section 4: EGOW `d`-Linear Schur-Complement Rank-Ceiling Theorem -/

/-- Helper: `subsetMono` of a finset `U` has `degreeOf m ≤ 1`. -/
private theorem degreeOf_monomial_subsetMono_le {d : Nat} {F : Type*} [CommSemiring F]
    (U : Finset (Fin d)) (c : F) (m : Fin d) :
    (MvPolynomial.monomial (subsetMono U) c).degreeOf m ≤ 1 := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ hc, subsetMono_apply]
    split_ifs <;> omega

/-- Helper: if every entry of a `Fin k'` matrix of polynomials has `degreeOf m ≤ 1`, its
determinant has `degreeOf m ≤ k'`. -/
private theorem degreeOf_det_le_of_entry_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {d : Nat} {F : Type*} [CommRing F]
    (M : Matrix α α (MvPolynomial (Fin d) F)) (m : Fin d)
    (hdeg : ∀ x y, (M x y).degreeOf m ≤ 1) :
    M.det.degreeOf m ≤ Fintype.card α := by
  classical
  rw [Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le m Finset.univ
    (fun σ : Equiv.Perm α => ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) F) *
      ∏ i : α, M (σ i) i)).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le m _ _).trans ?_
  have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) F) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) :=
    (map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin d) F) (Equiv.Perm.sign σ : ℤ)).symm
  rw [hcast, MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le m Finset.univ (fun i => M (σ i) i)).trans ?_
  calc ∑ i : α, (M (σ i) i).degreeOf m ≤ ∑ _i : α, 1 := Finset.sum_le_sum fun i _ => hdeg (σ i) i
    _ = Fintype.card α := by simp

/-- Helper: `degreeOf m` of a finite sum over subsets of `subsetMono U` is at most `1`. -/
private theorem degreeOf_sum_subsetMono_le {d : Nat} {F : Type*} [CommSemiring F]
    (c : Finset (Fin d) → F) (m : Fin d) :
    (∑ U : Finset (Fin d), MvPolynomial.monomial (subsetMono U) (c U)).degreeOf m ≤ 1 := by
  refine (MvPolynomial.degreeOf_sum_le m Finset.univ
    (fun U => MvPolynomial.monomial (subsetMono U) (c U))).trans ?_
  exact Finset.sup_le fun U _ => degreeOf_monomial_subsetMono_le U (c U) m

/-- Helper: sum of `subsetMono (f x)` equals `subsetMono W` iff `f` partitions `W` into
pairwise disjoint subsets. -/
private theorem sum_subsetMono_eq_iff {α : Type*} [Fintype α] {d : Nat}
    (f : α → Finset (Fin d)) (W : Finset (Fin d)) :
    (∑ x : α, subsetMono (f x)) = subsetMono W ↔
      (∀ x : α, f x ⊆ W) ∧
      (∀ x y : α, x ≠ y → Disjoint (f x) (f y)) ∧
      Finset.univ.biUnion f = W := by
  classical
  constructor
  · intro hsum
    have hcoord : ∀ m : Fin d, (∑ x : α, if m ∈ f x then (1 : Nat) else 0) =
        if m ∈ W then 1 else 0 := by
      intro m
      have hm := DFunLike.congr_fun hsum m
      simpa [Finsupp.finsetSum_apply, subsetMono_apply] using hm
    have hcard : ∀ m : Fin d, (Finset.univ.filter fun x : α => m ∈ f x).card =
        if m ∈ W then 1 else 0 := by
      intro m
      rw [Finset.card_filter]
      exact hcoord m
    refine ⟨?_, ?_, ?_⟩
    · intro x m hm
      have hc := hcard m
      have hpos : 0 < (Finset.univ.filter fun y : α => m ∈ f y).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      by_contra hmW
      simp only [hmW, ↓reduceIte] at hc
      omega
    · intro x y hxy
      rw [Finset.disjoint_left]
      intro m hmx hmy
      have hsub : ({x, y} : Finset α) ⊆ Finset.univ.filter (fun z => m ∈ f z) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [hmx, hmy]
      have h2 : 2 ≤ (Finset.univ.filter fun z : α => m ∈ f z).card := by
        calc 2 = ({x, y} : Finset α).card := (Finset.card_pair hxy).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hc := hcard m
      split_ifs at hc <;> omega
    · ext m
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      have hc := hcard m
      constructor
      · rintro ⟨x, hx⟩
        have hpos : 0 < (Finset.univ.filter fun z : α => m ∈ f z).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        by_contra hmW
        simp only [hmW, ↓reduceIte] at hc
        omega
      · intro hmW
        simp only [hmW, ↓reduceIte] at hc
        have hpos : 0 < (Finset.univ.filter fun z : α => m ∈ f z).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨hsub, hdisj, hunion⟩
    ext m
    simp only [Finsupp.finsetSum_apply, subsetMono_apply]
    by_cases hmW : m ∈ W
    · simp only [hmW, ↓reduceIte]
      have hm_bi := hunion ▸ hmW
      rw [Finset.mem_biUnion] at hm_bi
      obtain ⟨x₀, _, hx₀⟩ := hm_bi
      rw [Finset.sum_eq_single x₀]
      · simp [hx₀]
      · intro y _ hyx₀
        have hy_not : m ∉ f y := fun hy =>
          (Finset.disjoint_left.mp (hdisj y x₀ hyx₀) hy) hx₀
        simp [hy_not]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · simp only [hmW, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx_not : m ∉ f x := fun h => hmW (hsub x h)
      simp [hx_not]

/-- Helper: product over `Option α` splits into `f none * ∏ a : α, f (some a)`. -/
private theorem prod_option_univ {α M : Type*} [Fintype α] [CommMonoid M]
    (f : Option α → M) :
    (∏ x : Option α, f x) = f none * ∏ a : α, f (some a) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ none)]
  congr 1
  symm
  refine Finset.prod_bij (fun a _ => some a) ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro a₁ _ a₂ _ h; simpa using h
  · intro x hx
    cases x with
    | none => simp at hx
    | some a => exact ⟨a, Finset.mem_univ a, rfl⟩
  · intro a _; rfl

/-- Helper: product of linear combinations of squarefree subset monomials `∏ x, ∑ U, M_U · X^U`
expanded by `Fintype.prod_sum`, with coefficient extraction at `subsetMono W`. -/
private theorem coeff_subsetMono_prod_sum {α : Type*} [Fintype α] [DecidableEq α]
    {d : Nat} {F : Type*} [Field F]
    (a : α → Finset (Fin d) → F) (W : Finset (Fin d)) :
    (∏ x : α, ∑ U : Finset (Fin d), MvPolynomial.monomial (subsetMono U) (a x U)).coeff (subsetMono W) =
      ∑ f : α → Finset (Fin d),
        if (∑ x : α, subsetMono (f x)) = subsetMono W then ∏ x : α, a x (f x) else 0 := by
  classical
  rw [Fintype.prod_sum]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hprod : (∏ x : α, MvPolynomial.monomial (subsetMono (f x)) (a x (f x))) =
      MvPolynomial.monomial (∑ x : α, subsetMono (f x)) (∏ x : α, a x (f x)) := by
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
          MvPolynomial.monomial_mul_monomial]
  rw [hprod, MvPolynomial.coeff_monomial]

/-- Abstract EGOW determinant-vanishing coefficient identity factored out to prevent `whnf`
reduction through Schur conjugation matrices during polynomial degree checks. -/
private theorem egow_det_coeff_zero {F : Type*} [Field F] {k d : Nat}
    (S_grid : Finset F) (hS_ne : S_grid.Nonempty) (hS_card : k + 2 ≤ S_grid.card)
    (c_entry : Finset (Fin d) → Option (Fin k) → Option (Fin k) → F)
    (h_eval : ∀ t : Fin d → F, (∀ m, t m ∈ S_grid) →
      (Matrix.of fun x y : Option (Fin k) =>
        ∑ U : Finset (Fin d), (∏ m ∈ U, t m) * c_entry U x y).det = 0)
    (S_sub : Finset (Fin d)) :
    ∑ σ : Equiv.Perm (Option (Fin k)), (Equiv.Perm.sign σ : F) *
      ∑ f : Option (Fin k) → Finset (Fin d),
        (if (∑ x : Option (Fin k), subsetMono (f x)) = subsetMono S_sub then
          ∏ x : Option (Fin k), c_entry (f x) x (σ x)
        else 0) = 0 := by
  classical
  let S_mat : Matrix (Option (Fin k)) (Option (Fin k)) (MvPolynomial (Fin d) F) :=
    Matrix.of fun x y =>
      ∑ U : Finset (Fin d), MvPolynomial.monomial (subsetMono U) (c_entry U x y)
  have hS_zero : S_mat.det = 0 := by
    refine mvPoly_eq_zero_of_eval_zero_grid S_mat.det S_grid hS_ne ?_ ?_
    · intro m_var
      have hdeg := degreeOf_det_le_of_entry_le_one S_mat m_var fun x y => by
        dsimp only [S_mat, Matrix.of_apply]
        exact degreeOf_sum_subsetMono_le (fun U => c_entry U x y) m_var
      rw [Fintype.card_option, Fintype.card_fin] at hdeg
      omega
    · intro t ht
      have hev : S_mat.map (MvPolynomial.eval t) = Matrix.of fun x y : Option (Fin k) =>
          ∑ U : Finset (Fin d), (∏ m ∈ U, t m) * c_entry U x y := by
        ext x y
        simp only [S_mat, Matrix.map_apply, Matrix.of_apply, map_sum, MvPolynomial.eval_monomial]
        refine Finset.sum_congr rfl fun U _ => ?_
        have hprod : (subsetMono U).prod (fun m e => t m ^ e) = ∏ m ∈ U, t m := by
          clear ‹U ∈ Finset.univ›
          induction U using Finset.induction_on with
          | empty => simp [subsetMono_empty]
          | insert a s ha ih =>
              have hadd : subsetMono (insert a s) = Finsupp.single a 1 + subsetMono s := by
                unfold subsetMono
                rw [Finset.sum_insert ha]
              have hsin : ((Finsupp.single a 1).prod fun m e => t m ^ e) = t a := by
                rw [Finsupp.prod_single_index (a := a) (h_zero := pow_zero (t a)), pow_one]
              rw [hadd, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
                hsin, ih, Finset.prod_insert ha]
        rw [hprod, mul_comm]
      rw [RingHom.map_det]
      change (S_mat.map (MvPolynomial.eval t)).det = 0
      rw [hev]
      exact h_eval t ht
  have hdet0 := congrArg (fun p : MvPolynomial (Fin d) F => p.coeff (subsetMono S_sub)) hS_zero
  have h0_coeff : (0 : MvPolynomial (Fin d) F).coeff (subsetMono S_sub) = 0 := by simp
  rw [← Matrix.det_transpose, Matrix.det_apply', MvPolynomial.coeff_sum, h0_coeff] at hdet0
  conv_rhs => rw [← hdet0]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) F) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) :=
    (map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin d) F) (Equiv.Perm.sign σ : ℤ)).symm
  rw [hcast, MvPolynomial.coeff_C_mul]
  congr 1
  simp only [Matrix.transpose_apply, S_mat, Matrix.of_apply]
  exact (coeff_subsetMono_prod_sum (fun x U => c_entry U x (σ x)) S_sub).symm

/-- Matrix masking helper: zero out all rows in `range rIdx`. -/
private def maskRowNone {I J F : Type*} [DecidableEq I] [Zero F] {k : Nat}
    (rIdx : Fin k → I) (M : Matrix I J F) : Matrix I J F :=
  Matrix.of fun i j => match findIdx rIdx i with | none => M i j | some _ => 0

/-- Matrix masking helper: keep only rows in `range rIdx`. -/
private def maskRowSome {I J F : Type*} [DecidableEq I] [Zero F] {k : Nat}
    (rIdx : Fin k → I) (M : Matrix I J F) : Matrix I J F :=
  Matrix.of fun i j => match findIdx rIdx i with | some _ => M i j | none => 0

/-- Matrix masking helper: keep only columns in `range cIdx` on rows with `findIdx rIdx i = none`. -/
private def maskRowNoneColSome {I J F : Type*} [DecidableEq I] [DecidableEq J] [Zero F] {k : Nat}
    (rIdx : Fin k → I) (cIdx : Fin k → J) (M : Matrix I J F) : Matrix I J F :=
  Matrix.of fun i j =>
    match findIdx rIdx i, findIdx cIdx j with
    | none, some _ => M i j
    | _, _ => 0

/-- Matrix masking helper: restrict to `(findIdx rIdx i = none, findIdx cIdx j = none)`. -/
private def maskBothNone {I J F : Type*} [DecidableEq I] [DecidableEq J] [Zero F] {k : Nat}
    (rIdx : Fin k → I) (cIdx : Fin k → J) (M : Matrix I J F) : Matrix I J F :=
  Matrix.of fun i j =>
    match findIdx rIdx i, findIdx cIdx j with
    | none, none => M i j
    | _, _ => 0

/-- Rank of `maskRowSome rIdx M` is at most `k`. -/
private theorem rank_maskRowSome_le {I J F : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F] {k : Nat} (rIdx : Fin k → I) (M : Matrix I J F) :
    (maskRowSome rIdx M).rank ≤ k := by
  classical
  refine (Matrix.rank_le_card_of_support_subset _ ((Finset.univ : Finset (Fin k)).image rIdx) ?_).trans ?_
  · intro i hi
    rw [Function.mem_support] at hi
    cases h : findIdx rIdx i with
    | none =>
        exfalso
        apply hi
        ext j
        simp [maskRowSome, h]
    | some a =>
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, eq_of_findIdx_eq_some h⟩
  · exact Finset.card_image_le.trans (by simp)

/-- Rank of `maskRowNoneColSome rIdx cIdx M` is at most `k`. -/
private theorem rank_maskRowNoneColSome_le {I J F : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F] {k : Nat} (rIdx : Fin k → I) (cIdx : Fin k → J)
    (M : Matrix I J F) :
    (maskRowNoneColSome rIdx cIdx M).rank ≤ k := by
  classical
  rw [← Matrix.rank_transpose]
  refine (Matrix.rank_le_card_of_support_subset _ ((Finset.univ : Finset (Fin k)).image cIdx) ?_).trans ?_
  · intro j hj
    rw [Function.mem_support] at hj
    cases h : findIdx cIdx j with
    | none =>
        exfalso
        apply hj
        ext i
        cases hr : findIdx rIdx i <;> simp [maskRowNoneColSome, h, hr]
    | some b =>
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, eq_of_findIdx_eq_some h⟩
  · exact Finset.card_image_le.trans (by simp)

/-- Rank of a matrix whose columns lie in a submodule `S` of `I → F` is at most `finrank F S`. -/
private theorem rank_le_finrank_of_col_mem {I J F : Type*} [Fintype I] [Fintype J] [Field F]
    (M : Matrix I J F) (S : Submodule F (I → F)) (hcol : ∀ j : J, M.col j ∈ S) :
    M.rank ≤ Module.finrank F S := by
  rw [Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact hcol j

/-- Rank of a matrix whose rows lie in a submodule `S` of `J → F` is at most `finrank F S`. -/
private theorem rank_le_finrank_of_row_mem {I J F : Type*} [Fintype I] [Fintype J] [Field F]
    (M : Matrix I J F) (S : Submodule F (J → F)) (hrow : ∀ i : I, M.row i ∈ S) :
    M.rank ≤ Module.finrank F S := by
  rw [Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact hrow i

/-- Cardinality of `(Finset.univ : Finset (Fin d)).powersetCard s` times `m ^ s` equals the sum over
all subsets `U` of size `1 ≤ U.card ≤ d / 2`. -/
private theorem sum_pow_card_subset_le {d m : Nat} :
    ∑ U ∈ (Finset.univ : Finset (Fin d)).powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ d / 2),
      m ^ U.card =
      ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s := by
  classical
  have hpart :
      ((Finset.univ : Finset (Fin d)).powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ d / 2)) =
        (Finset.Icc 1 (d / 2)).biUnion fun s => (Finset.univ : Finset (Fin d)).powersetCard s := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨U.card, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl (fun U hU => by rw [(Finset.mem_powersetCard.mp hU).2])]
    simp [Finset.card_powersetCard]
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro U hU₁ hU₂
    exact hne ((Finset.mem_powersetCard.mp hU₁).2.symm.trans (Finset.mem_powersetCard.mp hU₂).2)

/-- **EGOW Multilinear Matrix-Rank Ceiling (`egow_multilinear_rank_ceiling`):**
Let `ψ : MultilinearMap F (fun _ : Fin d => W) V` be a `d`-linear map, `M : LinearRankMeasure F V I J`
a linear matrix-rank measure, and `g : Fin m → W` a family in `W`. Suppose every
rank-1 image `ψ w` (`w : Fin d → W`) satisfies `M.rank (ψ w) ≤ r`, and suppose `Infinite F` or
`r + 2 ≤ Fintype.card F`. Then **every** element `f` in the `F`-linear span of `{ψ (g ∘ e)}`
satisfies:
`M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s)`. -/
theorem egow_multilinear_rank_ceiling
    {F W V I J : Type*} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {d m r : Nat} (ψ : MultilinearMap F (fun _ : Fin d => W) V)
    (M : LinearRankMeasure F V I J) (g : Fin m → W)
    (hrank : ∀ w : Fin d → W, M.rank (ψ w) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) :
    ∀ f ∈ Submodule.span F (Set.range fun e : Fin d → Fin m => ψ (fun j => g (e j))),
      M.rank f ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s) := by
  classical
  -- Base case `d = 0`: `Fin 0 → Fin m` has 1 element.
  cases d with
  | zero =>
      intro f hf
      have hsp0 : Submodule.span F (Set.range fun e : Fin 0 → Fin m => ψ (fun j => g (e j))) =
          Submodule.span F {ψ (fun j => Fin.elim0 j)} := by
        congr 1; ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨e, rfl⟩; congr; ext j; exact Fin.elim0 j
        · rintro rfl; exact ⟨fun j => Fin.elim0 j, by congr; ext j; exact Fin.elim0 j⟩
      rw [hsp0, Submodule.mem_span_singleton] at hf
      obtain ⟨c, rfl⟩ := hf
      calc M.rank (c • ψ fun j => Fin.elim0 j)
          ≤ M.rank (ψ fun j => Fin.elim0 j) := M.rank_smul_le c _
        _ ≤ r := hrank _
        _ ≤ 2 * r * 1 := by omega
        _ ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (0 / 2), Nat.choose 0 s * m ^ s) :=
            Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  | succ d' =>
      let d := d' + 1
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · intro f hf
        have hbot : Submodule.span F (Set.range fun e : Fin d → Fin 0 => ψ (fun j => g (e j))) = ⊥ := by
          rw [Submodule.span_eq_bot]
          rintro x ⟨e, rfl⟩
          exact Fin.elim0 (e 0)
        rw [hbot, Submodule.mem_bot] at hf
        subst hf
        simp
      -- Grid `S_grid` of cardinality `r + 2`.
      obtain ⟨S_grid, hS_card⟩ := exists_finset_card_of_infinite_or_le (r + 2) hF
      have hS_ne : S_grid.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick `w0` maximizing `M.rank (ψ w0) ≤ r`.
      let ach : Finset Nat :=
        (Finset.range (r + 1)).filter fun s => ∃ w : Fin d → W, M.rank (ψ w) = s
      have hach_ne : ach.Nonempty :=
        ⟨M.rank (ψ (fun _ => 0)), Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrank _)), _, rfl⟩⟩
      let maxR := ach.max' hach_ne
      obtain ⟨hmax_lt, w0, hw0⟩ := Finset.mem_filter.mp (Finset.max'_mem ach hach_ne)
      have hmax_le_r : maxR ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmax_lt)
      have hmax_bound : ∀ w : Fin d → W, M.rank (ψ w) ≤ maxR := fun w =>
        Finset.le_max' ach _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrank w)), w, rfl⟩)
      -- Extract invertible minor of `A₀ := M.mat (ψ w0)` with `k := A₀.rank = maxR`.
      let A₀ : Matrix I J F := M.mat (ψ w0)
      let k := A₀.rank
      have hk_eq : k = maxR := hw0
      have hk_le_r : k ≤ r := hk_eq.symm ▸ hmax_le_r
      have hk_max : ∀ w : Fin d → W, M.rank (ψ w) ≤ k := fun w => hk_eq.symm ▸ hmax_bound w
      obtain ⟨rIdx, cIdx, hr_inj, hc_inj, hspan_r, hunit⟩ := exists_invertible_submatrix_of_rank_eq A₀
      have hA₀_base := schur_reduce_base A₀ rIdx cIdx hr_inj hc_inj hspan_r hunit
      -- Conjugated linear map `M'` and multilinear map `Φ'`.
      let M' : V →ₗ[F] Matrix I J F :=
        { toFun := fun v => schurScale A₀ rIdx cIdx * schurLeft A₀ rIdx cIdx * M.mat v * schurRight A₀ rIdx cIdx
          map_add' := fun x y => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c x => by rw [map_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
      have hM'_rank : ∀ v : V, (M' v).rank = M.rank v :=
        fun v => schur_conj_rank_eq A₀ rIdx cIdx hr_inj hunit (M.mat v)
      let Φ' : MultilinearMap F (fun _ : Fin d => W) (Matrix I J F) := M'.compMultilinearMap ψ
      let sliceMat : Finset (Fin d) → (Fin d → W) → Matrix I J F :=
        fun U w => Φ' (fun j => if j ∈ U then w j else w0 j)
      have hslice_empty : ∀ w i j, (findIdx rIdx i = none → sliceMat ∅ w i j = 0) ∧
          (findIdx cIdx j = none → sliceMat ∅ w i j = 0) ∧
          (∀ a b : Fin k, sliceMat ∅ w (rIdx a) (cIdx b) = if a = b then 1 else 0) := by
        intro w i j
        have h0 : sliceMat ∅ w = schurScale A₀ rIdx cIdx * schurLeft A₀ rIdx cIdx * A₀ * schurRight A₀ rIdx cIdx := by
          dsimp only [sliceMat, Φ', M', A₀]
          simp
        rw [h0]
        exact ⟨fun hi => hA₀_base.2.1 i j hi, fun hj => hA₀_base.2.2 i j hj, hA₀_base.1⟩
      -- Build explicit finite generator families for columns and rows.
      let smallSubsets : Finset (Finset (Fin d)) :=
        Finset.univ.powerset.filter fun U => 1 ≤ U.card ∧ U.card ≤ d / 2
      let ColGenIdx := Σ U : ↥smallSubsets, (U.1 → Fin m) × Fin k
      let colGenFn : ColGenIdx → (I → F) := fun p =>
        (sliceMat p.1.1 (fun idx => if h : idx ∈ p.1.1 then g (p.2.1 ⟨idx, h⟩) else 0)).col (cIdx p.2.2)
      let rowGenFn : ColGenIdx → (J → F) := fun p =>
        (sliceMat p.1.1 (fun idx => if h : idx ∈ p.1.1 then g (p.2.1 ⟨idx, h⟩) else 0)).row (rIdx p.2.2)
      let ColSub : Submodule F (I → F) := Submodule.span F (Set.range colGenFn)
      let RowSub : Submodule F (J → F) := Submodule.span F (Set.range rowGenFn)
      have hCol_fin : Module.Finite F ColSub := Module.Finite.span_of_finite F (Set.finite_range _)
      have hRow_fin : Module.Finite F RowSub := Module.Finite.span_of_finite F (Set.finite_range _)
      have hcard_idx : Fintype.card ColGenIdx =
          k * ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s := by
        rw [Fintype.card_sigma]
        have hterm : ∀ U : ↥smallSubsets, Fintype.card ((U.1 → Fin m) × Fin k) = k * m ^ U.1.card := by
          intro U
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
            Nat.mul_comm]
        simp_rw [hterm]
        rw [Finset.sum_coe_sort smallSubsets (fun U => k * m ^ U.card),
          ← Finset.mul_sum, sum_pow_card_subset_le]
      have hCol_dim : Module.finrank F ColSub ≤ k * ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s := by
        refine (finrank_span_le_card _).trans ?_
        rw [Set.toFinset_card]
        exact (Fintype.card_range_le colGenFn).trans hcard_idx.le
      have hRow_dim : Module.finrank F RowSub ≤ k * ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s := by
        refine (finrank_span_le_card _).trans ?_
        rw [Set.toFinset_card]
        exact (Fintype.card_range_le rowGenFn).trans hcard_idx.le
      -- Congruence on `U` for `sliceMat U`.
      have hslice_congr : ∀ (U : Finset (Fin d)) (w₁ w₂ : Fin d → W),
          (∀ idx ∈ U, w₁ idx = w₂ idx) → sliceMat U w₁ = sliceMat U w₂ := by
        intro U w₁ w₂ hw
        dsimp only [sliceMat]
        congr 1
        ext idx
        split_ifs with h
        · exact hw idx h
        · rfl
      -- Column and row membership for `sliceMat U w` when `w idx ∈ span(g)` for `idx ∈ U`.
      have hslice_col_mem : ∀ (U : Finset (Fin d)), U ∈ smallSubsets →
          ∀ (w : Fin d → W) (b : Fin k),
            (∀ idx ∈ U, w idx ∈ Submodule.span F (Set.range g)) →
            (sliceMat U w).col (cIdx b) ∈ ColSub := by
        intro U hU w b hw_sp
        have haux : ∀ (T : Finset (Fin d)) (u : Fin d → W),
            (∀ idx ∈ U, idx ∈ T ∨ ∃ l : Fin m, u idx = g l) →
            (∀ idx ∈ T, idx ∈ U → u idx ∈ Submodule.span F (Set.range g)) →
            (sliceMat U u).col (cIdx b) ∈ ColSub := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
              intro u hu _
              have hex : ∀ idx : U, ∃ l : Fin m, u idx.1 = g l := by
                rintro ⟨idx, hidx⟩
                rcases hu idx hidx with hmem | hgl
                · simp at hmem
                · exact hgl
              let e : U → Fin m := fun p => Classical.choose (hex p)
              have heq : sliceMat U u =
                  sliceMat U (fun idx => if h : idx ∈ U then g (e ⟨idx, h⟩) else 0) := by
                refine hslice_congr U _ _ fun idx hidx => ?_
                simp only [hidx, ↓reduceDIte]
                exact Classical.choose_spec (hex ⟨idx, hidx⟩)
              rw [heq]
              exact Submodule.subset_span ⟨⟨⟨U, hU⟩, (e, b)⟩, rfl⟩
          | insert a T ha ih =>
              intro u hu hu_sp
              by_cases haU : a ∈ U
              · have hua : u a ∈ Submodule.span F (Set.range g) := hu_sp a (Finset.mem_insert_self a T) haU
                obtain ⟨coeffs, hcoeffs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hua
                have hupd : (fun j => if j ∈ U then u j else w0 j) =
                    Function.update (fun j => if j ∈ U then u j else w0 j) a
                      (∑ l : Fin m, coeffs l • g l) := by
                  ext j
                  by_cases hj : j = a
                  · subst hj
                    have hsum : (∑ l : Fin m, coeffs l • g l) = u j := by
                      simpa [Finsupp.sum_fintype] using hcoeffs
                    simp [haU, hsum]
                  · simp [hj]
                have hsplit : sliceMat U u =
                    ∑ l : Fin m, coeffs l • sliceMat U (Function.update u a (g l)) := by
                  dsimp only [sliceMat]
                  rw [hupd, Φ'.map_update_sum]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [Φ'.map_update_smul]
                  congr 1
                  refine congrArg Φ' (funext fun j => ?_)
                  by_cases hj : j = a
                  · subst hj; simp [haU]
                  · simp [hj]
                have hcol_eq : (sliceMat U u).col (cIdx b) =
                    ∑ l : Fin m, coeffs l • (sliceMat U (Function.update u a (g l))).col (cIdx b) := by
                  ext i
                  rw [hsplit]
                  simp [Matrix.col_apply, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply]
                rw [hcol_eq]
                refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ih _ ?_ ?_)
                · intro idx hidx
                  by_cases hja : idx = a
                  · subst hja; exact Or.inr ⟨l, by simp⟩
                  · rcases hu idx hidx with hmem | hgl
                    · rcases Finset.mem_insert.mp hmem with rfl | hT
                      · exact absurd rfl hja
                      · exact Or.inl hT
                    · exact Or.inr (by obtain ⟨l', hl'⟩ := hgl; exact ⟨l', by simp [hja, hl']⟩)
                · intro idx hidxT hidxU
                  have hja : idx ≠ a := fun h => ha (h ▸ hidxT)
                  simpa [hja] using hu_sp idx (Finset.mem_insert_of_mem hidxT) hidxU
              · refine ih u ?_ ?_
                · intro idx hidx
                  rcases hu idx hidx with hmem | hgl
                  · rcases Finset.mem_insert.mp hmem with rfl | hT
                    · exact absurd hidx haU
                    · exact Or.inl hT
                  · exact Or.inr hgl
                · intro idx hidxT hidxU
                  exact hu_sp idx (Finset.mem_insert_of_mem hidxT) hidxU
        exact haux U w (fun idx hidx => Or.inl hidx) (fun idx hidx _ => hw_sp idx hidx)
      have hslice_row_mem : ∀ (U : Finset (Fin d)), U ∈ smallSubsets →
          ∀ (w : Fin d → W) (a : Fin k),
            (∀ idx ∈ U, w idx ∈ Submodule.span F (Set.range g)) →
            (sliceMat U w).row (rIdx a) ∈ RowSub := by
        intro U hU w a hw_sp
        have haux : ∀ (T : Finset (Fin d)) (u : Fin d → W),
            (∀ idx ∈ U, idx ∈ T ∨ ∃ l : Fin m, u idx = g l) →
            (∀ idx ∈ T, idx ∈ U → u idx ∈ Submodule.span F (Set.range g)) →
            (sliceMat U u).row (rIdx a) ∈ RowSub := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
              intro u hu _
              have hex : ∀ idx : U, ∃ l : Fin m, u idx.1 = g l := by
                rintro ⟨idx, hidx⟩
                rcases hu idx hidx with hmem | hgl
                · simp at hmem
                · exact hgl
              let e : U → Fin m := fun p => Classical.choose (hex p)
              have heq : sliceMat U u =
                  sliceMat U (fun idx => if h : idx ∈ U then g (e ⟨idx, h⟩) else 0) := by
                refine hslice_congr U _ _ fun idx hidx => ?_
                simp only [hidx, ↓reduceDIte]
                exact Classical.choose_spec (hex ⟨idx, hidx⟩)
              rw [heq]
              exact Submodule.subset_span ⟨⟨⟨U, hU⟩, (e, a)⟩, rfl⟩
          | insert a₀ T ha₀ ih =>
              intro u hu hu_sp
              by_cases haU : a₀ ∈ U
              · have hua : u a₀ ∈ Submodule.span F (Set.range g) := hu_sp a₀ (Finset.mem_insert_self a₀ T) haU
                obtain ⟨coeffs, hcoeffs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hua
                have hupd : (fun j => if j ∈ U then u j else w0 j) =
                    Function.update (fun j => if j ∈ U then u j else w0 j) a₀
                      (∑ l : Fin m, coeffs l • g l) := by
                  ext j
                  by_cases hj : j = a₀
                  · subst hj
                    have hsum : (∑ l : Fin m, coeffs l • g l) = u j := by
                      simpa [Finsupp.sum_fintype] using hcoeffs
                    simp [haU, hsum]
                  · simp [hj]
                have hsplit : sliceMat U u =
                    ∑ l : Fin m, coeffs l • sliceMat U (Function.update u a₀ (g l)) := by
                  dsimp only [sliceMat]
                  rw [hupd, Φ'.map_update_sum]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [Φ'.map_update_smul]
                  congr 1
                  refine congrArg Φ' (funext fun j => ?_)
                  by_cases hj : j = a₀
                  · subst hj; simp [haU]
                  · simp [hj]
                have hrow_eq : (sliceMat U u).row (rIdx a) =
                    ∑ l : Fin m, coeffs l • (sliceMat U (Function.update u a₀ (g l))).row (rIdx a) := by
                  ext j
                  rw [hsplit]
                  simp [Matrix.row_apply, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply]
                rw [hrow_eq]
                refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ih _ ?_ ?_)
                · intro idx hidx
                  by_cases hja : idx = a₀
                  · subst hja; exact Or.inr ⟨l, by simp⟩
                  · rcases hu idx hidx with hmem | hgl
                    · rcases Finset.mem_insert.mp hmem with rfl | hT
                      · exact absurd rfl hja
                      · exact Or.inl hT
                    · exact Or.inr (by obtain ⟨l', hl'⟩ := hgl; exact ⟨l', by simp [hja, hl']⟩)
                · intro idx hidxT hidxU
                  have hja : idx ≠ a₀ := fun h => ha₀ (h ▸ hidxT)
                  simpa [hja] using hu_sp idx (Finset.mem_insert_of_mem hidxT) hidxU
              · refine ih u ?_ ?_
                · intro idx hidx
                  rcases hu idx hidx with hmem | hgl
                  · rcases Finset.mem_insert.mp hmem with rfl | hT
                    · exact absurd hidx haU
                    · exact Or.inl hT
                  · exact Or.inr hgl
                · intro idx hidxT hidxU
                  exact hu_sp idx (Finset.mem_insert_of_mem hidxT) hidxU
        exact haux U w (fun idx hidx => Or.inl hidx) (fun idx hidx _ => hw_sp idx hidx)
      -- Strong induction on `n_card = S_sub.card` for decomposing `sliceMat S_sub w` on `(none, none)`.
      have hdecomp : ∀ (n_card : Nat) (S_sub : Finset (Fin d)),
          S_sub.card = n_card → S_sub.Nonempty →
          ∀ (w : Fin d → W), (∀ idx, w idx ∈ Submodule.span F (Set.range g)) →
          ∃ (C_mat R_mat : Matrix I J F),
            (∀ j, C_mat.col j ∈ ColSub) ∧
            (∀ i, R_mat.row i ∈ RowSub) ∧
            (∀ i j, findIdx rIdx i = none → findIdx cIdx j = none →
              sliceMat S_sub w i j = C_mat i j + R_mat i j) := by
        intro n_card
        induction n_card using Nat.strong_induction_on with
        | _ n_card ih =>
            intro S_sub hWcard hWne w hw_sp
            have hcoeff_zero : ∀ i j, findIdx rIdx i = none → findIdx cIdx j = none →
                ∑ σ : Equiv.Perm (Option (Fin k)), (Equiv.Perm.sign σ : F) *
                  ∑ f : Option (Fin k) → Finset (Fin d),
                    (if (∑ x : Option (Fin k), subsetMono (f x)) = subsetMono S_sub then
                      ∏ x : Option (Fin k), sliceMat (f x) w (Option.elim x i rIdx) (Option.elim (σ x) j cIdx)
                    else 0) = 0 := by
              intro i j _ _
              refine egow_det_coeff_zero S_grid hS_ne (by omega)
                (fun U x y => sliceMat U w (Option.elim x i rIdx) (Option.elim y j cIdx)) ?_ S_sub
              intro t _
              have heval_mat : (Matrix.of fun x y : Option (Fin k) =>
                  ∑ U : Finset (Fin d), (∏ m ∈ U, t m) *
                    sliceMat U w (Option.elim x i rIdx) (Option.elim y j cIdx)) =
                  (Φ' (fun m => w0 m + t m • w m)).submatrix
                    (fun x => Option.elim x i rIdx) (fun y => Option.elim y j cIdx) := by
                ext x y
                simp only [Matrix.of_apply, Matrix.submatrix_apply]
                rw [multilinear_add_smul_expand Φ' w0 w t]
                simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sliceMat]
              rw [heval_mat]
              have hrank_le : (Φ' (fun m => w0 m + t m • w m)).rank ≤ k := by
                rw [show Φ' (fun m => w0 m + t m • w m) = M' (ψ (fun m => w0 m + t m • w m)) from rfl,
                  hM'_rank]
                exact hk_max _
              exact submatrix_det_eq_zero_of_rank_lt
                (show (Φ' (fun m => w0 m + t m • w m)).rank < Fintype.card (Option (Fin k)) by
                  rw [Fintype.card_option, Fintype.card_fin]; omega)
                (fun x => Option.elim x i rIdx) (fun y => Option.elim y j cIdx)
            let fBase : Option (Fin k) → Finset (Fin d) := fun x => Option.elim x S_sub (fun _ => ∅)
            let partSet : Finset (Equiv.Perm (Option (Fin k)) × (Option (Fin k) → Finset (Fin d))) :=
              Finset.univ.filter fun p =>
                (∑ x : Option (Fin k), subsetMono (p.2 x)) = subsetMono S_sub ∧ p ≠ (1, fBase)
            have hchoose : ∀ (p : Equiv.Perm (Option (Fin k)) × (Option (Fin k) → Finset (Fin d))),
                ∃ (C_p R_p : Matrix I J F),
                  (∀ j, C_p.col j ∈ ColSub) ∧
                  (∀ i, R_p.row i ∈ RowSub) ∧
                  (∀ i j, findIdx rIdx i = none → findIdx cIdx j = none →
                    C_p i j + R_p i j =
                      if p ∈ partSet then
                        - ((Equiv.Perm.sign p.1 : F) *
                          ∏ x : Option (Fin k),
                            sliceMat (p.2 x) w (Option.elim x i rIdx) (Option.elim (p.1 x) j cIdx))
                      else 0) := by
              intro p
              by_cases hp : p ∈ partSet
              · rcases p with ⟨σ, f⟩
                have hp_mem := Finset.mem_filter.mp hp
                have hpart : (∑ x : Option (Fin k), subsetMono (f x)) = subsetMono S_sub := hp_mem.2.1
                have hne_base : (σ, f) ≠ (1, fBase) := hp_mem.2.2
                obtain ⟨hf_sub, hf_disj, hf_union⟩ := (sum_subsetMono_eq_iff f S_sub).mp hpart
                by_cases hσ0 : σ none = none
                · by_cases hf0 : f none = ∅ ∨ f none = S_sub
                  · refine ⟨0, 0, fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _, ?_⟩
                    intro i j hi hj
                    simp only [Matrix.zero_apply, add_zero, hp, ↓reduceIte]
                    symm
                    rw [neg_eq_zero, mul_eq_zero]
                    right
                    rcases hf0 with h_emp | h_W
                    · refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
                      simp only [Option.elim_none, hσ0]
                      rw [h_emp]
                      exact (hslice_empty w i j).1 hi
                    · have h_all_empty : ∀ a : Fin k, f (some a) = ∅ := by
                        intro a
                        have hda := hf_disj none (some a) (by simp)
                        rw [h_W] at hda
                        exact Finset.subset_empty.mp fun m hm =>
                          False.elim ((Finset.disjoint_left.mp hda (hf_sub (some a) hm)) hm)
                      have hσ_ne1 : σ ≠ 1 := by
                        intro h1
                        apply hne_base
                        subst h1
                        refine Prod.ext rfl (funext fun x => ?_)
                        cases x with
                        | none => exact h_W
                        | some a => exact h_all_empty a
                      have hex_a : ∃ a : Fin k, σ (some a) ≠ some a := by
                        by_contra hall
                        push Not at hall
                        apply hσ_ne1
                        refine Equiv.ext fun x => ?_
                        cases x with
                        | none => exact hσ0
                        | some a => exact hall a
                      obtain ⟨a, ha_ne⟩ := hex_a
                      have hσa : ∃ b : Fin k, σ (some a) = some b ∧ a ≠ b := by
                        cases hs : σ (some a) with
                        | none =>
                            exact absurd (σ.injective (hs.trans hσ0.symm)) (by simp)
                        | some b =>
                            exact ⟨b, rfl, fun hab => ha_ne (hab ▸ hs)⟩
                      obtain ⟨b, hsb, hab⟩ := hσa
                      refine Finset.prod_eq_zero (Finset.mem_univ (some a)) ?_
                      simp only [Option.elim_some, hsb, h_all_empty a]
                      rw [(hslice_empty w i j).2.2 a b]
                      simp [hab]
                  · push Not at hf0
                    have hf_ne_emp : (f none).Nonempty := hf0.1
                    have hf_ssub : f none ⊂ S_sub := Finset.ssubset_iff_subset_ne.mpr ⟨hf_sub none, hf0.2⟩
                    have hf_lt : (f none).card < n_card := hWcard ▸ Finset.card_lt_card hf_ssub
                    obtain ⟨C_u, R_u, hCu, hRu, heq_u⟩ :=
                      ih (f none).card hf_lt (f none) rfl hf_ne_emp w hw_sp
                    let sc : F := - ((Equiv.Perm.sign σ : F) * ∏ a : Fin k,
                      match σ (some a) with
                      | some b => sliceMat (f (some a)) w (rIdx a) (cIdx b)
                      | none => 0)
                    refine ⟨sc • C_u, sc • R_u, fun j => Submodule.smul_mem _ _ (hCu j),
                      fun i => Submodule.smul_mem _ _ (hRu i), ?_⟩
                    intro i j hi hj
                    simp only [Matrix.smul_apply, smul_eq_mul, hp, ↓reduceIte]
                    rw [← mul_add, ← heq_u i j hi hj]
                    have hsplit_prod : (∏ x : Option (Fin k),
                        sliceMat (f x) w (Option.elim x i rIdx) (Option.elim (σ x) j cIdx)) =
                        sliceMat (f none) w i j * ∏ a : Fin k,
                          match σ (some a) with
                          | some b => sliceMat (f (some a)) w (rIdx a) (cIdx b)
                          | none => 0 := by
                      rw [prod_option_univ]
                      congr 1
                      · simp [hσ0]
                      · refine Finset.prod_congr rfl fun a _ => ?_
                        cases hs : σ (some a) with
                        | none => exact absurd (σ.injective (hs.trans hσ0.symm)) (by simp)
                        | some b => simp
                    rw [hsplit_prod]
                    dsimp only [sc]
                    ring
                · -- Case `σ none ≠ none`: pick `b₀` (`σ none = some b₀`) and `a₀` (`σ (some a₀) = none`).
                  have hb0_ex : ∃ b₀ : Fin k, σ none = some b₀ := by
                    cases hs : σ none with
                    | none => exact absurd hs hσ0
                    | some b₀ => exact ⟨b₀, rfl⟩
                  obtain ⟨b₀, hb₀⟩ := hb0_ex
                  have ha0_ex : ∃ a₀ : Fin k, σ (some a₀) = none := by
                    cases hs : σ.symm none with
                    | none =>
                        exfalso
                        have hσs := congrArg σ hs
                        simp at hσs
                        exact hσ0 hσs.symm
                    | some a₀ =>
                        have hσs := congrArg σ hs
                        exact ⟨a₀, by simpa using hσs.symm⟩
                  obtain ⟨a₀, ha₀⟩ := ha0_ex
                  by_cases hf_emp : f none = ∅ ∨ f (some a₀) = ∅
                  · refine ⟨0, 0, fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _, ?_⟩
                    intro i j hi hj
                    simp only [Matrix.zero_apply, add_zero, hp, ↓reduceIte]
                    symm
                    rw [neg_eq_zero, mul_eq_zero]
                    right
                    rcases hf_emp with h1 | h2
                    · refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
                      simp [hb₀, h1, (hslice_empty w i (cIdx b₀)).1 hi]
                    · refine Finset.prod_eq_zero (Finset.mem_univ (some a₀)) ?_
                      simp [ha₀, h2, (hslice_empty w (rIdx a₀) j).2.1 hj]
                  · push Not at hf_emp
                    have hsum_cards : (f none).card + (f (some a₀)).card ≤ S_sub.card := by
                      rw [← Finset.card_union_of_disjoint (hf_disj none (some a₀) (by simp))]
                      exact Finset.card_le_card (Finset.union_subset (hf_sub none) (hf_sub (some a₀)))
                    have hW_le_d : S_sub.card ≤ d := by
                      simpa using Finset.card_le_univ S_sub
                    by_cases hhalf : (f none).card ≤ S_sub.card / 2
                    · have hU_mem : f none ∈ smallSubsets := by
                        simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset,
                          Finset.subset_univ, true_and]
                        exact ⟨Finset.card_pos.mpr hf_emp.1, by omega⟩
                      have hcol_mem := hslice_col_mem (f none) hU_mem w b₀ (fun idx _ => hw_sp idx)
                      let restVal : J → F := fun j =>
                        - ((Equiv.Perm.sign σ : F) * ∏ x ∈ Finset.univ.erase none,
                          sliceMat (f x) w (match x with | some a => rIdx a | none => rIdx a₀)
                            (Option.elim (σ x) j cIdx))
                      let C_p : Matrix I J F := Matrix.vecMulVec ((sliceMat (f none) w).col (cIdx b₀)) restVal
                      refine ⟨C_p, 0, ?_, fun _ => Submodule.zero_mem _, ?_⟩
                      · intro j
                        have hcj : C_p.col j = restVal j • (sliceMat (f none) w).col (cIdx b₀) := by
                          ext i
                          simp only [C_p, Matrix.col_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
                          exact mul_comm _ _
                        rw [hcj]
                        exact Submodule.smul_mem _ _ hcol_mem
                      · intro i j _ _
                        simp only [Matrix.zero_apply, add_zero, hp, ↓reduceIte, C_p,
                          Matrix.vecMulVec_apply, Matrix.col_apply]
                        have hprod_split : (∏ x : Option (Fin k),
                            sliceMat (f x) w (Option.elim x i rIdx) (Option.elim (σ x) j cIdx)) =
                            sliceMat (f none) w i (cIdx b₀) * ∏ x ∈ Finset.univ.erase none,
                              sliceMat (f x) w (match x with | some a => rIdx a | none => rIdx a₀)
                                (Option.elim (σ x) j cIdx) := by
                          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ none)]
                          congr 1
                          · simp [hb₀]
                          · refine Finset.prod_congr rfl fun x hx => ?_
                            have hx0 : x ≠ none := (Finset.mem_erase.mp hx).1
                            cases x with
                            | none => exact absurd rfl hx0
                            | some a => rfl
                        rw [hprod_split]
                        dsimp only [restVal]
                        ring
                    · have hother_half : (f (some a₀)).card ≤ S_sub.card / 2 := by omega
                      have hU_mem : f (some a₀) ∈ smallSubsets := by
                        simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset,
                          Finset.subset_univ, true_and]
                        exact ⟨Finset.card_pos.mpr hf_emp.2, by omega⟩
                      have hrow_mem := hslice_row_mem (f (some a₀)) hU_mem w a₀ (fun idx _ => hw_sp idx)
                      let restVal : I → F := fun i =>
                        - ((Equiv.Perm.sign σ : F) * ∏ x ∈ Finset.univ.erase (some a₀),
                          sliceMat (f x) w (Option.elim x i rIdx)
                            (match σ x with | some b => cIdx b | none => cIdx b₀))
                      let R_p : Matrix I J F := Matrix.vecMulVec restVal ((sliceMat (f (some a₀)) w).row (rIdx a₀))
                      refine ⟨0, R_p, fun _ => Submodule.zero_mem _, ?_, ?_⟩
                      · intro i
                        have hri : R_p.row i = restVal i • (sliceMat (f (some a₀)) w).row (rIdx a₀) := by
                          ext j; simp [R_p, Matrix.vecMulVec_apply]
                        rw [hri]
                        exact Submodule.smul_mem _ _ hrow_mem
                      · intro i j _ _
                        simp only [Matrix.zero_apply, zero_add, hp, ↓reduceIte, R_p,
                          Matrix.vecMulVec_apply, Matrix.row_apply]
                        have hprod_split : (∏ x : Option (Fin k),
                            sliceMat (f x) w (Option.elim x i rIdx) (Option.elim (σ x) j cIdx)) =
                            sliceMat (f (some a₀)) w (rIdx a₀) j * ∏ x ∈ Finset.univ.erase (some a₀),
                              sliceMat (f x) w (Option.elim x i rIdx)
                                (match σ x with | some b => cIdx b | none => cIdx b₀) := by
                          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (some a₀))]
                          congr 1
                          · simp [ha₀]
                          · refine Finset.prod_congr rfl fun x hx => ?_
                            have hx0 : x ≠ some a₀ := (Finset.mem_erase.mp hx).1
                            cases hs : σ x with
                            | none => exact absurd (σ.injective (hs.trans ha₀.symm)) hx0
                            | some b => rfl
                        rw [hprod_split]
                        dsimp only [restVal]
                        ring
              · refine ⟨0, 0, fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _, ?_⟩
                intro i j _ _
                simp [hp]
            choose C_fn R_fn hC_fn hR_fn hCR_eq using hchoose
            refine ⟨∑ p ∈ partSet, C_fn p, ∑ p ∈ partSet, R_fn p, ?_, ?_, ?_⟩
            · intro j
              have hcol : (∑ p ∈ partSet, C_fn p).col j = ∑ p ∈ partSet, (C_fn p).col j := by
                ext i; simp [Matrix.sum_apply]
              rw [hcol]
              exact Submodule.sum_mem _ fun p _ => hC_fn p j
            · intro i
              have hrow : (∑ p ∈ partSet, R_fn p).row i = ∑ p ∈ partSet, (R_fn p).row i := by
                ext j; simp [Matrix.sum_apply]
              rw [hrow]
              exact Submodule.sum_mem _ fun p _ => hR_fn p i
            · intro i j hi hj
              have hsum_eq : (∑ p ∈ partSet, C_fn p) i j + (∑ p ∈ partSet, R_fn p) i j =
                  ∑ p ∈ partSet, (C_fn p i j + R_fn p i j) := by
                simp [Matrix.sum_apply, Finset.sum_add_distrib]
              rw [hsum_eq]
              have hterm_eq : ∑ p ∈ partSet, (C_fn p i j + R_fn p i j) =
                  - ∑ p ∈ partSet, (Equiv.Perm.sign p.1 : F) *
                    ∏ x : Option (Fin k),
                      sliceMat (p.2 x) w (Option.elim x i rIdx) (Option.elim (p.1 x) j cIdx) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun p hp => ?_
                exact (hCR_eq p i j hi hj).trans (by simp only [hp, ↓reduceIte])
              rw [hterm_eq]
              -- Relate `hcoeff_zero` to `(1, fBase)` + `partSet`.
              have hz := hcoeff_zero i j hi hj
              have hprod_rewrite : (∑ σ : Equiv.Perm (Option (Fin k)), (Equiv.Perm.sign σ : F) *
                  ∑ f : Option (Fin k) → Finset (Fin d),
                    (if (∑ x : Option (Fin k), subsetMono (f x)) = subsetMono S_sub then
                      ∏ x : Option (Fin k), sliceMat (f x) w (Option.elim x i rIdx) (Option.elim (σ x) j cIdx)
                    else 0)) =
                  ∑ p : Equiv.Perm (Option (Fin k)) × (Option (Fin k) → Finset (Fin d)),
                    (if (∑ x : Option (Fin k), subsetMono (p.2 x)) = subsetMono S_sub then
                      (Equiv.Perm.sign p.1 : F) *
                        ∏ x : Option (Fin k), sliceMat (p.2 x) w (Option.elim x i rIdx) (Option.elim (p.1 x) j cIdx)
                    else 0) := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun σ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun f _ => ?_
                split_ifs <;> simp
              rw [hprod_rewrite] at hz
              have hfilter : (∑ p : Equiv.Perm (Option (Fin k)) × (Option (Fin k) → Finset (Fin d)),
                  if (∑ x : Option (Fin k), subsetMono (p.2 x)) = subsetMono S_sub then
                    (Equiv.Perm.sign p.1 : F) *
                      ∏ x : Option (Fin k), sliceMat (p.2 x) w (Option.elim x i rIdx) (Option.elim (p.1 x) j cIdx)
                  else 0) =
                  sliceMat S_sub w i j + ∑ p ∈ partSet, (Equiv.Perm.sign p.1 : F) *
                    ∏ x : Option (Fin k), sliceMat (p.2 x) w (Option.elim x i rIdx) (Option.elim (p.1 x) j cIdx) := by
                rw [← Finset.sum_filter]
                have hbase_mem : ((1 : Equiv.Perm (Option (Fin k))), fBase) ∈ Finset.univ.filter
                    (fun p : Equiv.Perm (Option (Fin k)) × (Option (Fin k) → Finset (Fin d)) =>
                      (∑ x : Option (Fin k), subsetMono (p.2 x)) = subsetMono S_sub) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [sum_subsetMono_eq_iff]
                  refine ⟨fun x => by cases x <;> simp [fBase], fun x y hxy => ?_, ?_⟩
                  · cases x <;> cases y
                    · exact absurd rfl hxy
                    · simp [fBase]
                    · simp [fBase]
                    · simp [fBase]
                  · ext m
                    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
                    constructor
                    · rintro ⟨x, hx⟩
                      cases x with
                      | none => exact hx
                      | some _ => simp [fBase] at hx
                    · intro hm; exact ⟨none, hm⟩
                have hsplit_set : Finset.univ.filter
                    (fun p : Equiv.Perm (Option (Fin k)) × (Option (Fin k) → Finset (Fin d)) =>
                      (∑ x : Option (Fin k), subsetMono (p.2 x)) = subsetMono S_sub) =
                    insert ((1 : Equiv.Perm (Option (Fin k))), fBase) partSet := by
                  ext p
                  simp only [partSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro hp_eq
                    by_cases h1 : p = (1, fBase)
                    · exact Or.inl h1
                    · exact Or.inr ⟨hp_eq, h1⟩
                  · rintro (rfl | ⟨hp_eq, _⟩)
                    · exact (Finset.mem_filter.mp hbase_mem).2
                    · exact hp_eq
                have hnot_in : ((1 : Equiv.Perm (Option (Fin k))), fBase) ∉ partSet :=
                  fun h => (Finset.mem_filter.mp h).2.2 rfl
                rw [hsplit_set, Finset.sum_insert hnot_in]
                congr 1
                have hprod1 : ∏ x : Option (Fin k),
                    sliceMat (fBase x) w (Option.elim x i rIdx)
                      (Option.elim ((1 : Equiv.Perm (Option (Fin k))) x) j cIdx) =
                    sliceMat S_sub w i j := by
                  rw [prod_option_univ]
                  simp only [Equiv.Perm.one_apply, fBase, Option.elim_none, Option.elim_some]
                  have hrest : (∏ a : Fin k, sliceMat ∅ w (rIdx a) (cIdx a)) = 1 := by
                    refine Finset.prod_eq_one fun a _ => ?_
                    rw [(hslice_empty w i j).2.2 a a]
                    simp
                  rw [hrest, mul_one]
                dsimp only
                rw [hprod1]
                simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
              rw [hfilter] at hz
              exact eq_neg_of_add_eq_zero_left hz
      -- Now finish `egow_multilinear_rank_ceiling` for arbitrary `f ∈ span(range(e ↦ ψ (g ∘ e)))`!
      intro f hf
      have hf_decomp : ∃ (C_f R_f : Matrix I J F),
          (∀ j, C_f.col j ∈ ColSub) ∧
          (∀ i, R_f.row i ∈ RowSub) ∧
          (∀ i j, findIdx rIdx i = none → findIdx cIdx j = none →
            (M' f) i j = C_f i j + R_f i j) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨e, rfl⟩
          have he_eq : M' (ψ (fun j => g (e j))) = sliceMat Finset.univ (fun j => g (e j)) := by
            dsimp only [sliceMat, Φ']
            simp only [Finset.mem_univ, ↓reduceIte]
            rfl
          rw [he_eq]
          exact hdecomp d Finset.univ (by simp) (Finset.univ_nonempty) (fun j => g (e j))
            (fun j => Submodule.subset_span ⟨e j, rfl⟩)
        · refine ⟨0, 0, fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _, ?_⟩
          intro i j _ _
          simp
        · rintro x y _ _ ⟨Cx, Rx, hCx, hRx, hx⟩ ⟨Cy, Ry, hCy, hRy, hy⟩
          refine ⟨Cx + Cy, Rx + Ry, ?_, ?_, ?_⟩
          · intro j
            have hcol : (Cx + Cy).col j = Cx.col j + Cy.col j := by ext i; simp [Matrix.col_apply]
            rw [hcol]; exact Submodule.add_mem _ (hCx j) (hCy j)
          · intro i
            have hrow : (Rx + Ry).row i = Rx.row i + Ry.row i := by ext j; simp [Matrix.row_apply]
            rw [hrow]; exact Submodule.add_mem _ (hRx i) (hRy i)
          · intro i j hi hj
            simp only [map_add, Matrix.add_apply]
            rw [hx i j hi hj, hy i j hi hj]
            ring
        · rintro c x _ ⟨Cx, Rx, hCx, hRx, hx⟩
          refine ⟨c • Cx, c • Rx, ?_, ?_, ?_⟩
          · intro j
            have hcol : (c • Cx).col j = c • Cx.col j := by ext i; simp [Matrix.col_apply]
            rw [hcol]; exact Submodule.smul_mem _ c (hCx j)
          · intro i
            have hrow : (c • Rx).row i = c • Rx.row i := by ext j; simp [Matrix.row_apply]
            rw [hrow]; exact Submodule.smul_mem _ c (hRx i)
          · intro i j hi hj
            simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
            rw [hx i j hi hj]
            ring
      obtain ⟨C_f, R_f, hCf, hRf, hCR_f⟩ := hf_decomp
      have hM_split : M' f =
          maskRowSome rIdx (M' f) + maskRowNoneColSome rIdx cIdx (M' f) +
            maskBothNone rIdx cIdx C_f + maskBothNone rIdx cIdx R_f := by
        ext i j
        simp only [Matrix.add_apply, maskRowSome, maskRowNoneColSome, maskBothNone, Matrix.of_apply]
        cases hi : findIdx rIdx i <;> cases hj : findIdx cIdx j
        · simp [hCR_f i j hi hj]
        · simp
        · simp
        · simp
      let projRowNone : (I → F) →ₗ[F] (I → F) :=
        { toFun := fun v i => match findIdx rIdx i with | none => v i | some _ => 0
          map_add' := fun u v => by
            ext i
            dsimp
            cases findIdx rIdx i <;> simp
          map_smul' := fun c v => by
            ext i
            dsimp
            cases findIdx rIdx i <;> simp }
      let projColNone : (J → F) →ₗ[F] (J → F) :=
        { toFun := fun v j => match findIdx cIdx j with | none => v j | some _ => 0
          map_add' := fun u v => by
            ext j
            dsimp
            cases findIdx cIdx j <;> simp
          map_smul' := fun c v => by
            ext j
            dsimp
            cases findIdx cIdx j <;> simp }
      have hC_rank : (maskBothNone rIdx cIdx C_f).rank ≤ Module.finrank F ColSub := by
        have hcol : ∀ j : J, (maskBothNone rIdx cIdx C_f).col j ∈ ColSub.map projRowNone := by
          intro j
          cases hj : findIdx cIdx j with
          | some _ =>
              have h0 : (maskBothNone rIdx cIdx C_f).col j = 0 := by
                ext i; cases findIdx rIdx i <;> simp [maskBothNone, hj]
              rw [h0]; exact Submodule.zero_mem _
          | none =>
              refine Submodule.mem_map.mpr ⟨C_f.col j, hCf j, ?_⟩
              ext i; cases hi : findIdx rIdx i <;> simp [projRowNone, maskBothNone, hi, hj]
        exact (rank_le_finrank_of_col_mem _ _ hcol).trans (Submodule.finrank_map_le _ _)
      have hR_rank : (maskBothNone rIdx cIdx R_f).rank ≤ Module.finrank F RowSub := by
        have hrow : ∀ i : I, (maskBothNone rIdx cIdx R_f).row i ∈ RowSub.map projColNone := by
          intro i
          cases hi : findIdx rIdx i with
          | some _ =>
              have h0 : (maskBothNone rIdx cIdx R_f).row i = 0 := by
                ext j; cases findIdx cIdx j <;> simp [maskBothNone, hi]
              rw [h0]; exact Submodule.zero_mem _
          | none =>
              refine Submodule.mem_map.mpr ⟨R_f.row i, hRf i, ?_⟩
              ext j; cases hj : findIdx cIdx j <;> simp [projColNone, maskBothNone, hi, hj]
        exact (rank_le_finrank_of_row_mem _ _ hrow).trans (Submodule.finrank_map_le _ _)
      rw [← hM'_rank f, hM_split]
      have h1 := rank_add_le_univ (maskRowSome rIdx (M' f) + maskRowNoneColSome rIdx cIdx (M' f) +
        maskBothNone rIdx cIdx C_f) (maskBothNone rIdx cIdx R_f)
      have h2 := rank_add_le_univ (maskRowSome rIdx (M' f) + maskRowNoneColSome rIdx cIdx (M' f))
        (maskBothNone rIdx cIdx C_f)
      have h3 := rank_add_le_univ (maskRowSome rIdx (M' f)) (maskRowNoneColSome rIdx cIdx (M' f))
      have hr1 := (rank_maskRowSome_le rIdx (M' f)).trans hk_le_r
      have hr2 := (rank_maskRowNoneColSome_le rIdx cIdx (M' f)).trans hk_le_r
      have hr3 := hC_rank.trans (hCol_dim.trans (Nat.mul_le_mul_right _ hk_le_r))
      have hr4 := hR_rank.trans (hRow_dim.trans (Nat.mul_le_mul_right _ hk_le_r))
      calc (maskRowSome rIdx (M' f) + maskRowNoneColSome rIdx cIdx (M' f) +
              maskBothNone rIdx cIdx C_f + maskBothNone rIdx cIdx R_f).rank
          ≤ r + r + r * (∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s) +
              r * (∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s) := by omega
        _ = 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * m ^ s) := by ring

/-- **EGOW Matrix-Pencil Subspace Rank-Drop Lemma (`subspace_rank_drop`):**
If `A₀, X : Matrix I J F` satisfy `A₀.rank = k`, `Infinite F` or `k + 2 ≤ Fintype.card F`, and
`(A₀ + t • X).rank ≤ k` for all `t ∈ F`, then `X.rank ≤ 2 * k`. (Special case `d = 1` of
`egow_multilinear_rank_ceiling` applied to the 1-dimensional space `span {A₀, X}`? More directly:
applying `egow_multilinear_rank_ceiling` at `d = 1, m = 2` gives `2 * k` directly!) -/
theorem subspace_rank_drop {I J F : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Field F]
    {A₀ X : Matrix I J F} {k : Nat}
    (hX : ∀ t : F, (A₀ + t • X).rank ≤ k)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), k + 2 ≤ @Fintype.card F hFin) :
    X.rank ≤ 2 * k := by
  classical
  -- Note `d = 1` gives `d / 2 = 0`, so `Finset.Icc 1 0 = ∅` and `2 * k * (1 + 0) = 2 * k`!
  -- Wait: `hrank` needs `∀ c : F, ((c • X)...).rank ≤ k` or `∀ u : Fin 1 → Matrix ...`:
  -- Use `W = F` (`d = 1`, `m = 1`, `g 0 = 1`), no: `A₀` and `X` span a 2D subspace of matrices
  -- where EVERY matrix `c₁ • A₀ + c₂ • X` has rank `≤ k`!
  -- Actually `A₀ + t • X` gives `c₁ • A₀ + c₂ • X`: if `c₁ = 0`, `c₂ • X = (c₂ • X + A₀) - A₀`!
  -- Even simpler: prove from `S_grid` (`k + 2` scalars) using `schur_reduce_base` + `d = 1` grid vanishing!
  obtain ⟨S_grid, hS_card⟩ := exists_finset_card_of_infinite_or_le (k + 2) hF
  have hS_ne : S_grid.Nonempty := Finset.card_pos.mp (by omega)
  let r_max := ((Finset.range (k + 1)).filter fun s => ∃ t : F, (A₀ + t • X).rank = s)
  have hrm_ne : r_max.Nonempty :=
    ⟨(A₀ + (0 : F) • X).rank, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hX 0)), 0, rfl⟩⟩
  let r₀ := r_max.max' hrm_ne
  obtain ⟨hr₀_lt, t₀, ht₀⟩ := Finset.mem_filter.mp (Finset.max'_mem r_max hrm_ne)
  have hr₀_le : r₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀_lt)
  have hr₀_max : ∀ t : F, (A₀ + t • X).rank ≤ r₀ := fun t =>
    Finset.le_max' r_max _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hX t)), t, rfl⟩)
  let B := A₀ + t₀ • X
  have hB_rank : B.rank = r₀ := ht₀
  obtain ⟨rIdx, cIdx, hr_inj, hc_inj, hspan_r, hunit⟩ := exists_invertible_submatrix_of_rank_eq B
  have hB_base := schur_reduce_base B rIdx cIdx hr_inj hc_inj hspan_r hunit
  let conj : Matrix I J F → Matrix I J F :=
    fun M => schurScale B rIdx cIdx * schurLeft B rIdx cIdx * M * schurRight B rIdx cIdx
  have hconj_rank : ∀ M, (conj M).rank = M.rank :=
    fun M => schur_conj_rank_eq B rIdx cIdx hr_inj hunit M
  have hconj_add : ∀ M₁ M₂, conj (M₁ + M₂) = conj M₁ + conj M₂ := fun M₁ M₂ => by
    simp only [conj, Matrix.mul_add, Matrix.add_mul]
  have hconj_smul : ∀ (c : F) M, conj (c • M) = c • conj M := fun c M => by
    simp only [conj, Matrix.mul_smul, Matrix.smul_mul]
  let B' := conj B
  let X' := conj X
  have hB'_diag : ∀ a b : Fin B.rank, B' (rIdx a) (cIdx b) = if a = b then 1 else 0 := hB_base.1
  have hB'_row0 : ∀ i j, findIdx rIdx i = none → B' i j = 0 := hB_base.2.1
  have hB'_col0 : ∀ i j, findIdx cIdx j = none → B' i j = 0 := hB_base.2.2
  have hX'_zero : ∀ i j, findIdx rIdx i = none → findIdx cIdx j = none → X' i j = 0 := by
    intro i j hi hj
    let P_mat : Matrix (Option (Fin B.rank)) (Option (Fin B.rank)) (MvPolynomial (Fin 1) F) :=
      Matrix.of fun x y =>
        MvPolynomial.C (B' (Option.elim x i rIdx) (Option.elim y j cIdx)) +
          MvPolynomial.X 0 * MvPolynomial.C (X' (Option.elim x i rIdx) (Option.elim y j cIdx))
    have hP_zero : P_mat.det = 0 := by
      refine mvPoly_eq_zero_of_eval_zero_grid P_mat.det S_grid hS_ne ?_ ?_
      · intro m
        have hm : m = 0 := Subsingleton.elim m 0
        subst hm
        have hdeg := degreeOf_det_le_of_entry_le_one P_mat 0 fun x y => by
          refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
          · simp
          · refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
            simp
        rw [Fintype.card_option, Fintype.card_fin] at hdeg
        omega
      · intro t _
        have hev : P_mat.map (MvPolynomial.eval t) =
            (conj (B + t 0 • X)).submatrix
              (fun x => Option.elim x i rIdx) (fun y => Option.elim y j cIdx) := by
          ext x y
          simp [P_mat, hconj_add, hconj_smul, B', X']
        rw [RingHom.map_det]
        change (P_mat.map (MvPolynomial.eval t)).det = 0
        rw [hev]
        have hB_t : B + t 0 • X = A₀ + (t₀ + t 0) • X := by
          dsimp only [B]; rw [add_assoc, ← add_smul]
        have hrank_lt : (conj (B + t 0 • X)).rank < Fintype.card (Option (Fin B.rank)) := by
          rw [hconj_rank, hB_t, Fintype.card_option, Fintype.card_fin]
          exact Nat.lt_succ_of_le ((hr₀_max (t₀ + t 0)).trans hB_rank.symm.le)
        exact submatrix_det_eq_zero_of_rank_lt hrank_lt _ _
    have hcoeff1 := congrArg (fun p : MvPolynomial (Fin 1) F => p.coeff (Finsupp.single 0 1)) hP_zero
    rw [← Matrix.det_transpose, Matrix.det_apply', MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff1
    -- Extract the coefficient of `X₀^1` directly using `Option.elim x i rIdx`.
    have hsingle : ∀ (σ : Equiv.Perm (Option (Fin B.rank))),
        ((Equiv.Perm.sign σ : F) * (∏ x : Option (Fin B.rank), P_mat x (σ x)).coeff (Finsupp.single 0 1)) =
          if σ = 1 then X' i j else 0 := by
      intro σ
      let a_fn : Option (Fin B.rank) → Finset (Fin 1) → F := fun x U =>
        if U = ∅ then B' (Option.elim x i rIdx) (Option.elim (σ x) j cIdx)
        else X' (Option.elim x i rIdx) (Option.elim (σ x) j cIdx)
      have hP_eq : ∀ x, P_mat x (σ x) =
          ∑ U : Finset (Fin 1), MvPolynomial.monomial (subsetMono U) (a_fn x U) := by
        intro x
        have huniv1 : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by
          ext U
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          by_cases h0 : (0 : Fin 1) ∈ U
          · right; ext z; rw [Subsingleton.elim z 0]; simp [h0]
          · left; ext z; rw [Subsingleton.elim z 0]; simp [h0]
        rw [huniv1, Finset.sum_pair (by decide)]
        have hsub0 : subsetMono (∅ : Finset (Fin 1)) = 0 := subsetMono_empty
        have hsub1 : subsetMono (Finset.univ : Finset (Fin 1)) = Finsupp.single 0 1 :=
          Finsupp.ext fun z => by rw [Subsingleton.elim z 0]; simp [subsetMono_apply]
        simp only [a_fn, ↓reduceIte, P_mat, Matrix.of_apply, hsub0, hsub1, MvPolynomial.monomial_zero']
        have hne : (Finset.univ : Finset (Fin 1)) ≠ ∅ := by decide
        simp only [hne, ↓reduceIte]
        rw [mul_comm (MvPolynomial.X 0), MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
      simp_rw [hP_eq]
      have hsub1 : Finsupp.single (0 : Fin 1) 1 = subsetMono (Finset.univ : Finset (Fin 1)) :=
        Finsupp.ext fun z => by rw [Subsingleton.elim z 0]; simp [subsetMono_apply]
      rw [hsub1, coeff_subsetMono_prod_sum a_fn Finset.univ]
      by_cases hσ1 : σ = 1
      · subst hσ1
        simp only [Equiv.Perm.sign_one, ↓reduceIte]
        let f₀ : Option (Fin B.rank) → Finset (Fin 1) := fun x => Option.elim x Finset.univ (fun _ => ∅)
        rw [Finset.sum_eq_single f₀]
        · have hf0_part : (∑ x : Option (Fin B.rank), subsetMono (f₀ x)) = subsetMono Finset.univ := by
            rw [sum_subsetMono_eq_iff]
            refine ⟨fun x => by cases x <;> simp [f₀], fun x y hxy => by
              cases x <;> cases y <;> simp_all [f₀], ?_⟩
            ext z
            rw [Subsingleton.elim z 0]
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · intro _; trivial
            · intro _; exact ⟨none, by simp [f₀]⟩
          simp only [hf0_part, ↓reduceIte]
          rw [prod_option_univ]
          have hrest : (∏ a : Fin B.rank, a_fn (some a) (f₀ (some a))) = 1 := by
            refine Finset.prod_eq_one fun a _ => ?_
            simp only [f₀, Option.elim_some, a_fn, ↓reduceIte, Equiv.Perm.one_apply]
            rw [hB'_diag a a]
            simp
          rw [hrest, mul_one]
          simp [a_fn, f₀]
        · intro f _ hf_ne
          split_ifs with hp
          · obtain ⟨_, hdisj, hunion⟩ := (sum_subsetMono_eq_iff f Finset.univ).mp hp
            have hmem0 : (0 : Fin 1) ∈ Finset.univ := Finset.mem_univ 0
            rw [← hunion, Finset.mem_biUnion] at hmem0
            obtain ⟨x₀, _, hx₀⟩ := hmem0
            have hfx₀ : f x₀ = Finset.univ := by
              ext z; rw [Subsingleton.elim z 0]; simp [hx₀]
            have hother : ∀ y, y ≠ x₀ → f y = ∅ := by
              intro y hy
              exact Finset.subset_empty.mp fun z hz =>
                False.elim ((Finset.disjoint_left.mp (hdisj y x₀ hy) hz) (hfx₀ ▸ Finset.mem_univ z))
            cases x₀ with
            | none =>
                exfalso
                apply hf_ne
                ext y
                cases y with
                | none => simp [f₀, hfx₀]
                | some a => simp [f₀, hother (some a) (by simp)]
            | some a =>
                have hfn : f none = ∅ := hother none (by simp)
                refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
                simp only [a_fn, hfn, ↓reduceIte, Equiv.Perm.one_apply, Option.elim_none]
                exact hB'_row0 i j hi
          · rfl
        · intro hm; exact absurd (Finset.mem_univ f₀) hm
      · simp only [hσ1, ↓reduceIte]
        rw [mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun f _ => ?_
        split_ifs with hp
        · obtain ⟨_, hdisj, hunion⟩ := (sum_subsetMono_eq_iff f Finset.univ).mp hp
          have hmem0 : (0 : Fin 1) ∈ Finset.univ := Finset.mem_univ 0
          rw [← hunion, Finset.mem_biUnion] at hmem0
          obtain ⟨x₀, _, hx₀⟩ := hmem0
          have hfx₀ : f x₀ = Finset.univ := by
            ext z; rw [Subsingleton.elim z 0]; simp [hx₀]
          have hother : ∀ y, y ≠ x₀ → f y = ∅ := fun y hy =>
            Finset.subset_empty.mp fun z hz =>
              False.elim ((Finset.disjoint_left.mp (hdisj y x₀ hy) hz) (hfx₀ ▸ Finset.mem_univ z))
          by_cases hσ0 : σ none = none
          · have hex_a : ∃ a : Fin B.rank, σ (some a) ≠ some a := by
              by_contra hall
              push Not at hall
              apply hσ1
              refine Equiv.ext fun y => ?_
              cases y with
              | none => exact hσ0
              | some a => exact hall a
            obtain ⟨a, ha_ne⟩ := hex_a
            have hσa : ∃ b : Fin B.rank, σ (some a) = some b ∧ a ≠ b := by
              cases hs : σ (some a) with
              | none => exact absurd (σ.injective (hs.trans hσ0.symm)) (by simp)
              | some b => exact ⟨b, rfl, fun hab => ha_ne (hab ▸ hs)⟩
            obtain ⟨b, hsb, hab⟩ := hσa
            by_cases hx0 : x₀ = none
            · have hfa : f (some a) = ∅ := hother (some a) (by simp [hx0])
              refine Finset.prod_eq_zero (Finset.mem_univ (some a)) ?_
              simp only [a_fn, hfa, ↓reduceIte, Option.elim_some, hsb]
              rw [hB'_diag a b]
              simp [hab]
            · have hfn : f none = ∅ := hother none (Ne.symm hx0)
              refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
              simp only [a_fn, hfn, ↓reduceIte, Option.elim_none, hσ0]
              exact hB'_row0 i j hi
          · obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin B.rank, σ none = some b₀ := by
              cases hs : σ none with
              | none => exact absurd hs hσ0
              | some b₀ => exact ⟨b₀, rfl⟩
            obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin B.rank, σ (some a₀) = none := by
              cases hs : σ.symm none with
              | none =>
                  exfalso
                  have hσs := congrArg σ hs
                  simp at hσs
                  exact hσ0 hσs.symm
              | some a₀ =>
                  have hσs := congrArg σ hs
                  exact ⟨a₀, by simpa using hσs.symm⟩
            by_cases hx0 : x₀ = none
            · have hfa0 : f (some a₀) = ∅ := hother (some a₀) (by simp [hx0])
              refine Finset.prod_eq_zero (Finset.mem_univ (some a₀)) ?_
              simp only [a_fn, hfa0, ↓reduceIte, Option.elim_some, ha₀, Option.elim_none]
              exact hB'_col0 (rIdx a₀) j hj
            · have hfn : f none = ∅ := hother none (Ne.symm hx0)
              refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
              simp only [a_fn, hfn, ↓reduceIte, Option.elim_none, hb₀, Option.elim_some]
              exact hB'_row0 i (cIdx b₀) hi
        · rfl
    have hcast : ∀ σ : Equiv.Perm (Option (Fin B.rank)),
        ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 1) F) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := fun σ =>
      (map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin 1) F) (Equiv.Perm.sign σ : ℤ)).symm
    simp_rw [Matrix.transpose_apply, hcast, MvPolynomial.coeff_C_mul, hsingle] at hcoeff1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff1
    exact hcoeff1
  -- Decompose `X'` into `maskRowSome rIdx X' + maskRowNoneColSome rIdx cIdx X'`
  have hX'_split : X' = maskRowSome rIdx X' + maskRowNoneColSome rIdx cIdx X' := by
    ext i j
    simp only [Matrix.add_apply, maskRowSome, maskRowNoneColSome, Matrix.of_apply]
    cases hi : findIdx rIdx i <;> cases hj : findIdx cIdx j
    · simp [hX'_zero i j hi hj]
    · simp
    · simp
    · simp
  rw [← hconj_rank X, show conj X = X' from rfl, hX'_split]
  have h1 := rank_add_le_univ (maskRowSome rIdx X') (maskRowNoneColSome rIdx cIdx X')
  have h2 := (rank_maskRowSome_le rIdx X').trans (hB_rank ▸ hr₀_le)
  have h3 := (rank_maskRowNoneColSome_le rIdx cIdx X').trans (hB_rank ▸ hr₀_le)
  omega

/-- **EGOW `d`-Tensor Rank Ceiling (`egow_tensor_rank_ceiling`):**
For any linear matrix-rank measure `M` on `TensorSpace F d n` whose rank on every rank-1 tensor is
at most `r` (with `Infinite F` or `r + 2 ≤ Fintype.card F`), every `T : TensorSpace F d n` satisfies
`M.rank T ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)`. -/
theorem egow_tensor_rank_ceiling {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {d n r : Nat}
    (M : LinearRankMeasure F (TensorSpace F d n) I J)
    (hrank : ∀ v : Fin d → (Fin n → F), M.rank (rankOneTensor v) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin)
    (T : TensorSpace F d n) :
    M.rank T ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s) := by
  let hdec : DecidableEq F := Classical.decEq F
  have hmem : T ∈ Submodule.span F
      (Set.range fun e : Fin d → Fin n => (rankOneMultilinear d n) (fun j => basisVec (e j))) := by
    rw [eq_sum_basisTensor T]
    refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨idx, (@basisTensor_eq_rankOneTensor F _ hdec d n idx).symm⟩
  exact @egow_multilinear_rank_ceiling F (Fin n → F) (TensorSpace F d n) I J
    _ _ _ _ _ _ _ _ _ d n r (rankOneMultilinear d n) M basisVec hrank hF T hmem

/-- **EGOW `3`-Tensor Rank Ceiling (`egow_3tensor_rank_ceiling`):**
Every linear matrix-rank measure `M` on `n × n × n` 3-tensors (`TensorSpace F 3 n`) with rank at
most `r` on rank-1 3-tensors satisfies `M.rank T ≤ (6 * n + 2) * r` (`O(n · r)`). -/
theorem egow_3tensor_rank_ceiling {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {n r : Nat}
    (M : LinearRankMeasure F (TensorSpace F 3 n) I J)
    (hrank : ∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ r)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin)
    (T : TensorSpace F 3 n) :
    M.rank T ≤ (6 * n + 2) * r := by
  have h := egow_tensor_rank_ceiling M hrank hF T
  have hsum : ∑ s ∈ Finset.Icc 1 (3 / 2), Nat.choose 3 s * n ^ s = 3 * n := by
    have hIcc : Finset.Icc 1 (3 / 2) = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    norm_num
  rw [hsum] at h
  linarith

/-- **Universal Symbolic-Rank EGOW `d`-Tensor Ceiling (Arbitrary Field `F` via `AlgebraicClosure F`):**
Over **any** field `F` (including `F₂` and arbitrary small finite fields), if a linear matrix-rank
measure `M : LinearRankMeasure F (TensorSpace F d n) I J` has rank at most `r` on all rank-1
`d`-tensors over the infinite extension `AlgebraicClosure F`, then every `T : TensorSpace F d n`
satisfies `M.rank T ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s)`. -/
theorem egow_tensor_rank_ceiling_symbolic {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {d n r : Nat}
    (M : LinearRankMeasure F (TensorSpace F d n) I J)
    (hrank_alg : ∀ v : Fin d → (Fin n → AlgebraicClosure F),
      (∑ idx : Fin d → Fin n,
        (rankOneTensor v idx) • (M.mat (basisTensor idx)).map (algebraMap F (AlgebraicClosure F))).rank ≤ r)
    (T : TensorSpace F d n) :
    M.rank T ≤ 2 * r * (1 + ∑ s ∈ Finset.Icc 1 (d / 2), Nat.choose d s * n ^ s) := by
  let K := AlgebraicClosure F
  let M_K : LinearRankMeasure K (TensorSpace K d n) I J :=
    { mat :=
        { toFun := fun T_K => ∑ idx : Fin d → Fin n,
            T_K idx • (M.mat (basisTensor idx)).map (algebraMap F K)
          map_add' := fun X Y => by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c X => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] } }
  have hbound := egow_tensor_rank_ceiling M_K hrank_alg (Or.inl inferInstance)
    (fun idx => algebraMap F K (T idx))
  have hmap_sum : ∀ (s : Finset (Fin d → Fin n)) (u : (Fin d → Fin n) → Matrix I J F),
      (∑ idx ∈ s, u idx).map (algebraMap F K) = ∑ idx ∈ s, (u idx).map (algebraMap F K) := by
    intro s u
    ext i j
    simp [Matrix.sum_apply]
  have hmap_eq : M_K.mat (fun idx => algebraMap F K (T idx)) = (M.mat T).map (algebraMap F K) := by
    change (∑ idx : Fin d → Fin n,
      (algebraMap F K (T idx)) • (M.mat (basisTensor idx)).map (algebraMap F K)) =
      (M.mat T).map (algebraMap F K)
    conv_rhs => rw [eq_sum_basisTensor T, map_sum]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    ext i j
    simp [map_smul]
  have hrank_eq : M.rank T = M_K.rank (fun idx => algebraMap F K (T idx)) := by
    unfold LinearRankMeasure.rank
    rw [hmap_eq, rank_map_fieldHom]
  rw [hrank_eq]
  exact hbound

end PNP.EGOWSubadditiveRankMeasureCore

