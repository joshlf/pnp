/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CJZ18TensorDegenerationAndDeborderingCore
import PNP.PartialDerivMatrixRankBounds
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.KoszulFlatteningTensorCore
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# CJZ '18 Section 4: Generalized Flattening Multiplicativity, Koszul Instantiation, & `𝔽₂` Gap

This module formalizes Section 4 (Lemma 19 and Proposition 20, strictly excluding Pieri/Schur
Young flattenings in Proposition 21 and Section 5) of:

- Matthias Christandl, Asger Kjærulff Jensen, and Jeroen Zuiddam, *Tensor rank is not
  multiplicative under the tensor product*, *Linear Algebra and its Applications* 543 (2018),
  pp. 125–139, `https://doi.org/10.1016/j.laa.2017.12.020` (Gold-OA preprint `arXiv:1705.09379v4`,
  `https://doi.org/10.48550/arXiv.1705.09379`).

## Main Results

1. **Exact Kronecker-Product Matrix Rank Multiplicativity (`kroneckerMat_rank_eq`):**
   Upgrades `PNP.PartialDerivMatrixRankBounds.kroneckerMat_rank_le` to exact equality
   `(kroneckerMat A B).rank = A.rank * B.rank` over every field `F`, via the mixed-product
   identity and invertible minor extraction (`exists_invertible_submatrix_of_rank_eq`).
2. **Generalized Flattenings & Simple-Tensor Max Rank (`GenFlattening`, `outerGenFlattening`):**
   Represents any `F`-linear generalized flattening `L : TensorD F k ι →ₗ[F] Matrix U V F` via its
   coordinate kernel `GenFlattening F k ι U V`, applied cleanly over arbitrary ring extensions
   `φ : F →+* R`. Defines both the pointwise `F`-simple max rank `pointwiseSimpleMaxRank` and the
   geometric (`RatFunc F`) simple max rank `geomSimpleMaxRank`, proving exact multiplicativity of
   both under `outerGenFlattening` over every field `F`, and proving
   `geomSimpleMaxRank f = pointwiseSimpleMaxRank f` whenever `[Infinite F]` by clearing denominators
   and evaluating a single nonzero univariate minor determinant.
3. **CJZ '18 Lemma 19 & Proposition 20 (Arbitrary Order `k` & 3-Tensor Specializations):**
   - `cjz18_lem_19_geom` (characteristic-free over **every** field `F`, including finite fields):
     `(applyGenFlattening (RingHom.id F) f t).rank ≤ borderRankD t * geomSimpleMaxRank f`, together
     with the real quotient form `geomFlatteningBound f t ≤ borderRankD t`.
   - `cjz18_lem_19_pointwise` (over any `[Infinite F]`): identical bound with
     `pointwiseSimpleMaxRank f` and `pointwiseFlatteningBound f t`.
   - `cjz18_lem_19_exact_rank` (over **every** field `F`): exact tensor rank satisfies the
     pointwise bound `rank(f(t)) ≤ orderDTensorRank t * pointwiseSimpleMaxRank f`.
   - `cjz18_prop_20_geom` & `cjz18_prop_20_pointwise`: exact multiplicativity of the generalized
     flattening border-rank lower bound under `outerTensorD`, plus 3-tensor specializations bridged
     to `KoszulFlatteningTensorCore.curveBorderRank` and the generalized-flattening barrier
     corollary (`cjz18_generalized_flattening_barrier`).
4. **Live `KoszulFlatteningTensorCore.koszulFlattening` Instantiation (`koszulGenFlattening`):**
   Realizes `KoszulFlatteningTensorCore.koszulFlattening` as a concrete `GenFlattening`, proves
   both its pointwise and geometric simple-tensor max ranks equal `Nat.choose (m - 1) p` over
   every field `F` (`1 ≤ m, 1 ≤ b, 1 ≤ c`), and derives the multiplicative Koszul border-rank
   lower bound on outer products of 3-tensors (`cjz18_prop_20_koszul`).
5. **Explicit `𝔽₂` (`ZMod 2`) Finite-Field Separation (`gf2CounterexampleFlattening`):**
   Constructs an explicit linear flattening on `(ZMod 2)^2 ⊗ (ZMod 2)^2 ⊗ (ZMod 2)^2 → M_{3×3}`
   for which `pointwiseSimpleMaxRank = 2 < 3 = geomSimpleMaxRank`, demonstrating why the
   unqualified `F`-pointwise denominator in Lemma 19 requires `[Infinite F]` (or passing to
   `geomSimpleMaxRank` over `RatFunc F` on finite fields).
-/

namespace PNP.CJZ18GeneralizedFlatteningMultiplicativity

open scoped BigOperators
open Matrix
open PNP.AFTExplicitOrderThreeTensorRank
open PNP.HK71BilinearTensorRankCore
open PNP.PartialDerivMatrixRankBounds
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.KoszulFlatteningTensorCore
open PNP.CJZ18TensorDegenerationAndDeborderingCore

/-! ## Section 1: Exact Kronecker-Product Matrix Rank Multiplicativity -/

/-- Mixed-product identity for `kroneckerMat`:
`kroneckerMat A₁ B₁ * kroneckerMat A₂ B₂ = kroneckerMat (A₁ * A₂) (B₁ * B₂)`. -/
theorem kroneckerMat_mul_kroneckerMat {α₁ α₂ β₁ β₂ γ₁ γ₂ F : Type}
    [Fintype β₁] [Fintype β₂] [CommSemiring F]
    (A₁ : Matrix α₁ β₁ F) (B₁ : Matrix α₂ β₂ F)
    (A₂ : Matrix β₁ γ₁ F) (B₂ : Matrix β₂ γ₂ F) :
    kroneckerMat A₁ B₁ * kroneckerMat A₂ B₂ = kroneckerMat (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  simp only [Matrix.mul_apply, kroneckerMat, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  ring

/-- Kronecker product of identity matrices is the identity matrix. -/
theorem kroneckerMat_one {α β F : Type} [DecidableEq α] [DecidableEq β] [Semiring F] :
    kroneckerMat (1 : Matrix α α F) (1 : Matrix β β F) = 1 := by
  ext p q
  simp only [kroneckerMat, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-- Submatrix extraction commutes with `kroneckerMat`. -/
theorem kroneckerMat_submatrix {α₁ α₂ β₁ β₂ α₁' α₂' β₁' β₂' F : Type} [Mul F]
    (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F)
    (rA : α₁' → α₁) (rB : α₂' → α₂) (cA : β₁' → β₁) (cB : β₂' → β₂) :
    (kroneckerMat A B).submatrix (fun p => (rA p.1, rB p.2)) (fun q => (cA q.1, cB q.2)) =
      kroneckerMat (A.submatrix rA cA) (B.submatrix rB cB) := by
  ext p q
  rfl

/-- Mapping entries by a ring homomorphism commutes with `kroneckerMat`. -/
theorem kroneckerMat_map {α₁ α₂ β₁ β₂ F R : Type} [Semiring F] [Semiring R]
    (φ : F →+* R) (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F) :
    (kroneckerMat A B).map φ = kroneckerMat (A.map φ) (B.map φ) := by
  ext p q
  simp [kroneckerMat, map_mul]

/-- **Exact Kronecker-Product Matrix Rank Multiplicativity (Characteristic-Free):**
Over **every** field `F`, `(kroneckerMat A B).rank = A.rank * B.rank`. -/
theorem kroneckerMat_rank_eq {α₁ α₂ β₁ β₂ F : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂] [Field F]
    (A : Matrix α₁ β₁ F) (B : Matrix α₂ β₂ F) :
    (kroneckerMat A B).rank = A.rank * B.rank := by
  apply le_antisymm (kroneckerMat_rank_le A B)
  obtain ⟨rA, cA, _, _, _, hunitA⟩ := exists_invertible_submatrix_of_rank_eq A
  obtain ⟨rB, cB, _, _, _, hunitB⟩ := exists_invertible_submatrix_of_rank_eq B
  let A' : Matrix (Fin A.rank) (Fin A.rank) F := A.submatrix rA cA
  let B' : Matrix (Fin B.rank) (Fin B.rank) F := B.submatrix rB cB
  have hmul : kroneckerMat A' B' * kroneckerMat A'⁻¹ B'⁻¹ = 1 := by
    rw [kroneckerMat_mul_kroneckerMat, Matrix.mul_nonsing_inv A' hunitA,
      Matrix.mul_nonsing_inv B' hunitB, kroneckerMat_one]
  have hdet_ne : (kroneckerMat A' B').det ≠ 0 := by
    intro hdet
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hfull : (kroneckerMat A' B').rank = A.rank * B.rank := by
    have h := Matrix.rank_of_det_ne_zero hdet_ne
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  have hsub : kroneckerMat A' B' =
      (kroneckerMat A B).submatrix
        (fun p : Fin A.rank × Fin B.rank => (rA p.1, rB p.2))
        (fun q : Fin A.rank × Fin B.rank => (cA q.1, cB q.2)) :=
    (kroneckerMat_submatrix A B rA rB cA cB).symm
  calc A.rank * B.rank
      = (kroneckerMat A' B').rank := hfull.symm
    _ = ((kroneckerMat A B).submatrix
          (fun p : Fin A.rank × Fin B.rank => (rA p.1, rB p.2))
          (fun q : Fin A.rank × Fin B.rank => (cA q.1, cB q.2))).rank := by rw [hsub]
    _ ≤ (kroneckerMat A B).rank := Matrix.rank_submatrix_le _ _ _

/-- Matrix rank of a finite sum of matrices is bounded by the sum of their ranks. -/
theorem rank_finset_sum_le {ι U V F : Type*} [Fintype V] [Field F]
    (s : Finset ι) (M : ι → Matrix U V F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (rank_add_le_univ _ _).trans (Nat.add_le_add_left ih _)

/-! ## Section 2: Generalized Flattenings & Simple Tensors -/

/-- Coordinate-kernel representation of an `F`-linear **generalized flattening**
`L : TensorD F k ι →ₗ[F] Matrix U V F`: for each basis multi-index `x : ∀ j, ι j`, `f x` is the
image matrix `L(e_x) : Matrix U V F`. This representation applies uniformly over any ring
extension `φ : F →+* R`. -/
abbrev GenFlattening (F : Type) (k : Nat) (ι : Fin k → Type) (U V : Type) : Type :=
  (∀ j : Fin k, ι j) → Matrix U V F

/-- Evaluate a generalized flattening `f : GenFlattening F k ι U V` over a scalar extension
`φ : F →+* R` on a tensor `t : TensorD R k ι`. -/
def applyGenFlattening {F R : Type} [CommSemiring F] [CommSemiring R]
    {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type}
    (φ : F →+* R) (f : GenFlattening F k ι U V) (t : TensorD R k ι) : Matrix U V R :=
  Matrix.of fun u v => ∑ x : ∀ j, ι j, φ (f x u v) * t x

/-- Applying a generalized flattening to the zero tensor produces the zero matrix. -/
@[simp] theorem applyGenFlattening_zero {F R : Type} [CommSemiring F] [CommSemiring R]
    {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type}
    (φ : F →+* R) (f : GenFlattening F k ι U V) :
    applyGenFlattening φ f (0 : TensorD R k ι) = 0 := by
  ext u v; simp [applyGenFlattening]

/-- Applying a generalized flattening is additive in the tensor argument. -/
theorem applyGenFlattening_add {F R : Type} [CommSemiring F] [CommSemiring R]
    {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type}
    (φ : F →+* R) (f : GenFlattening F k ι U V) (t₁ t₂ : TensorD R k ι) :
    applyGenFlattening φ f (t₁ + t₂) =
      applyGenFlattening φ f t₁ + applyGenFlattening φ f t₂ := by
  ext u v
  simp only [applyGenFlattening, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Applying a generalized flattening commutes with scalar multiplication. -/
theorem applyGenFlattening_smul {F R : Type} [CommSemiring F] [CommSemiring R]
    {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type}
    (φ : F →+* R) (f : GenFlattening F k ι U V) (c : R) (t : TensorD R k ι) :
    applyGenFlattening φ f (c • t) = c • applyGenFlattening φ f t := by
  ext u v
  simp only [applyGenFlattening, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Applying a generalized flattening distributes over finite sums of tensors. -/
theorem applyGenFlattening_finset_sum {F R : Type} [CommSemiring F] [CommSemiring R]
    {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type} {α : Type*}
    (φ : F →+* R) (f : GenFlattening F k ι U V) (s : Finset α) (ts : α → TensorD R k ι) :
    applyGenFlattening φ f (∑ a ∈ s, ts a) = ∑ a ∈ s, applyGenFlattening φ f (ts a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, applyGenFlattening_add, ih]

/-- Base change: mapping the output matrix of `applyGenFlattening` along `ψ : R →+* S` agrees
with applying `f` along `ψ.comp φ` to `mapTensorD ψ t`. -/
theorem map_applyGenFlattening {F R S : Type} [CommSemiring F] [CommSemiring R] [CommSemiring S]
    {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type}
    (φ : F →+* R) (ψ : R →+* S) (f : GenFlattening F k ι U V) (t : TensorD R k ι) :
    (applyGenFlattening φ f t).map ψ = applyGenFlattening (ψ.comp φ) f (mapTensorD ψ t) := by
  ext u v
  simp [applyGenFlattening, mapTensorD, map_sum, map_mul]

/-- Every `F`-linear map `L : TensorD F k ι →ₗ[F] Matrix U V F` is represented canonically by its
coordinate kernel `ofLinearMap L : GenFlattening F k ι U V`. -/
def ofLinearMap {F : Type} [CommSemiring F] {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)]
    [∀ j, DecidableEq (ι j)] {U V : Type}
    (L : TensorD F k ι →ₗ[F] Matrix U V F) : GenFlattening F k ι U V :=
  fun x => L (fun y => if y = x then 1 else 0)

/-- Applying `ofLinearMap L` recovers `L t` identically for every tensor `t : TensorD F k ι`. -/
theorem applyGenFlattening_ofLinearMap {F : Type} [CommSemiring F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {U V : Type}
    (L : TensorD F k ι →ₗ[F] Matrix U V F) (t : TensorD F k ι) :
    applyGenFlattening (RingHom.id F) (ofLinearMap L) t = L t := by
  have ht : t = ∑ x : ∀ j, ι j, t x • (fun y : ∀ j, ι j => if y = x then (1 : F) else 0) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Ne.symm hxy]
    · intro h; exact absurd (Finset.mem_univ y) h
  conv_rhs => rw [ht]
  rw [map_sum]
  ext u v
  simp only [applyGenFlattening, Matrix.of_apply, RingHom.id_apply, ofLinearMap, Matrix.sum_apply,
    map_smul, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Package `applyGenFlattening (RingHom.id F) f` as an `F`-linear map
`TensorD F k ι →ₗ[F] Matrix U V F`. -/
def toLinearMap {F : Type} [CommSemiring F] {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)]
    {U V : Type} (f : GenFlattening F k ι U V) : TensorD F k ι →ₗ[F] Matrix U V F where
  toFun := applyGenFlattening (RingHom.id F) f
  map_add' := applyGenFlattening_add (RingHom.id F) f
  map_smul' := fun c t => applyGenFlattening_smul (RingHom.id F) f c t

/-- Package `applyGenFlattening (RingHom.id F) f` as an
`EGOWSubadditiveRankMeasureCore.LinearRankMeasure`. -/
def toLinearRankMeasure {F : Type} [Field F] {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)]
    {U V : Type} [Fintype U] [Fintype V] (f : GenFlattening F k ι U V) :
    LinearRankMeasure F (TensorD F k ι) U V where
  mat := toLinearMap f

/-- A **simple (rank-`≤ 1`) order-`k` tensor** `v_0 ⊗ ⋯ ⊗ v_{k-1}` formed from mode vectors
`v : ∀ j : Fin k, ι j → R`. -/
def simpleTensorD {R : Type} [CommSemiring R] {k : Nat} {ι : Fin k → Type}
    (v : ∀ j : Fin k, ι j → R) : TensorD R k ι :=
  fun x => ∏ j : Fin k, v j (x j)

/-- Mapping a simple tensor along a ring homomorphism maps each mode vector coordinatewise. -/
theorem mapTensorD_simpleTensorD {R S : Type} [CommSemiring R] [CommSemiring S]
    {k : Nat} {ι : Fin k → Type} (φ : R →+* S) (v : ∀ j : Fin k, ι j → R) :
    mapTensorD φ (simpleTensorD v) = simpleTensorD (fun j a => φ (v j a)) := by
  funext x
  simp [mapTensorD, simpleTensorD, map_prod]

/-- Concatenate mode-vector tuples for `outerTensorD` of simple tensors. -/
def appendVec {R : Type} {k ℓ : Nat} {ι : Fin k → Type} {κ : Fin ℓ → Type}
    (v₁ : ∀ i : Fin k, ι i → R) (v₂ : ∀ j : Fin ℓ, κ j → R) :
    ∀ m : Fin (k + ℓ), Fin.append ι κ m → R :=
  Fin.addCases (motive := fun m => Fin.append ι κ m → R)
    (fun i a => v₁ i (cast (Fin.append_left ι κ i) a))
    (fun j b => v₂ j (cast (Fin.append_right ι κ j) b))

/-- Left prefix of a mode-vector tuple on `Fin.append ι κ`. -/
def splitLeftVec {R : Type} {k ℓ : Nat} {ι : Fin k → Type} {κ : Fin ℓ → Type}
    (v : ∀ m : Fin (k + ℓ), Fin.append ι κ m → R) : ∀ i : Fin k, ι i → R :=
  fun i a => v (Fin.castAdd ℓ i) (cast (Fin.append_left ι κ i).symm a)

/-- Right suffix of a mode-vector tuple on `Fin.append ι κ`. -/
def splitRightVec {R : Type} {k ℓ : Nat} {ι : Fin k → Type} {κ : Fin ℓ → Type}
    (v : ∀ m : Fin (k + ℓ), Fin.append ι κ m → R) : ∀ j : Fin ℓ, κ j → R :=
  fun j b => v (Fin.natAdd k j) (cast (Fin.append_right ι κ j).symm b)

/-- Outer product of simple tensors is a simple tensor:
`outerTensorD (simpleTensorD v₁) (simpleTensorD v₂) = simpleTensorD (appendVec v₁ v₂)`. -/
theorem outerTensorD_simpleTensorD {R : Type} [CommSemiring R]
    {k ℓ : Nat} {ι : Fin k → Type} {κ : Fin ℓ → Type}
    (v₁ : ∀ i : Fin k, ι i → R) (v₂ : ∀ j : Fin ℓ, κ j → R) :
    outerTensorD (simpleTensorD v₁) (simpleTensorD v₂) = simpleTensorD (appendVec v₁ v₂) := by
  funext x
  simp only [outerTensorD, simpleTensorD, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [appendVec, splitLeft]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [appendVec, splitRight]

/-- Every simple tensor on `Fin.append ι κ` splits as an outer product of simple tensors. -/
theorem simpleTensorD_eq_outerTensorD_split {R : Type} [CommSemiring R]
    {k ℓ : Nat} {ι : Fin k → Type} {κ : Fin ℓ → Type}
    (v : ∀ m : Fin (k + ℓ), Fin.append ι κ m → R) :
    simpleTensorD v = outerTensorD (simpleTensorD (splitLeftVec v))
      (simpleTensorD (splitRightVec v)) := by
  funext x
  simp only [outerTensorD, simpleTensorD, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [splitLeftVec, splitLeft]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [splitRightVec, splitRight]

/-- Outer tensor product of two generalized flattenings
`f₁ : GenFlattening F k ι U₁ V₁` and `f₂ : GenFlattening F ℓ κ U₂ V₂`, sending
`t₁ ⊗ t₂ ↦ f₁(t₁) ⊗_Kron f₂(t₂)`. -/
def outerGenFlattening {F : Type} [Mul F] {k ℓ : Nat}
    {ι : Fin k → Type} {κ : Fin ℓ → Type} {U₁ V₁ U₂ V₂ : Type}
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂) :
    GenFlattening F (k + ℓ) (Fin.append ι κ) (U₁ × U₂) (V₁ × V₂) :=
  fun x => kroneckerMat (f₁ (splitLeft x)) (f₂ (splitRight x))

/-- Bijection `((∀ i, ι i) × (∀ j, κ j)) ≃ (∀ m, Fin.append ι κ m)` built from `joinDep`,
`splitLeft`, and `splitRight`. -/
def splitJoinEquiv {k ℓ : Nat} {ι : Fin k → Type} {κ : Fin ℓ → Type} :
    ((∀ i : Fin k, ι i) × (∀ j : Fin ℓ, κ j)) ≃ (∀ m : Fin (k + ℓ), Fin.append ι κ m) where
  toFun := fun p => joinDep p.1 p.2
  invFun := fun x => (splitLeft x, splitRight x)
  left_inv := fun p => Prod.ext (splitLeft_joinDep p.1 p.2) (splitRight_joinDep p.1 p.2)
  right_inv := fun x => by
    funext m
    refine Fin.addCases (motive := fun m => joinDep (splitLeft x) (splitRight x) m = x m) ?_ ?_ m
    · intro i; simp only [joinDep, Fin.addCases_left, splitLeft, cast_cast, cast_eq]
    · intro j; simp only [joinDep, Fin.addCases_right, splitRight, cast_cast, cast_eq]

/-- **Outer Flattening Compatibility:** Applying `outerGenFlattening f₁ f₂` to `outerTensorD t₁ t₂`
equals the Kronecker product `kroneckerMat (applyGenFlattening φ f₁ t₁) (applyGenFlattening φ f₂ t₂)`. -/
theorem applyGenFlattening_outer {F R : Type} [CommSemiring F] [CommSemiring R]
    {k ℓ : Nat} {ι : Fin k → Type} {κ : Fin ℓ → Type}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] {U₁ V₁ U₂ V₂ : Type}
    (φ : F →+* R) (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂)
    (t₁ : TensorD R k ι) (t₂ : TensorD R ℓ κ) :
    applyGenFlattening φ (outerGenFlattening f₁ f₂) (outerTensorD t₁ t₂) =
      kroneckerMat (applyGenFlattening φ f₁ t₁) (applyGenFlattening φ f₂ t₂) := by
  ext p q
  simp only [applyGenFlattening, outerGenFlattening, outerTensorD, kroneckerMat, Matrix.of_apply]
  rw [← Equiv.sum_comp (splitJoinEquiv (ι := ι) (κ := κ)), Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  simp only [splitJoinEquiv, Equiv.coe_fn_mk, splitLeft_joinDep, splitRight_joinDep, map_mul]
  ring

/-! ## Section 3: Pointwise vs. Geometric Simple-Tensor Max Rank & Multiplicativity -/

/-- Set of ranks achieved by `applyGenFlattening (RingHom.id F) f` on `F`-rational simple tensors
`v_0 ⊗ ⋯ ⊗ v_{k-1}`. -/
def pointwiseSimpleRankSet {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : Set Nat :=
  { r | ∃ v : ∀ j : Fin k, ι j → F,
    (applyGenFlattening (RingHom.id F) f (simpleTensorD v)).rank = r }

/-- Pointwise maximum flattening rank over all `F`-rational simple tensors
`max_{v_j ∈ F^{ι_j}} rank(f(v_0 ⊗ ⋯ ⊗ v_{k-1}))`. -/
noncomputable def pointwiseSimpleMaxRank {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : Nat :=
  sSup (pointwiseSimpleRankSet f)

/-- Set of ranks achieved by `applyGenFlattening (algebraMap F (RatFunc F)) f` on simple tensors
over the rational function field `RatFunc F = F(ε)`. -/
def geomSimpleRankSet {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : Set Nat :=
  { r | ∃ v : ∀ j : Fin k, ι j → RatFunc F,
    (applyGenFlattening (algebraMap F (RatFunc F)) f (simpleTensorD v)).rank = r }

/-- Geometric (generic) maximum flattening rank over all `RatFunc F`-valued simple tensors
`max_{v_j ∈ F(ε)^{ι_j}} rank(f(v_0 ⊗ ⋯ ⊗ v_{k-1}))`. This is the exact characteristic-free
denominator for algebraic border-rank bounds over arbitrary (including finite) fields `F`. -/
noncomputable def geomSimpleMaxRank {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : Nat :=
  sSup (geomSimpleRankSet f)

/-- `pointwiseSimpleRankSet f` is nonempty. -/
theorem pointwiseSimpleRankSet_nonempty {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : (pointwiseSimpleRankSet f).Nonempty :=
  ⟨_, fun _ _ => 0, rfl⟩

/-- `pointwiseSimpleRankSet f` is bounded above by `Fintype.card V`. -/
theorem pointwiseSimpleRankSet_bddAbove {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : BddAbove (pointwiseSimpleRankSet f) :=
  ⟨Fintype.card V, fun _ ⟨_, hv⟩ => hv ▸ Matrix.rank_le_card_width _⟩

/-- `geomSimpleRankSet f` is nonempty. -/
theorem geomSimpleRankSet_nonempty {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : (geomSimpleRankSet f).Nonempty :=
  ⟨_, fun _ _ => 0, rfl⟩

/-- `geomSimpleRankSet f` is bounded above by `Fintype.card V`. -/
theorem geomSimpleRankSet_bddAbove {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) : BddAbove (geomSimpleRankSet f) :=
  ⟨Fintype.card V, fun _ ⟨_, hv⟩ => hv ▸ Matrix.rank_le_card_width _⟩

/-- Upper bound: every `F`-rational simple tensor has flattening rank `≤ pointwiseSimpleMaxRank f`. -/
theorem rank_applyGenFlattening_simple_le_pointwise {F : Type} [Field F] {k : Nat}
    {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) (v : ∀ j : Fin k, ι j → F) :
    (applyGenFlattening (RingHom.id F) f (simpleTensorD v)).rank ≤ pointwiseSimpleMaxRank f :=
  le_csSup (pointwiseSimpleRankSet_bddAbove f) ⟨v, rfl⟩

/-- Attainment: there exists an `F`-rational simple tensor achieving `pointwiseSimpleMaxRank f`. -/
theorem exists_simple_rank_eq_pointwiseSimpleMaxRank {F : Type} [Field F] {k : Nat}
    {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) :
    ∃ v : ∀ j : Fin k, ι j → F,
      (applyGenFlattening (RingHom.id F) f (simpleTensorD v)).rank = pointwiseSimpleMaxRank f :=
  Nat.sSup_mem (pointwiseSimpleRankSet_nonempty f) (pointwiseSimpleRankSet_bddAbove f)

/-- Upper bound: every `RatFunc F`-valued simple tensor has flattening rank
`≤ geomSimpleMaxRank f`. -/
theorem rank_applyGenFlattening_simple_le_geom {F : Type} [Field F] {k : Nat}
    {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) (v : ∀ j : Fin k, ι j → RatFunc F) :
    (applyGenFlattening (algebraMap F (RatFunc F)) f (simpleTensorD v)).rank ≤
      geomSimpleMaxRank f :=
  le_csSup (geomSimpleRankSet_bddAbove f) ⟨v, rfl⟩

/-- Attainment: there exists a `RatFunc F`-valued simple tensor achieving `geomSimpleMaxRank f`. -/
theorem exists_simple_rank_eq_geomSimpleMaxRank {F : Type} [Field F] {k : Nat}
    {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) :
    ∃ v : ∀ j : Fin k, ι j → RatFunc F,
      (applyGenFlattening (algebraMap F (RatFunc F)) f (simpleTensorD v)).rank =
        geomSimpleMaxRank f :=
  Nat.sSup_mem (geomSimpleRankSet_nonempty f) (geomSimpleRankSet_bddAbove f)

/-- Universal inequality `pointwiseSimpleMaxRank f ≤ geomSimpleMaxRank f` over every field `F`. -/
theorem pointwiseSimpleMaxRank_le_geomSimpleMaxRank {F : Type} [Field F] {k : Nat}
    {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (f : GenFlattening F k ι U V) :
    pointwiseSimpleMaxRank f ≤ geomSimpleMaxRank f := by
  obtain ⟨v, hv⟩ := exists_simple_rank_eq_pointwiseSimpleMaxRank f
  rw [← hv]
  have hmap : (applyGenFlattening (RingHom.id F) f (simpleTensorD v)).map
      (algebraMap F (RatFunc F)) =
      applyGenFlattening (algebraMap F (RatFunc F)) f
        (simpleTensorD (fun j a => algebraMap F (RatFunc F) (v j a))) := by
    rw [map_applyGenFlattening, mapTensorD_simpleTensorD]
    rfl
  rw [← rank_map_fieldHom (algebraMap F (RatFunc F)), hmap]
  exact rank_applyGenFlattening_simple_le_geom f _

/-- **Infinite-Field Coincidence (`geomSimpleMaxRank = pointwiseSimpleMaxRank`):**
Over any infinite field `[Infinite F]`, clearing denominators of a `RatFunc F`-valued witness and
evaluating a nonzero univariate minor determinant outside its finite root set yields an
`F`-rational simple tensor of the same rank. -/
theorem geomSimpleMaxRank_eq_pointwiseSimpleMaxRank {F : Type} [Field F] [Infinite F]
    {k : Nat} {ι : Fin k → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (f : GenFlattening F k ι U V) :
    geomSimpleMaxRank f = pointwiseSimpleMaxRank f := by
  classical
  apply le_antisymm _ (pointwiseSimpleMaxRank_le_geomSimpleMaxRank f)
  obtain ⟨v, hv⟩ := exists_simple_rank_eq_geomSimpleMaxRank f
  let D : Fin k → Polynomial F := fun j => ∏ a : ι j, (v j a).denom
  have hD_ne : ∀ j : Fin k, D j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun a _ => RatFunc.denom_ne_zero (v j a)
  let w : ∀ j : Fin k, ι j → Polynomial F :=
    fun j a => (v j a).num * ∏ b ∈ Finset.univ.erase a, (v j b).denom
  let ιK : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hw_eq : ∀ (j : Fin k) (a : ι j), ιK (w j a) = ιK (D j) * v j a := by
    intro j a
    have hD_split : D j = (v j a).denom * ∏ b ∈ Finset.univ.erase a, (v j b).denom :=
      (Finset.mul_prod_erase Finset.univ (fun b => (v j b).denom) (Finset.mem_univ a)).symm
    have hden_ne : ιK (v j a).denom ≠ 0 :=
      (map_ne_zero_iff ιK (FaithfulSMul.algebraMap_injective _ _)).mpr
        (RatFunc.denom_ne_zero (v j a))
    have hnum_eq : ιK (v j a).num = ιK (v j a).denom * v j a := by
      have hdiv : ιK (v j a).num / ιK (v j a).denom = v j a := RatFunc.num_div_denom (v j a)
      calc ιK (v j a).num
          = ιK (v j a).denom * (ιK (v j a).num / ιK (v j a).denom) :=
            (mul_div_cancel₀ _ hden_ne).symm
        _ = ιK (v j a).denom * v j a := by rw [hdiv]
    calc ιK (w j a)
        = ιK (v j a).num * ιK (∏ b ∈ Finset.univ.erase a, (v j b).denom) := map_mul _ _ _
      _ = (ιK (v j a).denom * v j a) * ιK (∏ b ∈ Finset.univ.erase a, (v j b).denom) := by
          rw [hnum_eq]
      _ = (ιK (v j a).denom * ιK (∏ b ∈ Finset.univ.erase a, (v j b).denom)) * v j a := by ring
      _ = ιK ((v j a).denom * ∏ b ∈ Finset.univ.erase a, (v j b).denom) * v j a := by
          rw [map_mul]
      _ = ιK (D j) * v j a := by rw [← hD_split]
  let cScale : RatFunc F := ∏ j : Fin k, ιK (D j)
  have hcScale_ne : cScale ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      (map_ne_zero_iff ιK (FaithfulSMul.algebraMap_injective _ _)).mpr (hD_ne j)
  let Mpoly : Matrix U V (Polynomial F) := applyGenFlattening Polynomial.C f (simpleTensorD w)
  have hMpoly_map : Mpoly.map ιK =
      cScale • applyGenFlattening (algebraMap F (RatFunc F)) f (simpleTensorD v) := by
    have hcomp : ιK.comp Polynomial.C = algebraMap F (RatFunc F) := by
      ext a
      exact (IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F) a).symm
    rw [show Mpoly.map ιK = applyGenFlattening (ιK.comp Polynomial.C) f
        (mapTensorD ιK (simpleTensorD w)) from map_applyGenFlattening Polynomial.C ιK f _]
    rw [hcomp, ← applyGenFlattening_smul]
    congr 1
    funext x
    simp only [mapTensorD, simpleTensorD, Pi.smul_apply, smul_eq_mul, map_prod, cScale]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => hw_eq j (x j)
  have hMpoly_rank : (Mpoly.map ιK).rank = geomSimpleMaxRank f := by
    rw [hMpoly_map, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hcScale_ne), hv]
  obtain ⟨rMap, cMap, _, _, _, hunit⟩ := exists_invertible_submatrix_of_rank_eq (Mpoly.map ιK)
  let P : Polynomial F := (Mpoly.submatrix rMap cMap).det
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hdet : ((Mpoly.map ιK).submatrix rMap cMap).det = ιK P := by
      have hsub : (Mpoly.map ιK).submatrix rMap cMap = ιK.mapMatrix (Mpoly.submatrix rMap cMap) :=
        rfl
      rw [hsub, ← RingHom.map_det]
    rw [hP0, map_zero] at hdet
    exact hunit.ne_zero hdet
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne] at hc
  let ev : Polynomial F →+* F := Polynomial.evalRingHom c
  have hev_comp : ev.comp Polynomial.C = RingHom.id F := by
    ext a; simp [ev]
  have hev_M : Mpoly.map ev =
      applyGenFlattening (RingHom.id F) f (simpleTensorD (fun j a => (w j a).eval c)) := by
    rw [show Mpoly.map ev = applyGenFlattening (ev.comp Polynomial.C) f
        (mapTensorD ev (simpleTensorD w)) from map_applyGenFlattening Polynomial.C ev f _,
      hev_comp, mapTensorD_simpleTensorD]
    rfl
  have hdet_ev : ((Mpoly.map ev).submatrix rMap cMap).det ≠ 0 := by
    have hsub : (Mpoly.map ev).submatrix rMap cMap = ev.mapMatrix (Mpoly.submatrix rMap cMap) := rfl
    rw [hsub, ← RingHom.map_det]
    exact hc
  have hfull := Matrix.rank_of_det_ne_zero hdet_ev
  rw [Fintype.card_fin] at hfull
  calc geomSimpleMaxRank f
      = (Mpoly.map ιK).rank := hMpoly_rank.symm
    _ = ((Mpoly.map ev).submatrix rMap cMap).rank := hfull.symm
    _ ≤ (Mpoly.map ev).rank := Matrix.rank_submatrix_le _ rMap cMap
    _ = (applyGenFlattening (RingHom.id F) f
          (simpleTensorD (fun j a => (w j a).eval c))).rank := by rw [hev_M]
    _ ≤ pointwiseSimpleMaxRank f := rank_applyGenFlattening_simple_le_pointwise f _

/-- **Exact Multiplicativity of `pointwiseSimpleMaxRank` under `outerGenFlattening`:**
Over **every** field `F`,
`pointwiseSimpleMaxRank (outerGenFlattening f₁ f₂) = pointwiseSimpleMaxRank f₁ * pointwiseSimpleMaxRank f₂`. -/
theorem pointwiseSimpleMaxRank_outer {F : Type} [Field F] {k ℓ : Nat}
    {ι : Fin k → Type} {κ : Fin ℓ → Type} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂) :
    pointwiseSimpleMaxRank (outerGenFlattening f₁ f₂) =
      pointwiseSimpleMaxRank f₁ * pointwiseSimpleMaxRank f₂ := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := exists_simple_rank_eq_pointwiseSimpleMaxRank (outerGenFlattening f₁ f₂)
    rw [← hv, simpleTensorD_eq_outerTensorD_split v, applyGenFlattening_outer,
      kroneckerMat_rank_eq]
    exact Nat.mul_le_mul
      (rank_applyGenFlattening_simple_le_pointwise f₁ (splitLeftVec v))
      (rank_applyGenFlattening_simple_le_pointwise f₂ (splitRightVec v))
  · obtain ⟨v₁, hv₁⟩ := exists_simple_rank_eq_pointwiseSimpleMaxRank f₁
    obtain ⟨v₂, hv₂⟩ := exists_simple_rank_eq_pointwiseSimpleMaxRank f₂
    rw [← hv₁, ← hv₂, ← kroneckerMat_rank_eq, ← applyGenFlattening_outer,
      outerTensorD_simpleTensorD]
    exact rank_applyGenFlattening_simple_le_pointwise (outerGenFlattening f₁ f₂) (appendVec v₁ v₂)

/-- **Exact Multiplicativity of `geomSimpleMaxRank` under `outerGenFlattening`:**
Over **every** field `F` (including finite fields),
`geomSimpleMaxRank (outerGenFlattening f₁ f₂) = geomSimpleMaxRank f₁ * geomSimpleMaxRank f₂`. -/
theorem geomSimpleMaxRank_outer {F : Type} [Field F] {k ℓ : Nat}
    {ι : Fin k → Type} {κ : Fin ℓ → Type} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂) :
    geomSimpleMaxRank (outerGenFlattening f₁ f₂) =
      geomSimpleMaxRank f₁ * geomSimpleMaxRank f₂ := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := exists_simple_rank_eq_geomSimpleMaxRank (outerGenFlattening f₁ f₂)
    rw [← hv, simpleTensorD_eq_outerTensorD_split v, applyGenFlattening_outer,
      kroneckerMat_rank_eq]
    exact Nat.mul_le_mul
      (rank_applyGenFlattening_simple_le_geom f₁ (splitLeftVec v))
      (rank_applyGenFlattening_simple_le_geom f₂ (splitRightVec v))
  · obtain ⟨v₁, hv₁⟩ := exists_simple_rank_eq_geomSimpleMaxRank f₁
    obtain ⟨v₂, hv₂⟩ := exists_simple_rank_eq_geomSimpleMaxRank f₂
    rw [← hv₁, ← hv₂, ← kroneckerMat_rank_eq, ← applyGenFlattening_outer,
      outerTensorD_simpleTensorD]
    exact rank_applyGenFlattening_simple_le_geom (outerGenFlattening f₁ f₂) (appendVec v₁ v₂)

/-! ## Section 4: CJZ '18 Lemma 19 & Proposition 20 (Arbitrary Order `k` & 3-Tensors) -/

/-- Exact-rank generalized flattening bound over **every** field `F` (including `𝔽₂`):
`rank(f(t)) ≤ orderDTensorRank t * pointwiseSimpleMaxRank f`. -/
theorem cjz18_lem_19_exact_rank {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) (t : TensorD F k ι) :
    (applyGenFlattening (RingHom.id F) f t).rank ≤
      orderDTensorRank t * pointwiseSimpleMaxRank f := by
  obtain ⟨D⟩ := hasTensorDDecomp_orderDTensorRank t
  have ht : t = ∑ a : Fin (orderDTensorRank t),
      D.coeff a • simpleTensorD (D.factors a) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simpleTensorD]
    exact D.decomp x
  conv_lhs => rw [ht]
  rw [applyGenFlattening_finset_sum]
  refine (rank_finset_sum_le Finset.univ _).trans ?_
  calc (∑ a : Fin (orderDTensorRank t),
          (applyGenFlattening (RingHom.id F) f (D.coeff a • simpleTensorD (D.factors a))).rank)
      ≤ ∑ _a : Fin (orderDTensorRank t), pointwiseSimpleMaxRank f := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [applyGenFlattening_smul]
        exact (rank_smul_le_univ (D.coeff a) _).trans
          (rank_applyGenFlattening_simple_le_pointwise f (D.factors a))
    _ = orderDTensorRank t * pointwiseSimpleMaxRank f := by simp

/-- Core specialization lemma for border rank: if `HasBorderRankDegErrD t r d e` over any field `F`,
then `(applyGenFlattening (RingHom.id F) f t).rank ≤ r * geomSimpleMaxRank f`. -/
theorem rank_applyGenFlattening_le_of_hasBorderRankDegErrD {F : Type} [Field F] {k r d e : Nat}
    {ι : Fin k → Type} [∀ j, Fintype (ι j)] {U V : Type}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (f : GenFlattening F k ι U V) {t : TensorD F k ι}
    (h : HasBorderRankDegErrD t r d e) :
    (applyGenFlattening (RingHom.id F) f t).rank ≤ r * geomSimpleMaxRank f := by
  obtain ⟨A, q, _, hq0, heq⟩ := (hasBorderRankDegErrD_iff t).mp h
  let Tpoly : TensorD (Polynomial F) k ι :=
    ∑ a : Fin r, simpleTensorD (fun j y => A j y a)
  have hTpoly : Tpoly = fun x => Polynomial.X ^ d * q x := by
    funext x
    simp only [Tpoly, Finset.sum_apply, simpleTensorD]
    exact heq x
  let M0 : Matrix U V F := applyGenFlattening (RingHom.id F) f t
  let M1 : Matrix U V (Polynomial F) := applyGenFlattening Polynomial.C f q
  have hMpoly : applyGenFlattening Polynomial.C f Tpoly = (Polynomial.X ^ d : Polynomial F) • M1 := by
    rw [hTpoly]
    exact applyGenFlattening_smul Polynomial.C f (Polynomial.X ^ d) q
  let ev0 : Polynomial F →+* F := Polynomial.evalRingHom 0
  have hev0_comp : ev0.comp Polynomial.C = RingHom.id F := by
    ext a; simp [ev0]
  have hM1_ev0 : M1.map ev0 = M0 := by
    rw [show M1.map ev0 = applyGenFlattening (ev0.comp Polynomial.C) f (mapTensorD ev0 q) from
      map_applyGenFlattening Polynomial.C ev0 f q, hev0_comp]
    congr 1
    funext x
    simp only [mapTensorD, ev0, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
      hq0 x]
  obtain ⟨rMap, cMap, _, _, _, hunit0⟩ := exists_invertible_submatrix_of_rank_eq M0
  let ιK : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hdet_M1_ne : ((M1.map ιK).submatrix rMap cMap).det ≠ 0 := by
    have hdet_poly_ne : (M1.submatrix rMap cMap).det ≠ 0 := by
      intro h0
      have h1 : ((M1.map ev0).submatrix rMap cMap).det = ev0 (M1.submatrix rMap cMap).det := by
        have hsub : (M1.map ev0).submatrix rMap cMap = ev0.mapMatrix (M1.submatrix rMap cMap) := rfl
        rw [hsub, ← RingHom.map_det]
      rw [hM1_ev0, h0, map_zero] at h1
      exact hunit0.ne_zero h1
    have hsub : (M1.map ιK).submatrix rMap cMap = ιK.mapMatrix (M1.submatrix rMap cMap) := rfl
    rw [hsub, ← RingHom.map_det]
    exact (map_ne_zero_iff ιK (FaithfulSMul.algebraMap_injective _ _)).mpr hdet_poly_ne
  have hM0_le_M1K : M0.rank ≤ (M1.map ιK).rank := by
    have hfull := Matrix.rank_of_det_ne_zero hdet_M1_ne
    rw [Fintype.card_fin] at hfull
    calc M0.rank = ((M1.map ιK).submatrix rMap cMap).rank := hfull.symm
      _ ≤ (M1.map ιK).rank := Matrix.rank_submatrix_le _ rMap cMap
  have hXd_ne : ιK (Polynomial.X ^ d) ≠ 0 :=
    (map_ne_zero_iff ιK (FaithfulSMul.algebraMap_injective _ _)).mpr
      (pow_ne_zero d Polynomial.X_ne_zero)
  have hmap_Tpoly : (applyGenFlattening Polynomial.C f Tpoly).map ιK =
      ιK (Polynomial.X ^ d) • M1.map ιK := by
    rw [hMpoly]
    ext u v
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hM1K_eq : (M1.map ιK).rank = ((applyGenFlattening Polynomial.C f Tpoly).map ιK).rank := by
    rw [hmap_Tpoly, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hXd_ne)]
  have hcomp : ιK.comp Polynomial.C = algebraMap F (RatFunc F) := by
    ext a
    exact (IsScalarTower.algebraMap_apply F (Polynomial F) (RatFunc F) a).symm
  have hTpoly_K : (applyGenFlattening Polynomial.C f Tpoly).map ιK =
      ∑ a : Fin r, applyGenFlattening (algebraMap F (RatFunc F)) f
        (simpleTensorD (fun j y => ιK (A j y a))) := by
    rw [map_applyGenFlattening, hcomp]
    have hmapSum : mapTensorD ιK Tpoly =
        ∑ a : Fin r, simpleTensorD (fun j y => ιK (A j y a)) := by
      funext x
      simp only [Tpoly, mapTensorD, Finset.sum_apply, simpleTensorD, map_sum, map_prod]
    rw [hmapSum, applyGenFlattening_finset_sum]
  calc M0.rank
      ≤ (M1.map ιK).rank := hM0_le_M1K
    _ = ((applyGenFlattening Polynomial.C f Tpoly).map ιK).rank := hM1K_eq
    _ = (∑ a : Fin r, applyGenFlattening (algebraMap F (RatFunc F)) f
          (simpleTensorD (fun j y => ιK (A j y a)))).rank := by rw [hTpoly_K]
    _ ≤ ∑ a : Fin r, (applyGenFlattening (algebraMap F (RatFunc F)) f
          (simpleTensorD (fun j y => ιK (A j y a)))).rank := rank_finset_sum_le Finset.univ _
    _ ≤ ∑ _a : Fin r, geomSimpleMaxRank f :=
        Finset.sum_le_sum fun a _ => rank_applyGenFlattening_simple_le_geom f _
    _ = r * geomSimpleMaxRank f := by simp

/-- Real-valued geometric generalized flattening lower bound
`rank(f(t)) / geomSimpleMaxRank f : ℝ`. -/
noncomputable def geomFlatteningBound {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) (t : TensorD F k ι) : ℝ :=
  ((applyGenFlattening (RingHom.id F) f t).rank : ℝ) / (geomSimpleMaxRank f : ℝ)

/-- Real-valued pointwise generalized flattening lower bound
`rank(f(t)) / pointwiseSimpleMaxRank f : ℝ`. -/
noncomputable def pointwiseFlatteningBound {F : Type} [Field F] {k : Nat} {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype V]
    (f : GenFlattening F k ι U V) (t : TensorD F k ι) : ℝ :=
  ((applyGenFlattening (RingHom.id F) f t).rank : ℝ) / (pointwiseSimpleMaxRank f : ℝ)

/-- **Exact Multiplicativity of `geomFlatteningBound`:**
Over **every** field `F`, `geomFlatteningBound (outerGenFlattening f₁ f₂) (outerTensorD t₁ t₂)`
equals `geomFlatteningBound f₁ t₁ * geomFlatteningBound f₂ t₂`. -/
theorem geomFlatteningBound_outer {F : Type} [Field F] {k ℓ : Nat}
    {ι : Fin k → Type} {κ : Fin ℓ → Type} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂)
    (t₁ : TensorD F k ι) (t₂ : TensorD F ℓ κ) :
    geomFlatteningBound (outerGenFlattening f₁ f₂) (outerTensorD t₁ t₂) =
      geomFlatteningBound f₁ t₁ * geomFlatteningBound f₂ t₂ := by
  simp only [geomFlatteningBound, applyGenFlattening_outer, kroneckerMat_rank_eq,
    geomSimpleMaxRank_outer, Nat.cast_mul]
  rw [mul_div_mul_comm]

/-- **Exact Multiplicativity of `pointwiseFlatteningBound`:**
Over **every** field `F`,
`pointwiseFlatteningBound (outerGenFlattening f₁ f₂) (outerTensorD t₁ t₂)` equals
`pointwiseFlatteningBound f₁ t₁ * pointwiseFlatteningBound f₂ t₂`. -/
theorem pointwiseFlatteningBound_outer {F : Type} [Field F] {k ℓ : Nat}
    {ι : Fin k → Type} {κ : Fin ℓ → Type} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂)
    (t₁ : TensorD F k ι) (t₂ : TensorD F ℓ κ) :
    pointwiseFlatteningBound (outerGenFlattening f₁ f₂) (outerTensorD t₁ t₂) =
      pointwiseFlatteningBound f₁ t₁ * pointwiseFlatteningBound f₂ t₂ := by
  simp only [pointwiseFlatteningBound, applyGenFlattening_outer, kroneckerMat_rank_eq,
    pointwiseSimpleMaxRank_outer, Nat.cast_mul]
  rw [mul_div_mul_comm]

/-- **CJZ '18 Lemma 19 (Geometric Form, Characteristic-Free over Every Field `F`):**
For every field `F`, every order-`k` tensor `t` (`1 ≤ k`), and every generalized flattening `f`,
`rank(f(t)) ≤ borderRankD t * geomSimpleMaxRank f`, and whenever `0 < geomSimpleMaxRank f`,
`geomFlatteningBound f t ≤ borderRankD t`. -/
theorem cjz18_lem_19_geom {F : Type} [Field F] {k : Nat} (hk : 1 ≤ k) {ι : Fin k → Type}
    [∀ j, Fintype (ι j)] {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (f : GenFlattening F k ι U V) (t : TensorD F k ι) :
    (applyGenFlattening (RingHom.id F) f t).rank ≤ borderRankD t * geomSimpleMaxRank f ∧
    (0 < geomSimpleMaxRank f → geomFlatteningBound f t ≤ (borderRankD t : ℝ)) := by
  obtain ⟨d, e, hdeg⟩ := (borderRankD_le_iff hk t).mp le_rfl
  have hnat := rank_applyGenFlattening_le_of_hasBorderRankDegErrD f hdeg
  refine ⟨hnat, fun hpos => ?_⟩
  unfold geomFlatteningBound
  rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
  exact_mod_cast hnat

/-- **CJZ '18 Lemma 19 (Pointwise Form over Any Infinite Field `[Infinite F]`):**
Over any infinite field `F` (`1 ≤ k`), `geomSimpleMaxRank f = pointwiseSimpleMaxRank f`, so
`rank(f(t)) ≤ borderRankD t * pointwiseSimpleMaxRank f` and
`pointwiseFlatteningBound f t ≤ borderRankD t`. -/
theorem cjz18_lem_19_pointwise {F : Type} [Field F] [Infinite F] {k : Nat} (hk : 1 ≤ k)
    {ι : Fin k → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (f : GenFlattening F k ι U V) (t : TensorD F k ι) :
    (applyGenFlattening (RingHom.id F) f t).rank ≤ borderRankD t * pointwiseSimpleMaxRank f ∧
    (0 < pointwiseSimpleMaxRank f → pointwiseFlatteningBound f t ≤ (borderRankD t : ℝ)) := by
  have heq := geomSimpleMaxRank_eq_pointwiseSimpleMaxRank f
  have h := cjz18_lem_19_geom hk f t
  rw [heq] at h
  simpa [geomFlatteningBound, pointwiseFlatteningBound, heq] using h

/-- **CJZ '18 Lemma 19 (3-Tensor Specialization Bridged to `curveBorderRank`):**
Specializes `cjz18_lem_19_geom` (over every field `F`) directly to `T : Tensor3 F a b c` with
`curveBorderRank T`. -/
theorem cjz18_lem_19_tensor3_geom {F : Type} [Field F] {a b c : Nat}
    {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (f : GenFlattening F 3 (fun j : Fin 3 => Fin (![a, b, c] j)) U V)
    (T : Tensor3 F a b c) :
    (applyGenFlattening (RingHom.id F) f (toTensorD T)).rank ≤
      curveBorderRank T * geomSimpleMaxRank f ∧
    (0 < geomSimpleMaxRank f → geomFlatteningBound f (toTensorD T) ≤ (curveBorderRank T : ℝ)) := by
  have h := cjz18_lem_19_geom (by decide : 1 ≤ 3) f (toTensorD T)
  rwa [borderRankD_toTensorD_eq_curveBorderRank T] at h

/-- **CJZ '18 Proposition 20 (Geometric Form, Characteristic-Free over Every Field `F`):**
For any tensors `t₁` (order `k ≥ 1`) and `t₂` (order `ℓ ≥ 1`) and generalized flattenings `f₁, f₂`,
the product of their generalized flattening lower bounds is a valid lower bound on
`borderRankD (outerTensorD t₁ t₂)`. -/
theorem cjz18_prop_20_geom {F : Type} [Field F] {k ℓ : Nat} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {ι : Fin k → Type} {κ : Fin ℓ → Type} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂)
    (t₁ : TensorD F k ι) (t₂ : TensorD F ℓ κ) :
    (applyGenFlattening (RingHom.id F) f₁ t₁).rank *
        (applyGenFlattening (RingHom.id F) f₂ t₂).rank ≤
      borderRankD (outerTensorD t₁ t₂) * (geomSimpleMaxRank f₁ * geomSimpleMaxRank f₂) ∧
    (0 < geomSimpleMaxRank f₁ → 0 < geomSimpleMaxRank f₂ →
      geomFlatteningBound f₁ t₁ * geomFlatteningBound f₂ t₂ ≤
        (borderRankD (outerTensorD t₁ t₂) : ℝ)) := by
  have hkℓ : 1 ≤ k + ℓ := by omega
  have h := cjz18_lem_19_geom hkℓ (outerGenFlattening f₁ f₂) (outerTensorD t₁ t₂)
  rw [applyGenFlattening_outer, kroneckerMat_rank_eq, geomSimpleMaxRank_outer] at h
  refine ⟨h.1, fun h1 h2 => ?_⟩
  rw [← geomFlatteningBound_outer f₁ f₂ t₁ t₂]
  have h19 := (cjz18_lem_19_geom hkℓ (outerGenFlattening f₁ f₂) (outerTensorD t₁ t₂)).2
  exact h19 (by rw [geomSimpleMaxRank_outer]; exact Nat.mul_pos h1 h2)

/-- **CJZ '18 Proposition 20 (Pointwise Form over Any Infinite Field `[Infinite F]`):**
Over any infinite field `F` (`1 ≤ k, 1 ≤ ℓ`), the product of pointwise generalized flattening
lower bounds bounds `borderRankD (outerTensorD t₁ t₂)` from below. -/
theorem cjz18_prop_20_pointwise {F : Type} [Field F] [Infinite F] {k ℓ : Nat}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {ι : Fin k → Type} {κ : Fin ℓ → Type} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    [∀ i, DecidableEq (ι i)] [∀ j, DecidableEq (κ j)]
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂)
    (t₁ : TensorD F k ι) (t₂ : TensorD F ℓ κ) :
    (applyGenFlattening (RingHom.id F) f₁ t₁).rank *
        (applyGenFlattening (RingHom.id F) f₂ t₂).rank ≤
      borderRankD (outerTensorD t₁ t₂) * (pointwiseSimpleMaxRank f₁ * pointwiseSimpleMaxRank f₂) ∧
    (0 < pointwiseSimpleMaxRank f₁ → 0 < pointwiseSimpleMaxRank f₂ →
      pointwiseFlatteningBound f₁ t₁ * pointwiseFlatteningBound f₂ t₂ ≤
        (borderRankD (outerTensorD t₁ t₂) : ℝ)) := by
  have h1 := geomSimpleMaxRank_eq_pointwiseSimpleMaxRank f₁
  have h2 := geomSimpleMaxRank_eq_pointwiseSimpleMaxRank f₂
  have hp := cjz18_prop_20_geom hk hℓ f₁ f₂ t₁ t₂
  rw [h1, h2] at hp
  simpa [geomFlatteningBound, pointwiseFlatteningBound, h1, h2] using hp

/-- **CJZ '18 Proposition 20 (3-Tensor Outer Product Form):**
Explicit 6-tensor statement matching CJZ '18 Section 4 Proposition 20 for `s ∈ V₁ ⊗ V₂ ⊗ V₃` and
`t ∈ W₁ ⊗ W₂ ⊗ W₃`. -/
theorem cjz18_prop_20_tensor3_geom {F : Type} [Field F] {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F 3 (fun j : Fin 3 => Fin (![a₁, b₁, c₁] j)) U₁ V₁)
    (f₂ : GenFlattening F 3 (fun j : Fin 3 => Fin (![a₂, b₂, c₂] j)) U₂ V₂)
    (s : Tensor3 F a₁ b₁ c₁) (t : Tensor3 F a₂ b₂ c₂) :
    (applyGenFlattening (RingHom.id F) f₁ (toTensorD s)).rank *
        (applyGenFlattening (RingHom.id F) f₂ (toTensorD t)).rank ≤
      borderRankD (outerTensorD (toTensorD s) (toTensorD t)) *
        (geomSimpleMaxRank f₁ * geomSimpleMaxRank f₂) ∧
    (0 < geomSimpleMaxRank f₁ → 0 < geomSimpleMaxRank f₂ →
      geomFlatteningBound f₁ (toTensorD s) * geomFlatteningBound f₂ (toTensorD t) ≤
        (borderRankD (outerTensorD (toTensorD s) (toTensorD t)) : ℝ)) :=
  cjz18_prop_20_geom (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) f₁ f₂ (toTensorD s) (toTensorD t)

/-- **Generalized-Flattening Barrier Corollary (`cjz18_generalized_flattening_barrier`):**
If generalized flattenings `f₁, f₂` certify tight border-rank lower bounds
`geomFlatteningBound f₁ t₁ = borderRankD t₁` and `geomFlatteningBound f₂ t₂ = borderRankD t₂`
(with positive simple-tensor denominators and `1 ≤ k, 1 ≤ ℓ`), then border rank is **forced to be
multiplicative** on `t₁ ⊗ t₂`: `borderRankD (outerTensorD t₁ t₂) = borderRankD t₁ * borderRankD t₂`.
Consequently, strict border-rank submultiplicativity can never be witnessed on tensors whose
border rank is tightly certified by generalized flattenings. -/
theorem cjz18_generalized_flattening_barrier {F : Type} [Field F] {k ℓ : Nat}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {ι : Fin k → Type} {κ : Fin ℓ → Type} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {U₁ V₁ U₂ V₂ : Type} [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    (f₁ : GenFlattening F k ι U₁ V₁) (f₂ : GenFlattening F ℓ κ U₂ V₂)
    (t₁ : TensorD F k ι) (t₂ : TensorD F ℓ κ)
    (hpos₁ : 0 < geomSimpleMaxRank f₁) (hpos₂ : 0 < geomSimpleMaxRank f₂)
    (htight₁ : geomFlatteningBound f₁ t₁ = (borderRankD t₁ : ℝ))
    (htight₂ : geomFlatteningBound f₂ t₂ = (borderRankD t₂ : ℝ)) :
    borderRankD (outerTensorD t₁ t₂) = borderRankD t₁ * borderRankD t₂ := by
  apply le_antisymm (borderRankD_outer_le hk hℓ t₁ t₂)
  have hlb := (cjz18_prop_20_geom hk hℓ f₁ f₂ t₁ t₂).2 hpos₁ hpos₂
  rw [htight₁, htight₂] at hlb
  have hcast : ((borderRankD t₁ * borderRankD t₂ : Nat) : ℝ) ≤
      (borderRankD (outerTensorD t₁ t₂) : ℝ) := by
    simpa [Nat.cast_mul] using hlb
  exact Nat.cast_le.mp hcast

/-! ## Section 5: Live `KoszulFlatteningTensorCore.koszulFlattening` Instantiation -/

/-- Realize `KoszulFlatteningTensorCore.koszulFlattening` as a `GenFlattening` on order-3 tensors
`TensorD F 3 (fun j => Fin (![m, b, c] j))`. -/
def koszulGenFlattening (F : Type) [CommRing F] (m b c p : Nat) :
    GenFlattening F 3 (fun j : Fin 3 => Fin (![m, b, c] j))
      (Fin c × ExtIdx m (p + 1)) (Fin b × ExtIdx m p) :=
  fun x => Matrix.of fun row col =>
    if (x 1).1 = col.1.1 ∧ (x 2).1 = row.1.1 then
      wedgeCoeff F (Fin.cast rfl (x 0)) col.2 row.2
    else 0

/-- Ring homomorphisms preserve `wedgeSign`. -/
private theorem map_wedgeSign {F R : Type} [CommRing F] [CommRing R] {m p : Nat}
    (φ : F →+* R) (i : Fin m) (S : ExtIdx m p) :
    φ (wedgeSign F i S) = wedgeSign R i S := by
  simp only [wedgeSign]
  exact map_intCast φ (wedgeSignInt i S)

/-- Ring homomorphisms preserve `wedgeCoeff`. -/
private theorem map_wedgeCoeff {F R : Type} [CommRing F] [CommRing R] {m p : Nat}
    (φ : F →+* R) (i : Fin m) (S : ExtIdx m p) (T : ExtIdx m (p + 1)) :
    φ (wedgeCoeff F i S T) = wedgeCoeff R i S T := by
  simp only [wedgeCoeff]
  split_ifs
  · exact map_wedgeSign φ i S
  · exact map_zero φ

/-- Bijection between `∀ j : Fin 3, Fin (![m, b, c] j)` and `Fin m × Fin b × Fin c`. -/
private def idx3Equiv (m b c : Nat) :
    (Fin m × Fin b × Fin c) ≃ (∀ j : Fin 3, Fin (![m, b, c] j)) where
  toFun := fun p j =>
    match j with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  invFun := fun x => (x 0, x 1, x 2)
  left_inv := fun _ => rfl
  right_inv := fun x => by
    funext j
    fin_cases j <;> rfl

/-- Evaluating `koszulGenFlattening F m b c p` along any ring hom `φ : F →+* R` on `toTensorD T`
reproduces `KoszulFlatteningTensorCore.koszulFlattening p T` identically. -/
theorem applyGenFlattening_koszulGenFlattening_toTensorD {F R : Type} [CommRing F] [CommRing R]
    {m b c : Nat} (φ : F →+* R) (p : Nat) (T : Tensor3 R m b c) :
    applyGenFlattening φ (koszulGenFlattening F m b c p) (toTensorD T) =
      koszulFlattening p T := by
  ext row col
  simp only [applyGenFlattening, koszulGenFlattening, toTensorD, koszulFlattening,
    Matrix.of_apply]
  rw [← Equiv.sum_comp (idx3Equiv m b c), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single col.1]
  · rw [Finset.sum_eq_single row.1]
    · simp only [idx3Equiv, Equiv.coe_fn_mk, and_self, ↓reduceIte]
      change φ (wedgeCoeff F i col.2 row.2) * T i col.1 row.1 = _
      rw [map_wedgeCoeff φ i col.2 row.2, mul_comm]
    · intro k _ hk
      simp only [idx3Equiv, Equiv.coe_fn_mk]
      have hnot : k.1 ≠ row.1.1 := fun h => hk (Fin.ext h)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ row.1) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [idx3Equiv, Equiv.coe_fn_mk]
    have hnot : ¬ (j.1 = col.1.1 ∧ k.1 = row.1.1) := fun h => hj (Fin.ext h.1)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ col.1) h

/-- Every simple tensor on `Fin 3` with dimensions `![m, b, c]` equals
`toTensorD (rankOneTensor3 (v 0) (v 1) (v 2))`. -/
private theorem simpleTensorD_fin3_eq_toTensorD {R : Type} [CommSemiring R] {m b c : Nat}
    (v : ∀ j : Fin 3, Fin (![m, b, c] j) → R)
    (u : Fin m → R) (w₁ : Fin b → R) (w₂ : Fin c → R)
    (hu : ∀ i, u i = v 0 i) (hw₁ : ∀ j, w₁ j = v 1 j) (hw₂ : ∀ k, w₂ k = v 2 k) :
    simpleTensorD v = toTensorD (rankOneTensor3 u w₁ w₂) := by
  funext x
  simp only [simpleTensorD, toTensorD, rankOneTensor3, Fin.prod_univ_three, mul_assoc]
  rw [← hu (x 0), ← hw₁ (x 1), ← hw₂ (x 2)]

/-- Helper: exact rank-1 Koszul simple-tensor maximum over any field `K` (`1 ≤ m, 1 ≤ b, 1 ≤ c`). -/
private theorem rank_koszulGenFlattening_simple_le {F K : Type} [CommRing F] [Field K]
    {m b c : Nat} (hm : 1 ≤ m) (φ : F →+* K) (p : Nat)
    (v : ∀ j : Fin 3, Fin (![m, b, c] j) → K) :
    (applyGenFlattening φ (koszulGenFlattening F m b c p) (simpleTensorD v)).rank ≤
      Nat.choose (m - 1) p := by
  let u : Fin m → K := fun i => v 0 i
  let w₁ : Fin b → K := fun j => v 1 j
  let w₂ : Fin c → K := fun k => v 2 k
  rw [simpleTensorD_fin3_eq_toTensorD v u w₁ w₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    applyGenFlattening_koszulGenFlattening_toTensorD]
  exact rank_koszulFlattening_rankOne_le hm p u w₁ w₂

/-- Helper: concrete nonzero simple tensor attaining `Nat.choose (m - 1) p` for
`koszulGenFlattening` over any field `K` when `1 ≤ m, 1 ≤ b, 1 ≤ c`. -/
private theorem exists_simple_koszulGenFlattening_rank_eq {F K : Type} [CommRing F] [Field K]
    {m b c : Nat} (hm : 1 ≤ m) (hb : 1 ≤ b) (hc : 1 ≤ c) (φ : F →+* K) (p : Nat) :
    ∃ v : ∀ j : Fin 3, Fin (![m, b, c] j) → K,
      (applyGenFlattening φ (koszulGenFlattening F m b c p) (simpleTensorD v)).rank =
        Nat.choose (m - 1) p := by
  let v : ∀ j : Fin 3, Fin (![m, b, c] j) → K := fun _ _ => 1
  let u : Fin m → K := fun _ => 1
  let w₁ : Fin b → K := fun _ => 1
  let w₂ : Fin c → K := fun _ => 1
  refine ⟨v, ?_⟩
  rw [simpleTensorD_fin3_eq_toTensorD v u w₁ w₂ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    applyGenFlattening_koszulGenFlattening_toTensorD]
  have hu : u ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hm⟩)
  have hv : w₁ ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hb⟩)
  have hw : w₂ ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hc⟩)
  exact rank_koszulFlattening_rankOne_eq hm p hu hv hw

/-- **Exact Simple-Tensor Max Rank of `koszulGenFlattening` (Characteristic-Free):**
Over **every** field `F` (including finite fields such as `ZMod 2`), whenever
`1 ≤ m`, `1 ≤ b`, `1 ≤ c`, both `pointwiseSimpleMaxRank` and `geomSimpleMaxRank` of
`koszulGenFlattening F m b c p` equal `Nat.choose (m - 1) p`. -/
theorem koszulGenFlattening_simpleMaxRank_eq {F : Type} [Field F]
    {m b c : Nat} (hm : 1 ≤ m) (hb : 1 ≤ b) (hc : 1 ≤ c) (p : Nat) :
    pointwiseSimpleMaxRank (koszulGenFlattening F m b c p) = Nat.choose (m - 1) p ∧
    geomSimpleMaxRank (koszulGenFlattening F m b c p) = Nat.choose (m - 1) p := by
  constructor
  · apply le_antisymm
    · obtain ⟨v, hv⟩ := exists_simple_rank_eq_pointwiseSimpleMaxRank (koszulGenFlattening F m b c p)
      rw [← hv]
      exact rank_koszulGenFlattening_simple_le hm (RingHom.id F) p v
    · obtain ⟨v, hv⟩ :=
        exists_simple_koszulGenFlattening_rank_eq (F := F) (K := F) hm hb hc (RingHom.id F) p
      rw [← hv]
      exact rank_applyGenFlattening_simple_le_pointwise _ v
  · apply le_antisymm
    · obtain ⟨v, hv⟩ := exists_simple_rank_eq_geomSimpleMaxRank (koszulGenFlattening F m b c p)
      rw [← hv]
      exact rank_koszulGenFlattening_simple_le hm (algebraMap F (RatFunc F)) p v
    · obtain ⟨v, hv⟩ := exists_simple_koszulGenFlattening_rank_eq (F := F) (K := RatFunc F)
        hm hb hc (algebraMap F (RatFunc F)) p
      rw [← hv]
      exact rank_applyGenFlattening_simple_le_geom _ v

/-- **CJZ '18 Proposition 20 Instantiated on Live Koszul Flattenings (`cjz18_prop_20_koszul`):**
Over **every** field `F` (`1 ≤ m₁, b₁, c₁, m₂, b₂, c₂`), the product of the order-`p₁` and
order-`p₂` Koszul flattening ranks bounds the border rank of `outerTensorD (toTensorD T₁) (toTensorD T₂)`
multiplied by `C(m₁ - 1, p₁) * C(m₂ - 1, p₂)`. -/
theorem cjz18_prop_20_koszul {F : Type} [Field F] {m₁ b₁ c₁ m₂ b₂ c₂ : Nat}
    (hm₁ : 1 ≤ m₁) (hb₁ : 1 ≤ b₁) (hc₁ : 1 ≤ c₁)
    (hm₂ : 1 ≤ m₂) (hb₂ : 1 ≤ b₂) (hc₂ : 1 ≤ c₂)
    (p₁ p₂ : Nat) (T₁ : Tensor3 F m₁ b₁ c₁) (T₂ : Tensor3 F m₂ b₂ c₂) :
    (koszulFlattening p₁ T₁).rank * (koszulFlattening p₂ T₂).rank ≤
      borderRankD (outerTensorD (toTensorD T₁) (toTensorD T₂)) *
        (Nat.choose (m₁ - 1) p₁ * Nat.choose (m₂ - 1) p₂) := by
  have h20 := (cjz18_prop_20_tensor3_geom
    (koszulGenFlattening F m₁ b₁ c₁ p₁) (koszulGenFlattening F m₂ b₂ c₂ p₂) T₁ T₂).1
  rw [applyGenFlattening_koszulGenFlattening_toTensorD,
    applyGenFlattening_koszulGenFlattening_toTensorD,
    (koszulGenFlattening_simpleMaxRank_eq hm₁ hb₁ hc₁ p₁).2,
    (koszulGenFlattening_simpleMaxRank_eq hm₂ hb₂ hc₂ p₂).2] at h20
  exact h20

/-! ## Section 6: Explicit `𝔽₂` (`ZMod 2`) Finite-Field Counterexample to Pointwise Max Rank -/

/-- Bijection between `Fin 2 × Fin 2 × Fin 2` and `Fin 3 → Fin 2`. -/
private def fin3Fin2Equiv : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) where
  toFun := fun p j =>
    match j with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  invFun := fun x => (x 0, x 1, x 2)
  left_inv := fun _ => rfl
  right_inv := fun x => by
    funext j
    fin_cases j <;> rfl

/-- Explicit linear generalized flattening on `(ZMod 2)^2 ⊗ (ZMod 2)^2 ⊗ (ZMod 2)^2 → M_{3×3}(ZMod 2)`
mapping `t ↦ diag(t(0,0,0), t(1,1,1), ∑_x t(x))`. Over `ZMod 2` every `F`-rational simple tensor
has rank `≤ 2` (attaining `2`), whereas over `RatFunc (ZMod 2)` the simple tensor
`(1, X) ⊗ (1, X) ⊗ (1, X)` attains rank `3`. -/
def gf2CounterexampleFlattening :
    GenFlattening (ZMod 2) 3 (fun _ : Fin 3 => Fin 2) (Fin 3) (Fin 3) :=
  fun x => Matrix.diagonal fun u : Fin 3 =>
    match u.1 with
    | 0 => if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then (1 : ZMod 2) else 0
    | 1 => if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then (1 : ZMod 2) else 0
    | _ => (1 : ZMod 2)

/-- Closed-form diagonal evaluation of `gf2CounterexampleFlattening` on any simple tensor over any
ring extension `φ : ZMod 2 →+* R`. -/
theorem applyGenFlattening_gf2Counterexample_simple {R : Type} [CommSemiring R]
    (φ : ZMod 2 →+* R) (v : ∀ _ : Fin 3, Fin 2 → R) :
    applyGenFlattening φ gf2CounterexampleFlattening (simpleTensorD v) =
      Matrix.diagonal ![
        v 0 0 * v 1 0 * v 2 0,
        v 0 1 * v 1 1 * v 2 1,
        (v 0 0 + v 0 1) * (v 1 0 + v 1 1) * (v 2 0 + v 2 1)
      ] := by
  have heq : ∀ u w : Fin 3,
      applyGenFlattening φ gf2CounterexampleFlattening (simpleTensorD v) u w =
        Matrix.diagonal ![
          v 0 0 * v 1 0 * v 2 0,
          v 0 1 * v 1 1 * v 2 1,
          (v 0 0 + v 0 1) * (v 1 0 + v 1 1) * (v 2 0 + v 2 1)
        ] u w := by
    intro u w
    simp only [applyGenFlattening, gf2CounterexampleFlattening, simpleTensorD, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases huw : u = w
    · subst huw
      fin_cases u
      · -- u = 0: selects x = (0,0,0)
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (fun _ : Fin 3 => (0 : Fin 2))]
        · simp [Fin.prod_univ_three, mul_assoc]
        · intro x _ hne
          have hnot : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
            rintro ⟨h0, h1, h2⟩
            apply hne
            funext j
            fin_cases j
            · exact h0
            · exact h1
            · exact h2
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- u = 1: selects x = (1,1,1)
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (fun _ : Fin 3 => (1 : Fin 2))]
        · simp [Fin.prod_univ_three, mul_assoc]
        · intro x _ hne
          have hnot : ¬ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) := by
            rintro ⟨h0, h1, h2⟩
            apply hne
            funext j
            fin_cases j
            · exact h0
            · exact h1
            · exact h2
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- u = 2: sums over all x ∈ (Fin 2)^3
        simp only [↓reduceIte, map_one, one_mul]
        rw [← Equiv.sum_comp fin3Fin2Equiv, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, fin3Fin2Equiv, Equiv.coe_fn_mk, Fin.prod_univ_three,
          Fin.sum_univ_two]
        change _ = (v 0 0 + v 0 1) * (v 1 0 + v 1 1) * (v 2 0 + v 2 1)
        ring
    · simp only [huw, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
  ext u w
  exact heq u w

/-- Rank of a diagonal matrix `Matrix.diagonal d : Matrix (Fin n) (Fin n) K` over a field `K`
equals the number of nonzero diagonal entries `(Finset.univ.filter (fun i => d i ≠ 0)).card`. -/
theorem rank_diagonal_eq_card_ne_zero {K : Type*} [Field K] [DecidableEq K] {n : Nat}
    (d : Fin n → K) :
    (Matrix.diagonal d).rank = (Finset.univ.filter (fun i : Fin n => d i ≠ 0)).card := by
  let S := Finset.univ.filter (fun i : Fin n => d i ≠ 0)
  apply le_antisymm
  · -- Upper bound: range is contained in range of linear map `(S → K) →ₗ[K] (Fin n → K)`
    let lift : (S → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun c j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
        map_add' := fun c₁ c₂ => by
          ext j; by_cases hj : j ∈ S <;> simp [hj]
        map_smul' := fun r c => by
          ext j; by_cases hj : j ∈ S <;> simp [hj] }
    have hsub : LinearMap.range (Matrix.diagonal d).mulVecLin ≤ LinearMap.range lift := by
      rintro y ⟨x, rfl⟩
      refine ⟨fun i => d i.1 * x i.1, ?_⟩
      ext j
      simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
        Matrix.mulVec_diagonal]
      by_cases hj : j ∈ S
      · simp [hj]
      · have hdj : d j = 0 := by
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hj, hdj]
    rw [Matrix.rank]
    calc Module.finrank K (LinearMap.range (Matrix.diagonal d).mulVecLin)
        ≤ Module.finrank K (LinearMap.range lift) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank K (S → K) := LinearMap.finrank_range_le lift
      _ = Fintype.card S := Module.finrank_pi K
      _ = S.card := Fintype.card_coe S
  · -- Lower bound: the `S × S` principal submatrix is diagonal with all entries nonzero
    let emb : S → Fin n := fun i => i.1
    have hsub : (Matrix.diagonal d).submatrix emb emb = Matrix.diagonal (fun i : S => d i.1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, emb]
      by_cases h : i = j
      · subst h; simp
      · have hne : i.1 ≠ j.1 := fun h1 => h (Subtype.ext h1)
        simp [h, hne]
    have hdet : ((Matrix.diagonal d).submatrix emb emb).det ≠ 0 := by
      rw [hsub, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (Finset.mem_filter.mp i.2).2
    have hfull := Matrix.rank_of_det_ne_zero hdet
    rw [Fintype.card_coe] at hfull
    calc S.card = ((Matrix.diagonal d).submatrix emb emb).rank := hfull.symm
      _ ≤ (Matrix.diagonal d).rank := Matrix.rank_submatrix_le _ emb emb

/-- Helper: every nonzero element of `ZMod 2` equals `1`. -/
private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- Over `ZMod 2`, `pointwiseSimpleMaxRank gf2CounterexampleFlattening = 2`. -/
theorem gf2Counterexample_pointwiseSimpleMaxRank_eq :
    pointwiseSimpleMaxRank gf2CounterexampleFlattening = 2 := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := exists_simple_rank_eq_pointwiseSimpleMaxRank gf2CounterexampleFlattening
    rw [← hv, applyGenFlattening_gf2Counterexample_simple, rank_diagonal_eq_card_ne_zero]
    let d : Fin 3 → ZMod 2 := ![
      v 0 0 * v 1 0 * v 2 0,
      v 0 1 * v 1 1 * v 2 1,
      (v 0 0 + v 0 1) * (v 1 0 + v 1 1) * (v 2 0 + v 2 1)
    ]
    change (Finset.univ.filter (fun i : Fin 3 => d i ≠ 0)).card ≤ 2
    have hnotall : ∃ i : Fin 3, d i = 0 := by
      by_contra hall
      push Not at hall
      have h0 : v 0 0 * v 1 0 * v 2 0 ≠ 0 := hall 0
      have h1 : v 0 1 * v 1 1 * v 2 1 ≠ 0 := hall 1
      have h2 : (v 0 0 + v 0 1) * (v 1 0 + v 1 1) * (v 2 0 + v 2 1) ≠ 0 := hall 2
      have hv00 : v 0 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
      have hv01 : v 0 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
      have hz00 : v 0 0 = 1 := zmod2_eq_one_of_ne_zero hv00
      have hz01 : v 0 1 = 1 := zmod2_eq_one_of_ne_zero hv01
      have hsum0 : v 0 0 + v 0 1 = 0 := by rw [hz00, hz01]; decide
      rw [hsum0, zero_mul, zero_mul] at h2
      exact h2 rfl
    obtain ⟨i₀, hi₀⟩ := hnotall
    have hss : Finset.univ.filter (fun i : Fin 3 => d i ≠ 0) ⊆ Finset.univ.erase i₀ := by
      intro i hi
      have hne : d i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨fun h => hne (h ▸ hi₀), Finset.mem_univ i⟩
    calc (Finset.univ.filter (fun i : Fin 3 => d i ≠ 0)).card
        ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hss
      _ = 2 := by simp
  · let v : ∀ _ : Fin 3, Fin 2 → ZMod 2 := fun _ a => if a = 0 then 1 else 0
    have hrank : (applyGenFlattening (RingHom.id (ZMod 2))
        gf2CounterexampleFlattening (simpleTensorD v)).rank = 2 := by
      rw [applyGenFlattening_gf2Counterexample_simple, rank_diagonal_eq_card_ne_zero]
      have hcard : (Finset.univ.filter (fun i : Fin 3 =>
          (![v 0 0 * v 1 0 * v 2 0, v 0 1 * v 1 1 * v 2 1,
            (v 0 0 + v 0 1) * (v 1 0 + v 1 1) * (v 2 0 + v 2 1)] : Fin 3 → ZMod 2) i ≠ 0)).card =
          2 := by
        decide
      exact hcard
    calc 2
        = (applyGenFlattening (RingHom.id (ZMod 2))
            gf2CounterexampleFlattening (simpleTensorD v)).rank := hrank.symm
      _ ≤ pointwiseSimpleMaxRank gf2CounterexampleFlattening :=
          rank_applyGenFlattening_simple_le_pointwise gf2CounterexampleFlattening v

/-- Over `RatFunc (ZMod 2)`, `geomSimpleMaxRank gf2CounterexampleFlattening = 3`, witnessed by
the simple tensor `(1, X) ⊗ (1, X) ⊗ (1, X)`. -/
theorem gf2Counterexample_geomSimpleMaxRank_eq :
    geomSimpleMaxRank gf2CounterexampleFlattening = 3 := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := exists_simple_rank_eq_geomSimpleMaxRank gf2CounterexampleFlattening
    rw [← hv]
    simpa [Fintype.card_fin] using
      Matrix.rank_le_card_width
        (applyGenFlattening (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
          gf2CounterexampleFlattening (simpleTensorD v))
  · let v : ∀ _ : Fin 3, Fin 2 → RatFunc (ZMod 2) :=
      fun _ a => if a = 0 then 1 else RatFunc.X
    have h1pX_ne : (1 + RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := by
      have hpoly : (1 + Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h0
        simp [Polynomial.coeff_one] at hc
      have hmap : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (1 + Polynomial.X) =
          (1 + RatFunc.X : RatFunc (ZMod 2)) := by
        rw [map_add, map_one, RatFunc.algebraMap_X]
      rw [← hmap]
      exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hpoly
    have hX_ne : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
    have hdet_ne : (applyGenFlattening (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
        gf2CounterexampleFlattening (simpleTensorD v)).det ≠ 0 := by
      rw [applyGenFlattening_gf2Counterexample_simple, Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        mul_one, one_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hX_ne hX_ne) hX_ne)
        (mul_ne_zero (mul_ne_zero h1pX_ne h1pX_ne) h1pX_ne)
    have hfull : (applyGenFlattening (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
        gf2CounterexampleFlattening (simpleTensorD v)).rank = 3 := by
      simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_ne
    calc 3
        = (applyGenFlattening (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
            gf2CounterexampleFlattening (simpleTensorD v)).rank := hfull.symm
      _ ≤ geomSimpleMaxRank gf2CounterexampleFlattening :=
          rank_applyGenFlattening_simple_le_geom gf2CounterexampleFlattening v

/-- **Finite-Field (`𝔽₂`) Counterexample to Unqualified Pointwise Max-Rank Equality:**
For `gf2CounterexampleFlattening` over `ZMod 2`,
`pointwiseSimpleMaxRank = 2 < 3 = geomSimpleMaxRank`, proving that the `[Infinite F]` hypothesis
in `geomSimpleMaxRank_eq_pointwiseSimpleMaxRank` and `cjz18_lem_19_pointwise` is sharp. -/
theorem cjz18_lem_19_gf2_pointwise_lt_geom :
    pointwiseSimpleMaxRank gf2CounterexampleFlattening = 2 ∧
    geomSimpleMaxRank gf2CounterexampleFlattening = 3 ∧
    pointwiseSimpleMaxRank gf2CounterexampleFlattening <
      geomSimpleMaxRank gf2CounterexampleFlattening := by
  rw [gf2Counterexample_pointwiseSimpleMaxRank_eq, gf2Counterexample_geomSimpleMaxRank_eq]
  exact ⟨rfl, rfl, by omega⟩

end PNP.CJZ18GeneralizedFlatteningMultiplicativity
