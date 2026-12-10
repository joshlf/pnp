/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AFTExplicitOrderThreeTensorRank
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.KoszulFlatteningTensorCore

/-!
# CJZ '18 Degeneration, Restriction, & Quantitative Debordering Core

This module formalizes Sections 1–2 of:

- **Matthias Christandl, Asger Kjærulff Jensen, & Jeroen Zuiddam**, *"Tensor rank is not
  multiplicative under the tensor product"*, *Linear Algebra and its Applications* 543 (2018),
  pp. 125–139, `https://doi.org/10.1016/j.laa.2017.12.020`, preprint `arXiv:1705.09379v4`,
  `https://doi.org/10.48550/arXiv.1705.09379`.

## Main Formalized Results

1. **Outer Tensor Product (`outerTensorD`) vs. Kronecker Product (`kronTensorD`) (`Section 1`):**
   - Defines the outer tensor product
     `outerTensorD : TensorD F k ι → TensorD F ℓ κ → TensorD F (k + ℓ) (Fin.append ι κ)`,
     iterated outer powers `outerPowD`, and axis/mode equivalence invariance.
   - Proves **Proposition 1** (`cjz18_prop_1`, `orderDTensorRank_outer_le`):
     `R(t ⊗ s) ≤ R(t) * R(s)`, together with the Kronecker dominance bound
     `orderDTensorRank_kron_le_outer`: `R(t ⊠ s) ≤ R(t ⊗ s)`.
2. **Restriction `s ≤ t` & Error-Degree Degeneration `t ▷_d^e s` (`Section 2`):**
   - Defines multilinear restriction `TensorRestrictsTo`, unit tensors `unitTensorD F r k`,
     polynomial degeneration `TensorDegeneratesTo t s d e`, and the refined border-rank variants
     `borderRankDegErrD`, `borderRankDegD`, `borderRankErrD`, `borderRankD`.
   - Bridges order-3 degenerations directly to
     `PNP.KoszulFlatteningTensorCore.HasCurveBorderRankLe` and `curveBorderRank` via `toTensorD`
     (`hasBorderRankD_toTensorD_iff_hasCurveBorderRankLe`,
     `borderRankD_toTensorD_eq_curveBorderRank`).
   - Proves **Proposition 4** (multiplicativity of degenerations under `⊗` and `⊠` with additive
     approximation and error degrees), **Proposition 5** (`t ▷_d s → t ▷_d^{kd - d} s` for
     `1 ≤ k`), **Proposition 6** (`R_{d₁ + d₂}^{e₁ + e₂}(s₁ ⊗ s₂) ≤ R_{d₁}^{e₁}(s₁) R_{d₂}^{e₂}(s₂)`),
     and **Proposition 7** (`R_d(s) = R_d^{kd - d}(s)` for `1 ≤ k`).
3. **Repaired Lagrange Debordering, Small-Field Debordering, & Asymptotic Corollaries (`Section 3`):**
   - **Theorem 8 (`cjz18_theorem_8`):** Over any field `F` with `|F| ≥ e + 2`, `t ▷_d^e s` implies
     `t ⊠ T_{e+1}(k) ≥ s` (hence `R(s) ≤ (e + 1) R(t)`). This corrects the published proof slip in
     which `β_j` was applied to every leg `B_i` (`i = 1..k`, yielding `β_j^k` instead of `β_j`):
     here `β_j α_j^{-d}` is placed strictly on leg `0` while legs `1..k-1` omit `β_j`.
   - **Remark 9 (`cjz18_remark_9`):** Characteristic-free debordering over **every** commutative
     ring/field (including `𝔽₂`) via `chiTensorD F d k`: `t ▷_d^e s` implies
     `t ⊠ χ_d(k) ≥ s`, `t ⊠ T_{C(k + d - 1, d)}(k) ≥ s`, and
     `R(s) ≤ Nat.choose (k + d - 1) d * R(t)`.
   - **Corollaries 10, 11, & 12 (`cjz18_cor_10`, `cjz18_cor_11`, `cjz18_cor_12`):** Multi-factor
     debordering, outer-power bounds `R(s^{\otimes n}) ≤ (n e + 1) R_e(s)^n`, and Fekete
     asymptotic outer-rank limits `lim R(s^{\otimes n})^{1/n} = lim \underline{R}(s^{\otimes n})^{1/n}`
     over any `[Infinite F]`, yielding strict non-multiplicativity whenever `\underline{R}(s) < R(s)`.
-/

set_option autoImplicit false

namespace PNP.CJZ18TensorDegenerationAndDeborderingCore

open scoped BigOperators Topology
open Filter Set
open PNP.AFTExplicitOrderThreeTensorRank
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.KoszulFlatteningTensorCore
open PNP.HK71BilinearTensorRankCore

universe u v w

/-! ## Section 1: Dependent `Fin.append` Utilities, Outer Tensor Product, & Proposition 1 -/

/-- Explicit `Fintype` builder on each fiber of `Fin.append ι κ`. -/
@[instance_reducible] def fintypeFinAppend {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (hι : ∀ i, Fintype (ι i)) (hκ : ∀ j, Fintype (κ j)) :
    ∀ m : Fin (k + ℓ), Fintype (Fin.append ι κ m) :=
  Fin.addCases
    (motive := fun m => Fintype (Fin.append ι κ m))
    (fun i => (Fin.append_left ι κ i).symm ▸ hι i)
    (fun j => (Fin.append_right ι κ j).symm ▸ hκ j)

/-- `Fintype` instance on each fiber of `Fin.append ι κ`. -/
instance instFintypeFinAppend {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    [hι : ∀ i, Fintype (ι i)] [hκ : ∀ j, Fintype (κ j)] :
    ∀ m : Fin (k + ℓ), Fintype (Fin.append ι κ m) :=
  fintypeFinAppend hι hκ

/-- Extract the left `Fin k`-indexed coordinates from a dependent tuple on `Fin.append ι κ`. -/
def splitLeft {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (x : ∀ m : Fin (k + ℓ), Fin.append ι κ m) : ∀ i : Fin k, ι i :=
  fun i => cast (Fin.append_left ι κ i) (x (Fin.castAdd ℓ i))

/-- Extract the right `Fin ℓ`-indexed coordinates from a dependent tuple on `Fin.append ι κ`. -/
def splitRight {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (x : ∀ m : Fin (k + ℓ), Fin.append ι κ m) : ∀ j : Fin ℓ, κ j :=
  fun j => cast (Fin.append_right ι κ j) (x (Fin.natAdd k j))

/-- Combine a `Fin k`-indexed tuple and a `Fin ℓ`-indexed tuple into a dependent tuple on
`Fin.append ι κ`. -/
def joinDep {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (x₁ : ∀ i : Fin k, ι i) (x₂ : ∀ j : Fin ℓ, κ j) :
    ∀ m : Fin (k + ℓ), Fin.append ι κ m :=
  Fin.addCases
    (motive := fun m => Fin.append ι κ m)
    (fun i => cast (Fin.append_left ι κ i).symm (x₁ i))
    (fun j => cast (Fin.append_right ι κ j).symm (x₂ j))

/-- Left projection of `joinDep x₁ x₂` recovers `x₁`. -/
@[simp] theorem splitLeft_joinDep {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (x₁ : ∀ i : Fin k, ι i) (x₂ : ∀ j : Fin ℓ, κ j) :
    splitLeft (joinDep x₁ x₂) = x₁ := by
  funext i; simp [splitLeft, joinDep]

/-- Right projection of `joinDep x₁ x₂` recovers `x₂`. -/
@[simp] theorem splitRight_joinDep {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (x₁ : ∀ i : Fin k, ι i) (x₂ : ∀ j : Fin ℓ, κ j) :
    splitRight (joinDep x₁ x₂) = x₂ := by
  funext j; simp [splitRight, joinDep]

/-- Joining `splitLeft x` and `splitRight x` recovers `x`. -/
@[simp] theorem joinDep_split {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (x : ∀ m : Fin (k + ℓ), Fin.append ι κ m) :
    joinDep (splitLeft x) (splitRight x) = x := by
  funext m
  refine Fin.addCases
    (motive := fun m => joinDep (splitLeft x) (splitRight x) m = x m) ?_ ?_ m
  · intro i; simp [joinDep, splitLeft]
  · intro j; simp [joinDep, splitRight]

/-- Explicit bijection between dependent tuples on `Fin.append ι κ` and pairs of tuples on `ι` and
`κ`. -/
def splitAppendEquiv {k ℓ : Nat} (ι : Fin k → Type u) (κ : Fin ℓ → Type u) :
    (∀ m : Fin (k + ℓ), Fin.append ι κ m) ≃ ((∀ i : Fin k, ι i) × (∀ j : Fin ℓ, κ j)) where
  toFun := fun x => (splitLeft x, splitRight x)
  invFun := fun p => joinDep p.1 p.2
  left_inv := joinDep_split
  right_inv := fun p => Prod.ext (splitLeft_joinDep p.1 p.2) (splitRight_joinDep p.1 p.2)

/-- Combine per-leg factor families `f₁ : ∀ i, ι i → R` and `f₂ : ∀ j, κ j → R` onto
`Fin.append ι κ`. -/
def appendFactors {R : Type*} {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (f₁ : ∀ i : Fin k, ι i → R) (f₂ : ∀ j : Fin ℓ, κ j → R) :
    ∀ m : Fin (k + ℓ), Fin.append ι κ m → R :=
  Fin.addCases
    (motive := fun m => Fin.append ι κ m → R)
    (fun i a => f₁ i (cast (Fin.append_left ι κ i) a))
    (fun j b => f₂ j (cast (Fin.append_right ι κ j) b))

/-- Evaluation of `appendFactors` on a left leg `Fin.castAdd ℓ i`. -/
@[simp] theorem appendFactors_castAdd {R : Type*} {k ℓ : Nat} {ι : Fin k → Type u}
    {κ : Fin ℓ → Type u} (f₁ : ∀ i : Fin k, ι i → R) (f₂ : ∀ j : Fin ℓ, κ j → R)
    (i : Fin k) (a : Fin.append ι κ (Fin.castAdd ℓ i)) :
    appendFactors f₁ f₂ (Fin.castAdd ℓ i) a = f₁ i (cast (Fin.append_left ι κ i) a) := by
  simp [appendFactors]

/-- Evaluation of `appendFactors` on a right leg `Fin.natAdd k j`. -/
@[simp] theorem appendFactors_natAdd {R : Type*} {k ℓ : Nat} {ι : Fin k → Type u}
    {κ : Fin ℓ → Type u} (f₁ : ∀ i : Fin k, ι i → R) (f₂ : ∀ j : Fin ℓ, κ j → R)
    (j : Fin ℓ) (b : Fin.append ι κ (Fin.natAdd k j)) :
    appendFactors f₁ f₂ (Fin.natAdd k j) b = f₂ j (cast (Fin.append_right ι κ j) b) := by
  simp [appendFactors]

/-- Product of `appendFactors f₁ f₂` over `Fin (k + ℓ)` splits into the product of `f₁` and `f₂`. -/
theorem prod_appendFactors {R : Type*} [CommMonoid R] {k ℓ : Nat} {ι : Fin k → Type u}
    {κ : Fin ℓ → Type u} (f₁ : ∀ i : Fin k, ι i → R) (f₂ : ∀ j : Fin ℓ, κ j → R)
    (x : ∀ m : Fin (k + ℓ), Fin.append ι κ m) :
    (∏ m : Fin (k + ℓ), appendFactors f₁ f₂ m (x m)) =
      (∏ i : Fin k, f₁ i (splitLeft x i)) * (∏ j : Fin ℓ, f₂ j (splitRight x j)) := by
  rw [Fin.prod_univ_add]
  simp [splitLeft, splitRight]

/-- **Outer Tensor Product (`outerTensorD`):** Given a `k`-tensor `t : TensorD F k ι` and an
`ℓ`-tensor `s : TensorD F ℓ κ`, forms the `(k + ℓ)`-tensor `t ⊗ s : TensorD F (k + ℓ) (Fin.append ι κ)`
defined by `(t ⊗ s)(x) = t(splitLeft x) * s(splitRight x)`. Distinct from the order-preserving
Kronecker product `kronTensorD` (`⊠`). -/
def outerTensorD {F : Type*} [Mul F] {k ℓ : Nat} {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    (t : TensorD F k ι) (s : TensorD F ℓ κ) : TensorD F (k + ℓ) (Fin.append ι κ) :=
  fun x => t (splitLeft x) * s (splitRight x)

/-- Evaluation of `outerTensorD` on `joinDep x₁ x₂`. -/
@[simp] theorem outerTensorD_joinDep {F : Type*} [Mul F] {k ℓ : Nat} {ι : Fin k → Type u}
    {κ : Fin ℓ → Type u} (t : TensorD F k ι) (s : TensorD F ℓ κ)
    (x₁ : ∀ i : Fin k, ι i) (x₂ : ∀ j : Fin ℓ, κ j) :
    outerTensorD t s (joinDep x₁ x₂) = t x₁ * s x₂ := by
  simp [outerTensorD]

/-- **Outer Tensor Product Submultiplicativity (`hasTensorDDecomp_outer`):**
If `t` has rank `≤ r₁` and `s` has rank `≤ r₂`, then `outerTensorD t s` has rank `≤ r₁ * r₂`. -/
theorem hasTensorDDecomp_outer {F : Type*} [CommSemiring F] {k ℓ r₁ r₂ : Nat}
    {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    {t : TensorD F k ι} {s : TensorD F ℓ κ}
    (h₁ : HasTensorDDecomp t r₁) (h₂ : HasTensorDDecomp s r₂) :
    HasTensorDDecomp (outerTensorD t s) (r₁ * r₂) := by
  obtain ⟨D₁⟩ := h₁
  obtain ⟨D₂⟩ := h₂
  refine ⟨⟨fun a => D₁.coeff (finProdFinEquiv.symm a).1 * D₂.coeff (finProdFinEquiv.symm a).2,
    fun a => appendFactors (D₁.factors (finProdFinEquiv.symm a).1)
      (D₂.factors (finProdFinEquiv.symm a).2),
    fun x => ?_⟩⟩
  simp only [outerTensorD]
  rw [D₁.decomp (splitLeft x), D₂.decomp (splitRight x)]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  simp only [Equiv.symm_apply_apply, prod_appendFactors]
  ring

/-- **CJZ '18 Proposition 1 (`orderDTensorRank_outer_le`):**
Tensor rank is submultiplicative under the outer tensor product:
`R(t ⊗ s) ≤ R(t) * R(s)` over every commutative semiring `F`. -/
theorem orderDTensorRank_outer_le {F : Type*} [CommSemiring F] {k ℓ : Nat}
    {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    (t : TensorD F k ι) (s : TensorD F ℓ κ) :
    orderDTensorRank (outerTensorD t s) ≤ orderDTensorRank t * orderDTensorRank s := by
  rw [orderDTensorRank_le_iff]
  exact hasTensorDDecomp_outer
    (hasTensorDDecomp_orderDTensorRank t) (hasTensorDDecomp_orderDTensorRank s)

/-- Alias for `orderDTensorRank_outer_le` matching CJZ '18 Proposition 1. -/
theorem cjz18_prop_1 {F : Type*} [CommSemiring F] {k ℓ : Nat}
    {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    (t : TensorD F k ι) (s : TensorD F ℓ κ) :
    orderDTensorRank (outerTensorD t s) ≤ orderDTensorRank t * orderDTensorRank s :=
  orderDTensorRank_outer_le t s

/-- Any rank-`r` decomposition of the outer tensor product `outerTensorD t s` induces a rank-`r`
decomposition of the Kronecker product `kronTensorD t s` by pairing corresponding leg factors. -/
theorem hasTensorDDecomp_kron_of_outer {F : Type*} [CommSemiring F] {k r : Nat}
    {ι κ : Fin k → Type u} {t : TensorD F k ι} {s : TensorD F k κ}
    (h : HasTensorDDecomp (outerTensorD t s) r) :
    HasTensorDDecomp (kronTensorD t s) r := by
  obtain ⟨D⟩ := h
  refine ⟨⟨D.coeff,
    fun a j p =>
      D.factors a (Fin.castAdd k j) (cast (Fin.append_left ι κ j).symm p.1) *
        D.factors a (Fin.natAdd k j) (cast (Fin.append_right ι κ j).symm p.2),
    fun x => ?_⟩⟩
  have hx := D.decomp (joinDep (fun j => (x j).1) (fun j => (x j).2))
  simp only [outerTensorD_joinDep] at hx
  change t (fun j => (x j).1) * s (fun j => (x j).2) = _
  rw [hx]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Fin.prod_univ_add, Finset.prod_mul_distrib]
  simp [joinDep]

/-- **Kronecker vs. Outer Rank Dominance (`orderDTensorRank_kron_le_outer`):**
For any two `k`-tensors `t, s`, `R(t ⊠ s) ≤ R(t ⊗ s)`. Consequently, strict non-multiplicativity
for the outer tensor product `R(t ⊗ s) < R(t) R(s)` immediately implies strict non-multiplicativity
for the Kronecker product `R(t ⊠ s) < R(t) R(s)`. -/
theorem orderDTensorRank_kron_le_outer {F : Type*} [CommSemiring F] {k : Nat}
    {ι κ : Fin k → Type u} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    (t : TensorD F k ι) (s : TensorD F k κ) :
    orderDTensorRank (kronTensorD t s) ≤ orderDTensorRank (outerTensorD t s) := by
  rw [orderDTensorRank_le_iff]
  exact hasTensorDDecomp_kron_of_outer (hasTensorDDecomp_orderDTensorRank (outerTensorD t s))

/-- Helper: dependent function application at equal indices yields heterogeneous equality. -/
private theorem dep_app_heq {α : Type*} {P : α → Type*} (f : ∀ a, P a) {a b : α} (h : a = b) :
    f a ≍ f b := by
  subst h; rfl

/-- Cast-free axis-and-mode equivalence invariance for `HasTensorDDecomp`: if `σ : Fin d' ≃ Fin d`
and `e : ∀ j, ι' j ≃ ι (σ j)` identify `t'` with `t` via `t' (fun j => (e j).symm (x (σ j))) = t x`,
then `HasTensorDDecomp t' r ↔ HasTensorDDecomp t r`. -/
theorem hasTensorDDecomp_of_modeEquiv {F : Type*} [CommSemiring F] {d d' r : Nat}
    {ι : Fin d → Type u} {ι' : Fin d' → Type v}
    (σ : Fin d' ≃ Fin d) (e : ∀ j : Fin d', ι' j ≃ ι (σ j))
    (t : TensorD F d ι) (t' : TensorD F d' ι')
    (heq : ∀ x : ∀ i : Fin d, ι i, t' (fun j => (e j).symm (x (σ j))) = t x) :
    HasTensorDDecomp t' r ↔ HasTensorDDecomp t r := by
  constructor
  · rintro ⟨D⟩
    refine ⟨⟨D.coeff, fun a i u => D.factors a (σ.symm i)
        ((e (σ.symm i)).symm (cast (congrArg ι (σ.apply_symm_apply i).symm) u)), fun x => ?_⟩⟩
    rw [← heq x, D.decomp]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← Equiv.prod_comp σ.symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    have h1 : cast (congrArg ι (σ.apply_symm_apply i).symm) (x i) ≍ x i := cast_heq _ _
    have h2 : x (σ (σ.symm i)) ≍ x i := dep_app_heq x (σ.apply_symm_apply i)
    exact eq_of_heq (h2.trans h1.symm)
  · rintro ⟨D⟩
    refine ⟨⟨D.coeff, fun a j u => D.factors a (σ j) (e j u), fun y => ?_⟩⟩
    let x : ∀ i : Fin d, ι i := fun i =>
      cast (congrArg ι (σ.apply_symm_apply i)) (e (σ.symm i) (y (σ.symm i)))
    have hy : (fun j : Fin d' => (e j).symm (x (σ j))) = y := by
      funext j
      apply (e j).injective
      rw [Equiv.apply_symm_apply]
      apply eq_of_heq
      have h1 : x (σ j) ≍ e (σ.symm (σ j)) (y (σ.symm (σ j))) := cast_heq _ _
      exact h1.trans (by rw [σ.symm_apply_apply j])
    rw [← hy, heq x, D.decomp x]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hx : x (σ j) = e j (y j) := by
      have h := congrFun hy j
      exact (e j).symm.injective (by rw [h, Equiv.symm_apply_apply])
    rw [hx, hy]

/-- Axis-and-mode equivalence preserves exact `orderDTensorRank`. -/
theorem orderDTensorRank_of_modeEquiv {F : Type*} [CommSemiring F] {d d' : Nat}
    {ι : Fin d → Type u} {ι' : Fin d' → Type v}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (ι' j)]
    (σ : Fin d' ≃ Fin d) (e : ∀ j : Fin d', ι' j ≃ ι (σ j))
    (t : TensorD F d ι) (t' : TensorD F d' ι')
    (heq : ∀ x : ∀ i : Fin d, ι i, t' (fun j => (e j).symm (x (σ j))) = t x) :
    orderDTensorRank t' = orderDTensorRank t := by
  apply le_antisymm
  · rw [orderDTensorRank_le_iff, hasTensorDDecomp_of_modeEquiv σ e t t' heq]
    exact hasTensorDDecomp_orderDTensorRank t
  · rw [orderDTensorRank_le_iff, ← hasTensorDDecomp_of_modeEquiv σ e t t' heq]
    exact hasTensorDDecomp_orderDTensorRank t'

/-- Mode index family for the `n`-th outer tensor power `t^{\otimes n}` of a `k`-tensor with
mode index family `ι : Fin k → Type u`. -/
def outerPowIdx {k : Nat} (ι : Fin k → Type u) : (n : Nat) → Fin (k * n) → Type u
  | 0 => Fin.elim0
  | n + 1 => Fin.append (outerPowIdx ι n) ι

/-- Explicit `Fintype` builder on every mode of `outerPowIdx ι n`. -/
@[instance_reducible] def fintypeOuterPowIdx {k : Nat} {ι : Fin k → Type u} (hι : ∀ i, Fintype (ι i)) :
    ∀ (n : Nat) (m : Fin (k * n)), Fintype (outerPowIdx ι n m)
  | 0, m => Fin.elim0 m
  | n + 1, m => fintypeFinAppend (fintypeOuterPowIdx hι n) hι m

/-- `Fintype` instance on every mode of `outerPowIdx ι n`. -/
instance instFintypeOuterPowIdx {k : Nat} {ι : Fin k → Type u} [hι : ∀ i, Fintype (ι i)] :
    ∀ (n : Nat) (m : Fin (k * n)), Fintype (outerPowIdx ι n m) :=
  fintypeOuterPowIdx hι

/-- Iterated `n`-th outer tensor power `t^{\otimes n}` of `t : TensorD F k ι`. -/
def outerPowD {F : Type*} [CommSemiring F] {k : Nat} {ι : Fin k → Type u}
    (t : TensorD F k ι) : (n : Nat) → TensorD F (k * n) (outerPowIdx ι n)
  | 0 => fun _ => 1
  | n + 1 => outerTensorD (outerPowD t n) t

/-- `outerPowD t 0` has rank `≤ 1`. -/
theorem hasTensorDDecomp_outerPowD_zero {F : Type*} [CommSemiring F] {k : Nat}
    {ι : Fin k → Type u} (t : TensorD F k ι) :
    HasTensorDDecomp (outerPowD t 0) 1 :=
  ⟨⟨fun _ => 1, fun _ j => Fin.elim0 j, fun _ => by simp [outerPowD]⟩⟩

/-- Canonical mode-index equivalence relating `outerPowD t (p + q)` and
`outerTensorD (outerPowD t p) (outerPowD t q)` via `finCongr (Nat.mul_add k p q)`. -/
theorem exists_modeEquiv_outerPowD_add {F : Type*} [CommSemiring F] {k : Nat} {ι : Fin k → Type u}
    (t : TensorD F k ι) (p q : Nat) :
    ∃ e : ∀ j : Fin (k * (p + q)), outerPowIdx ι (p + q) j ≃
        Fin.append (outerPowIdx ι p) (outerPowIdx ι q) (finCongr (Nat.mul_add k p q) j),
      ∀ x : ∀ i : Fin (k * p + k * q), Fin.append (outerPowIdx ι p) (outerPowIdx ι q) i,
        outerPowD t (p + q) (fun j => (e j).symm (x (finCongr (Nat.mul_add k p q) j))) =
          outerTensorD (outerPowD t p) (outerPowD t q) x := by
  induction q with
  | zero =>
      let e0 : ∀ j : Fin (k * (p + 0)), outerPowIdx ι (p + 0) j ≃
          Fin.append (outerPowIdx ι p) (outerPowIdx ι 0) (finCongr (Nat.mul_add k p 0) j) :=
        fun j =>
          have h1 : finCongr (Nat.mul_add k p 0) j = Fin.castAdd (k * 0) j := Fin.ext (by simp)
          Equiv.cast ((Fin.append_left (outerPowIdx ι p) (outerPowIdx ι 0) j).symm.trans
            (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι 0)) h1.symm))
      refine ⟨e0, fun x => ?_⟩
      simp only [Nat.add_zero, outerPowD, outerTensorD, mul_one]
      congr 1
  | succ q ihq =>
      obtain ⟨e_q, hEq_q⟩ := ihq
      have hadd : k * (p + (q + 1)) = k * p + k * (q + 1) := Nat.mul_add k p (q + 1)
      let e_mid : ∀ u : Fin (k * p + k * q),
          Fin.append (outerPowIdx ι p) (outerPowIdx ι q) u ≃
            Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))
              (finCongr hadd (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm u))) :=
        Fin.addCases
          (motive := fun u =>
            Fin.append (outerPowIdx ι p) (outerPowIdx ι q) u ≃
              Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))
                (finCongr hadd (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm u))))
          (fun u₁ =>
            have h1 : finCongr hadd
                (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm (Fin.castAdd (k * q) u₁))) =
                Fin.castAdd (k * (q + 1)) u₁ := Fin.ext (by simp)
            Equiv.cast ((Fin.append_left (outerPowIdx ι p) (outerPowIdx ι q) u₁).trans
              ((Fin.append_left (outerPowIdx ι p) (outerPowIdx ι (q + 1)) u₁).symm.trans
                (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))) h1.symm))))
          (fun u₂ =>
            have h2 : finCongr hadd
                (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm (Fin.natAdd (k * p) u₂))) =
                Fin.natAdd (k * p) (Fin.castAdd k u₂) := Fin.ext (by simp)
            Equiv.cast ((Fin.append_right (outerPowIdx ι p) (outerPowIdx ι q) u₂).trans
              (((Fin.append_right (outerPowIdx ι p) (outerPowIdx ι (q + 1)) (Fin.castAdd k u₂)).trans
                (Fin.append_left (outerPowIdx ι q) ι u₂)).symm.trans
                (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))) h2.symm))))
      let e_succ : ∀ j : Fin (k * (p + (q + 1))),
          outerPowIdx ι (p + (q + 1)) j ≃
            Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1)) (finCongr hadd j) :=
        Fin.addCases
          (motive := fun j =>
            outerPowIdx ι (p + (q + 1)) j ≃
              Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1)) (finCongr hadd j))
          (fun i =>
            (Equiv.cast (Fin.append_left (outerPowIdx ι (p + q)) ι i)).trans
              ((e_q i).trans
                ((e_mid (finCongr (Nat.mul_add k p q) i)).trans
                  (Equiv.cast (congrArg
                    (fun t => Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))
                      (finCongr hadd (Fin.castAdd k t)))
                    (Equiv.symm_apply_apply (finCongr (Nat.mul_add k p q)) i))))))
          (fun j =>
            have h3 : finCongr hadd (Fin.natAdd (k * (p + q)) j) =
                Fin.natAdd (k * p) (Fin.natAdd (k * q) j) :=
              Fin.ext (by simp [Nat.mul_add, Nat.add_assoc])
            Equiv.cast ((Fin.append_right (outerPowIdx ι (p + q)) ι j).trans
              (((Fin.append_right (outerPowIdx ι p) (outerPowIdx ι (q + 1)) (Fin.natAdd (k * q) j)).trans
                (Fin.append_right (outerPowIdx ι q) ι j)).symm.trans
                (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))) h3.symm))))
      refine ⟨e_succ, fun x => ?_⟩
      let xPQ : ∀ u : Fin (k * p + k * q), Fin.append (outerPowIdx ι p) (outerPowIdx ι q) u :=
        joinDep (splitLeft x) (splitLeft (splitRight x))
      have he_left : ∀ i : Fin (k * (p + q)),
          e_succ (Fin.castAdd k i) =
            (Equiv.cast (Fin.append_left (outerPowIdx ι (p + q)) ι i)).trans
              ((e_q i).trans
                ((e_mid (finCongr (Nat.mul_add k p q) i)).trans
                  (Equiv.cast (congrArg
                    (fun t => Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))
                      (finCongr hadd (Fin.castAdd k t)))
                    (Equiv.symm_apply_apply (finCongr (Nat.mul_add k p q)) i))))) :=
        fun i => Fin.addCases_left
          (motive := fun j : Fin (k * (p + q) + k) =>
            outerPowIdx ι (p + (q + 1)) j ≃
              Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1)) (finCongr hadd j)) i
      have he_right : ∀ j : Fin k,
          e_succ (Fin.natAdd (k * (p + q)) j) =
            Equiv.cast ((Fin.append_right (outerPowIdx ι (p + q)) ι j).trans
              (((Fin.append_right (outerPowIdx ι p) (outerPowIdx ι (q + 1)) (Fin.natAdd (k * q) j)).trans
                (Fin.append_right (outerPowIdx ι q) ι j)).symm.trans
                (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1)))
                  (Fin.ext (by simp [Nat.mul_add, Nat.add_assoc]) :
                    finCongr hadd (Fin.natAdd (k * (p + q)) j) =
                      Fin.natAdd (k * p) (Fin.natAdd (k * q) j)).symm))) :=
        fun j => Fin.addCases_right
          (motive := fun j : Fin (k * (p + q) + k) =>
            outerPowIdx ι (p + (q + 1)) j ≃
              Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1)) (finCongr hadd j)) j
      have hleft :
          splitLeft (fun j : Fin (k * (p + (q + 1))) => (e_succ j).symm (x (finCongr hadd j))) =
          fun i : Fin (k * (p + q)) => (e_q i).symm (xPQ (finCongr (Nat.mul_add k p q) i)) := by
        funext i
        have hstep : ∀ u : Fin (k * p + k * q),
            (e_mid u).symm
              (x (finCongr hadd (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm u)))) =
            xPQ u := by
          intro u
          refine Fin.addCases
            (motive := fun u =>
              (e_mid u).symm
                (x (finCongr hadd (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm u)))) =
              xPQ u) ?_ ?_ u
          · intro u₁
            have h1 : (e_mid (Fin.castAdd (k * q) u₁)).symm
                (x (finCongr hadd (Fin.castAdd k
                  ((finCongr (Nat.mul_add k p q)).symm (Fin.castAdd (k * q) u₁))))) ≍
                x (finCongr hadd (Fin.castAdd k
                  ((finCongr (Nat.mul_add k p q)).symm (Fin.castAdd (k * q) u₁)))) := by
              simp only [e_mid, Fin.addCases_left]
              exact cast_heq _ _
            have h2 : finCongr hadd (Fin.castAdd k
                ((finCongr (Nat.mul_add k p q)).symm (Fin.castAdd (k * q) u₁))) =
                Fin.castAdd (k * (q + 1)) u₁ := Fin.ext (by simp)
            have h3 : xPQ (Fin.castAdd (k * q) u₁) ≍ x (Fin.castAdd (k * (q + 1)) u₁) := by
              simp only [xPQ, joinDep, Fin.addCases_left, splitLeft]
              exact (cast_heq _ _).trans (cast_heq _ _)
            exact eq_of_heq (h1.trans ((dep_app_heq x h2).trans h3.symm))
          · intro u₂
            have h1 : (e_mid (Fin.natAdd (k * p) u₂)).symm
                (x (finCongr hadd (Fin.castAdd k
                  ((finCongr (Nat.mul_add k p q)).symm (Fin.natAdd (k * p) u₂))))) ≍
                x (finCongr hadd (Fin.castAdd k
                  ((finCongr (Nat.mul_add k p q)).symm (Fin.natAdd (k * p) u₂)))) := by
              simp only [e_mid, Fin.addCases_right]
              exact cast_heq _ _
            have h2 : finCongr hadd (Fin.castAdd k
                ((finCongr (Nat.mul_add k p q)).symm (Fin.natAdd (k * p) u₂))) =
                Fin.natAdd (k * p) (Fin.castAdd k u₂) := Fin.ext (by simp)
            have h3 : xPQ (Fin.natAdd (k * p) u₂) ≍ x (Fin.natAdd (k * p) (Fin.castAdd k u₂)) := by
              simp only [xPQ, joinDep, Fin.addCases_right, splitLeft, splitRight]
              exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))
            exact eq_of_heq (h1.trans ((dep_app_heq x h2).trans h3.symm))
        let u := finCongr (Nat.mul_add k p q) i
        have hu_eq : finCongr hadd (Fin.castAdd k i) =
            finCongr hadd (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm u)) :=
          congrArg (fun t => finCongr hadd (Fin.castAdd k t))
            (Equiv.symm_apply_apply (finCongr (Nat.mul_add k p q)) i).symm
        have hcast_eq :
            cast (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))) hu_eq)
              (x (finCongr hadd (Fin.castAdd k i))) =
            x (finCongr hadd (Fin.castAdd k ((finCongr (Nat.mul_add k p q)).symm u))) :=
          eq_of_heq ((cast_heq _ _).trans (dep_app_heq x hu_eq))
        have hsimp :
            splitLeft (fun j : Fin (k * (p + (q + 1))) => (e_succ j).symm (x (finCongr hadd j))) i =
            (e_q i).symm ((e_mid u).symm
              (cast (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))) hu_eq)
                (x (finCongr hadd (Fin.castAdd k i))))) := by
          have hval : (e_succ (Fin.castAdd k i)).symm (x (finCongr hadd (Fin.castAdd k i))) =
              cast (Fin.append_left (outerPowIdx ι (p + q)) ι i).symm
                ((e_q i).symm ((e_mid u).symm
                  (cast (congrArg (Fin.append (outerPowIdx ι p) (outerPowIdx ι (q + 1))) hu_eq)
                    (x (finCongr hadd (Fin.castAdd k i)))))) := by
            rw [he_left i]; rfl
          change cast (Fin.append_left (outerPowIdx ι (p + q)) ι i)
            ((e_succ (Fin.castAdd k i)).symm (x (finCongr hadd (Fin.castAdd k i)))) = _
          rw [hval]
          exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
        rw [hsimp, hcast_eq, hstep u]
      have hright :
          splitRight (fun j : Fin (k * (p + (q + 1))) => (e_succ j).symm (x (finCongr hadd j))) =
          splitRight (splitRight x) := by
        funext j
        have h1 : splitRight (fun m => (e_succ m).symm (x (finCongr hadd m))) j ≍
            x (finCongr hadd (Fin.natAdd (k * (p + q)) j)) := by
          change cast (Fin.append_right (outerPowIdx ι (p + q)) ι j)
            ((e_succ (Fin.natAdd (k * (p + q)) j)).symm
              (x (finCongr hadd (Fin.natAdd (k * (p + q)) j)))) ≍ _
          rw [he_right j]
          exact (cast_heq _ _).trans (cast_heq _ _)
        have h2 : finCongr hadd (Fin.natAdd (k * (p + q)) j) =
            Fin.natAdd (k * p) (Fin.natAdd (k * q) j) :=
          Fin.ext (by simp [Nat.mul_add, Nat.add_assoc])
        have h3 : splitRight (splitRight x) j ≍ x (Fin.natAdd (k * p) (Fin.natAdd (k * q) j)) := by
          simp only [splitRight]
          exact (cast_heq _ _).trans (cast_heq _ _)
        exact eq_of_heq (h1.trans ((dep_app_heq x h2).trans h3.symm))
      change outerTensorD (outerPowD t (p + q)) t _ =
        outerTensorD (outerPowD t p) (outerTensorD (outerPowD t q) t) x
      simp only [outerTensorD, hleft, hright, hEq_q xPQ]
      simp only [xPQ, splitLeft_joinDep, splitRight_joinDep, mul_assoc]
      rfl

/-- `outerPowD t 1` has the same exact rank as `t`. -/
theorem orderDTensorRank_outerPowD_one {F : Type*} [CommSemiring F] {k : Nat}
    {ι : Fin k → Type u} [∀ i, Fintype (ι i)] (t : TensorD F k ι) :
    orderDTensorRank (outerPowD t 1) = orderDTensorRank t := by
  let σ : Fin (k * 1) ≃ Fin k := finCongr (Nat.mul_one k)
  let e : ∀ j : Fin (k * 1), outerPowIdx ι 1 j ≃ ι (σ j) := fun j =>
    have hj : j = Fin.natAdd (k * 0) (σ j) := Fin.ext (by simp [σ])
    Equiv.cast ((congrArg (outerPowIdx ι 1) hj).trans (Fin.append_right (outerPowIdx ι 0) ι (σ j)))
  refine orderDTensorRank_of_modeEquiv σ e t (outerPowD t 1) fun x => ?_
  simp only [outerPowD, outerTensorD, one_mul]
  congr 1
  funext i
  have h1 : splitRight (fun j => (e j).symm (x (σ j))) i ≍ x (σ (Fin.natAdd (k * 0) i)) := by
    simp only [splitRight, e]
    exact (cast_heq _ _).trans (cast_heq _ _)
  have h2 : σ (Fin.natAdd (k * 0) i) = i := Fin.ext (by simp [σ])
  exact eq_of_heq (h1.trans (dep_app_heq x h2))

/-- `outerPowD t 2` has the same exact rank as `outerTensorD t t`. -/
theorem orderDTensorRank_outerPowD_two {F : Type*} [CommSemiring F] {k : Nat}
    {ι : Fin k → Type u} [∀ i, Fintype (ι i)] (t : TensorD F k ι) :
    orderDTensorRank (outerPowD t 2) = orderDTensorRank (outerTensorD t t) := by
  have hk2 : k * 2 = k + k := by ring
  let σ : Fin (k * 2) ≃ Fin (k + k) := finCongr hk2
  let e : ∀ j : Fin (k * 2), outerPowIdx ι 2 j ≃ Fin.append ι ι (σ j) :=
    Fin.addCases
      (motive := fun j : Fin (k * 1 + k) => outerPowIdx ι 2 j ≃ Fin.append ι ι (σ j))
      (fun i =>
        let i' : Fin k := finCongr (Nat.mul_one k) i
        have hi : i = Fin.natAdd (k * 0) i' := Fin.ext (by simp [i'])
        have hσ : σ (Fin.castAdd k i) = Fin.castAdd k i' := Fin.ext (by simp [σ, i'])
        Equiv.cast ((Fin.append_left (outerPowIdx ι 1) ι i).trans
          ((congrArg (outerPowIdx ι 1) hi).trans
            ((Fin.append_right (outerPowIdx ι 0) ι i').trans
              ((Fin.append_left ι ι i').symm.trans (congrArg (Fin.append ι ι) hσ.symm))))))
      (fun i =>
        have hσ : σ (Fin.natAdd (k * 1) i) = Fin.natAdd k i := Fin.ext (by simp [σ]; omega)
        Equiv.cast ((Fin.append_right (outerPowIdx ι 1) ι i).trans
          ((Fin.append_right ι ι i).symm.trans (congrArg (Fin.append ι ι) hσ.symm))))
  have he_left : ∀ i : Fin (k * 1),
      ∃ h : outerPowIdx ι 2 (Fin.castAdd k i) = Fin.append ι ι (σ (Fin.castAdd k i)),
        e (Fin.castAdd k i) = Equiv.cast h :=
    fun i => ⟨_, Fin.addCases_left
      (motive := fun j : Fin (k * 1 + k) => outerPowIdx ι 2 j ≃ Fin.append ι ι (σ j)) i⟩
  have he_right : ∀ i : Fin k,
      ∃ h : outerPowIdx ι 2 (Fin.natAdd (k * 1) i) = Fin.append ι ι (σ (Fin.natAdd (k * 1) i)),
        e (Fin.natAdd (k * 1) i) = Equiv.cast h :=
    fun i => ⟨_, Fin.addCases_right
      (motive := fun j : Fin (k * 1 + k) => outerPowIdx ι 2 j ≃ Fin.append ι ι (σ j)) i⟩
  refine orderDTensorRank_of_modeEquiv σ e (outerTensorD t t) (outerPowD t 2) fun x => ?_
  simp only [outerPowD, outerTensorD, one_mul]
  congr 1
  · congr 1
    funext i
    obtain ⟨hl, hle⟩ := he_left (Fin.natAdd (k * 0) i)
    have h1 : splitRight (splitLeft (fun j => (e j).symm (x (σ j)))) i ≍
        x (σ (Fin.castAdd k (Fin.natAdd (k * 0) i))) := by
      change cast (Fin.append_right (outerPowIdx ι 0) ι i)
        (cast (Fin.append_left (outerPowIdx ι 1) ι (Fin.natAdd (k * 0) i))
          ((e (Fin.castAdd k (Fin.natAdd (k * 0) i))).symm
            (x (σ (Fin.castAdd k (Fin.natAdd (k * 0) i)))))) ≍ _
      rw [hle]
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))
    have h2 : σ (Fin.castAdd k (Fin.natAdd (k * 0) i)) = Fin.castAdd k i := Fin.ext (by simp [σ])
    have h3 : splitLeft x i ≍ x (Fin.castAdd k i) := cast_heq _ _
    exact eq_of_heq (h1.trans ((dep_app_heq x h2).trans h3.symm))
  · congr 1
    funext i
    obtain ⟨hr, hre⟩ := he_right i
    have h1 : splitRight (fun j => (e j).symm (x (σ j))) i ≍ x (σ (Fin.natAdd (k * 1) i)) := by
      change cast (Fin.append_right (outerPowIdx ι 1) ι i)
        ((e (Fin.natAdd (k * 1) i)).symm (x (σ (Fin.natAdd (k * 1) i)))) ≍ _
      rw [hre]
      exact (cast_heq _ _).trans (cast_heq _ _)
    have h2 : σ (Fin.natAdd (k * 1) i) = Fin.natAdd k i := Fin.ext (by simp [σ]; omega)
    have h3 : splitRight x i ≍ x (Fin.natAdd k i) := cast_heq _ _
    exact eq_of_heq (h1.trans ((dep_app_heq x h2).trans h3.symm))

/-- Submultiplicativity of `orderDTensorRank` on iterated outer powers:
`R(t^{\otimes (m + n)}) ≤ R(t^{\otimes m}) * R(t^{\otimes n})`. -/
theorem orderDTensorRank_outerPowD_add_le {F : Type*} [CommSemiring F] {k m n : Nat}
    {ι : Fin k → Type u} [∀ i, Fintype (ι i)] (t : TensorD F k ι) :
    orderDTensorRank (outerPowD t (m + n)) ≤
      orderDTensorRank (outerPowD t m) * orderDTensorRank (outerPowD t n) := by
  obtain ⟨e, hEq⟩ := exists_modeEquiv_outerPowD_add t m n
  rw [orderDTensorRank_of_modeEquiv (finCongr (Nat.mul_add k m n)) e _ _ hEq]
  exact orderDTensorRank_outer_le (outerPowD t m) (outerPowD t n)

/-- Power submultiplicativity: `R(t^{\otimes n}) ≤ R(t) ^ n`. -/
theorem orderDTensorRank_outerPowD_le {F : Type*} [CommSemiring F] {k : Nat}
    {ι : Fin k → Type u} [∀ i, Fintype (ι i)] (t : TensorD F k ι) (n : Nat) :
    orderDTensorRank (outerPowD t n) ≤ (orderDTensorRank t) ^ n := by
  induction n with
  | zero =>
      simp only [pow_zero]
      exact (orderDTensorRank_le_iff _).mpr (hasTensorDDecomp_outerPowD_zero t)
  | succ n ih =>
      rw [pow_succ]
      exact (orderDTensorRank_outer_le (outerPowD t n) t).trans
        (Nat.mul_le_mul_right _ ih)

/-- Power-of-power identity:
`orderDTensorRank (outerPowD (outerPowD t m) n) = orderDTensorRank (outerPowD t (m * n))`. -/
theorem orderDTensorRank_outerPowD_mul {F : Type*} [CommSemiring F] {k : Nat}
    {ι : Fin k → Type u} [∀ i, Fintype (ι i)] (t : TensorD F k ι) (m n : Nat) :
    orderDTensorRank (outerPowD (outerPowD t m) n) = orderDTensorRank (outerPowD t (m * n)) := by
  have hre : ∀ n : Nat,
      ∃ e : ∀ j : Fin (k * m * n), outerPowIdx (outerPowIdx ι m) n j ≃
          outerPowIdx ι (m * n) (finCongr (Nat.mul_assoc k m n) j),
        ∀ x : ∀ i : Fin (k * (m * n)), outerPowIdx ι (m * n) i,
          outerPowD (outerPowD t m) n (fun j => (e j).symm (x (finCongr (Nat.mul_assoc k m n) j))) =
            outerPowD t (m * n) x := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun j => Fin.elim0 j, fun _ => rfl⟩
    | succ n ih =>
        obtain ⟨e_n, hEq_n⟩ := ih
        obtain ⟨e_add, hEq_add⟩ := exists_modeEquiv_outerPowD_add t (m * n) m
        have hmul : k * m * (n + 1) = k * (m * (n + 1)) := Nat.mul_assoc k m (n + 1)
        have hadd : k * (m * n + m) = k * (m * n) + k * m := Nat.mul_add k (m * n) m
        let e_succ : ∀ j : Fin (k * m * (n + 1)),
            outerPowIdx (outerPowIdx ι m) (n + 1) j ≃
              outerPowIdx ι (m * (n + 1)) (finCongr hmul j) :=
          Fin.addCases
            (motive := fun j =>
              outerPowIdx (outerPowIdx ι m) (n + 1) j ≃
                outerPowIdx ι (m * (n + 1)) (finCongr hmul j))
            (fun i =>
              have h1 : finCongr hadd (finCongr hmul (Fin.castAdd (k * m) i)) =
                  Fin.castAdd (k * m) (finCongr (Nat.mul_assoc k m n) i) :=
                Fin.ext (by simp)
              (Equiv.cast (Fin.append_left (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) i)).trans
                ((e_n i).trans
                  ((Equiv.cast ((Fin.append_left (outerPowIdx ι (m * n)) (outerPowIdx ι m)
                      (finCongr (Nat.mul_assoc k m n) i)).symm.trans
                    (congrArg (Fin.append (outerPowIdx ι (m * n)) (outerPowIdx ι m)) h1.symm))).trans
                  (e_add (finCongr hmul (Fin.castAdd (k * m) i))).symm)))
            (fun j =>
              have h2 : finCongr hadd (finCongr hmul (Fin.natAdd (k * m * n) j)) =
                  Fin.natAdd (k * (m * n)) j :=
                Fin.ext (by simp [Nat.mul_assoc])
              (Equiv.cast (Fin.append_right (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) j)).trans
                ((Equiv.cast ((Fin.append_right (outerPowIdx ι (m * n)) (outerPowIdx ι m) j).symm.trans
                  (congrArg (Fin.append (outerPowIdx ι (m * n)) (outerPowIdx ι m)) h2.symm))).trans
                (e_add (finCongr hmul (Fin.natAdd (k * m * n) j))).symm))
        refine ⟨e_succ, fun x => ?_⟩
        let y : ∀ u : Fin (k * (m * n) + k * m),
            Fin.append (outerPowIdx ι (m * n)) (outerPowIdx ι m) u :=
          fun u => cast (congrArg (Fin.append (outerPowIdx ι (m * n)) (outerPowIdx ι m))
            (Equiv.apply_symm_apply (finCongr hadd) u))
            (e_add ((finCongr hadd).symm u) (x ((finCongr hadd).symm u)))
        have hy_apply : ∀ a : Fin (k * (m * n + m)), y (finCongr hadd a) = e_add a (x a) := by
          intro a
          have ha : y (finCongr hadd a) ≍
              e_add ((finCongr hadd).symm (finCongr hadd a))
                (x ((finCongr hadd).symm (finCongr hadd a))) := cast_heq _ _
          exact eq_of_heq (ha.trans (dep_app_heq (fun b => e_add b (x b)) (Equiv.symm_apply_apply _ a)))
        have hy_inv : (fun j : Fin (k * (m * n + m)) => (e_add j).symm (y (finCongr hadd j))) = x := by
          funext j
          rw [hy_apply j, Equiv.symm_apply_apply]
        have he_left : ∀ i : Fin (k * m * n),
            ∃ hcast : outerPowIdx ι (m * n) (finCongr (Nat.mul_assoc k m n) i) =
                Fin.append (outerPowIdx ι (m * n)) (outerPowIdx ι m)
                  (finCongr hadd (finCongr hmul (Fin.castAdd (k * m) i))),
              e_succ (Fin.castAdd (k * m) i) =
                (Equiv.cast (Fin.append_left (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) i)).trans
                  ((e_n i).trans
                    ((Equiv.cast hcast).trans
                      (e_add (finCongr hmul (Fin.castAdd (k * m) i))).symm)) :=
          fun i => ⟨_, Fin.addCases_left
            (motive := fun j : Fin (k * m * n + k * m) =>
              outerPowIdx (outerPowIdx ι m) (n + 1) j ≃
                outerPowIdx ι (m * (n + 1)) (finCongr hmul j)) i⟩
        have he_right : ∀ j : Fin (k * m),
            ∃ hcast : outerPowIdx ι m j =
                Fin.append (outerPowIdx ι (m * n)) (outerPowIdx ι m)
                  (finCongr hadd (finCongr hmul (Fin.natAdd (k * m * n) j))),
              e_succ (Fin.natAdd (k * m * n) j) =
                (Equiv.cast (Fin.append_right (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) j)).trans
                  ((Equiv.cast hcast).trans
                    (e_add (finCongr hmul (Fin.natAdd (k * m * n) j))).symm) :=
          fun j => ⟨_, Fin.addCases_right
            (motive := fun j : Fin (k * m * n + k * m) =>
              outerPowIdx (outerPowIdx ι m) (n + 1) j ≃
                outerPowIdx ι (m * (n + 1)) (finCongr hmul j)) j⟩
        have hL :
            splitLeft (fun j : Fin (k * m * (n + 1)) => (e_succ j).symm (x (finCongr hmul j))) =
            fun i : Fin (k * m * n) => (e_n i).symm (splitLeft y (finCongr (Nat.mul_assoc k m n) i)) := by
          funext i
          obtain ⟨hcast, hle⟩ := he_left i
          have hsplitL :
              splitLeft (fun j : Fin (k * m * (n + 1)) => (e_succ j).symm (x (finCongr hmul j))) i =
              (e_n i).symm (cast hcast.symm
                (e_add (finCongr hmul (Fin.castAdd (k * m) i))
                  (x (finCongr hmul (Fin.castAdd (k * m) i))))) := by
            have hval : (e_succ (Fin.castAdd (k * m) i)).symm
                (x (finCongr hmul (Fin.castAdd (k * m) i))) =
                cast (Fin.append_left (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) i).symm
                  ((e_n i).symm (cast hcast.symm
                    (e_add (finCongr hmul (Fin.castAdd (k * m) i))
                      (x (finCongr hmul (Fin.castAdd (k * m) i)))))) := by
              rw [hle]; rfl
            change cast (Fin.append_left (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) i)
              ((e_succ (Fin.castAdd (k * m) i)).symm (x (finCongr hmul (Fin.castAdd (k * m) i)))) = _
            rw [hval]
            exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
          rw [hsplitL]
          congr 1
        have hR :
            splitRight (fun j : Fin (k * m * (n + 1)) => (e_succ j).symm (x (finCongr hmul j))) =
            splitRight y := by
          funext j
          obtain ⟨hcast, hre⟩ := he_right j
          have h1 : Fin.natAdd (k * (m * n)) j =
              finCongr hadd (finCongr hmul (Fin.natAdd (k * m * n) j)) :=
            Fin.ext (by simp [Nat.mul_assoc])
          have h2 : splitRight (fun a : Fin (k * m * (n + 1)) => (e_succ a).symm (x (finCongr hmul a))) j ≍
              e_add (finCongr hmul (Fin.natAdd (k * m * n) j))
                (x (finCongr hmul (Fin.natAdd (k * m * n) j))) := by
            have hval : (e_succ (Fin.natAdd (k * m * n) j)).symm
                (x (finCongr hmul (Fin.natAdd (k * m * n) j))) =
                cast (Fin.append_right (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) j).symm
                  (cast hcast.symm
                    (e_add (finCongr hmul (Fin.natAdd (k * m * n) j))
                      (x (finCongr hmul (Fin.natAdd (k * m * n) j))))) := by
              rw [hre]; rfl
            change cast (Fin.append_right (outerPowIdx (outerPowIdx ι m) n) (outerPowIdx ι m) j)
              ((e_succ (Fin.natAdd (k * m * n) j)).symm
                (x (finCongr hmul (Fin.natAdd (k * m * n) j)))) ≍ _
            rw [hval]
            exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))
          have h3 : splitRight y j ≍ y (Fin.natAdd (k * (m * n)) j) := cast_heq _ _
          have h4 : e_add (finCongr hmul (Fin.natAdd (k * m * n) j))
              (x (finCongr hmul (Fin.natAdd (k * m * n) j))) =
              y (finCongr hadd (finCongr hmul (Fin.natAdd (k * m * n) j))) :=
            (hy_apply _).symm
          exact eq_of_heq (h2.trans ((h4 ▸ (dep_app_heq y h1.symm)).trans h3.symm))
        change outerPowD (outerPowD t m) n
            (splitLeft (fun j : Fin (k * m * (n + 1)) => (e_succ j).symm (x (finCongr hmul j)))) *
          outerPowD t m
            (splitRight (fun j : Fin (k * m * (n + 1)) => (e_succ j).symm (x (finCongr hmul j)))) =
          outerPowD t (m * n + m) x
        rw [hL, hR, hEq_n (splitLeft y)]
        conv_rhs => rw [← hy_inv]
        rw [hEq_add y]
        rfl
  obtain ⟨e, hEq⟩ := hre n
  exact orderDTensorRank_of_modeEquiv (finCongr (Nat.mul_assoc k m n)) e _ _ hEq

/-! ## Section 2: Multilinear Restriction, Unit Tensors, & Polynomial Degeneration (Props 4–7) -/

/-- Map every entry of an order-`k` tensor `t` through a ring homomorphism `φ : R →+* S`. -/
def mapTensorD {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {k : Nat} {ι : Fin k → Type u} (t : TensorD R k ι) : TensorD S k ι :=
  fun x => φ (t x)

/-- Apply a tuple of linear maps `A : ∀ j : Fin k, κ j → ι j → R` (one per tensor leg) to
`t : TensorD R k ι`:
`(A_1 ⊗ ⋯ ⊗ A_k)(t)(y) = ∑ x, (∏ j, A j (y j) (x j)) * t x`. -/
def applyLinearMapsD {R : Type*} [CommSemiring R] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v}
    [∀ j, Fintype (ι j)] (A : ∀ j : Fin k, κ j → ι j → R) (t : TensorD R k ι) :
    TensorD R k κ :=
  fun y => ∑ x : ∀ j : Fin k, ι j, (∏ j : Fin k, A j (y j) (x j)) * t x

/-- Identity linear-map family on `ι : Fin k → Type u`. -/
def idLinearMapsD (R : Type*) [Zero R] [One R] {k : Nat} {ι : Fin k → Type u}
    [∀ j, DecidableEq (ι j)] : ∀ j : Fin k, ι j → ι j → R :=
  fun _ y x => if y = x then 1 else 0

/-- Applying `idLinearMapsD` fixes every tensor. -/
theorem applyLinearMapsD_id {R : Type*} [CommSemiring R] {k : Nat} {ι : Fin k → Type u}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (t : TensorD R k ι) :
    applyLinearMapsD (idLinearMapsD R) t = t := by
  funext y
  simp only [applyLinearMapsD, idLinearMapsD]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hne
    have hdiff : ∃ j : Fin k, y j ≠ x j := by
      by_contra hall; push Not at hall
      exact hne (funext fun j => (hall j).symm)
    obtain ⟨j₀, hj₀⟩ := hdiff
    have h0 : (∏ j : Fin k, if y j = x j then (1 : R) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- Composition of leg-wise linear maps:
`(B_1 ⊗ ⋯ ⊗ B_k) ((A_1 ⊗ ⋯ ⊗ A_k) t) = ((B_1 A_1) ⊗ ⋯ ⊗ (B_k A_k)) t`. -/
theorem applyLinearMapsD_comp {R : Type*} [CommSemiring R] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v} {μ : Fin k → Type w}
    [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    (B : ∀ j : Fin k, μ j → κ j → R) (A : ∀ j : Fin k, κ j → ι j → R)
    (t : TensorD R k ι) :
    applyLinearMapsD B (applyLinearMapsD A t) =
      applyLinearMapsD (fun j z a => ∑ b : κ j, B j z b * A j b a) t := by
  funext z
  simp only [applyLinearMapsD]
  calc
    (∑ y : ∀ j, κ j, (∏ j, B j (z j) (y j)) * ∑ x : ∀ j, ι j, (∏ j, A j (y j) (x j)) * t x)
        = ∑ y : ∀ j, κ j, ∑ x : ∀ j, ι j,
            (∏ j, (B j (z j) (y j) * A j (y j) (x j))) * t x := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc, Finset.prod_mul_distrib]
    _ = ∑ x : ∀ j, ι j, (∑ y : ∀ j, κ j, ∏ j, (B j (z j) (y j) * A j (y j) (x j))) * t x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ x : ∀ j, ι j, (∏ j, ∑ b : κ j, B j (z j) b * A j b (x j)) * t x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          exact (Fintype.prod_sum (fun j b => B j (z j) b * A j b (x j))).symm

/-- Applying linear maps preserves `HasTensorDDecomp`. -/
theorem hasTensorDDecomp_applyLinearMapsD {R : Type*} [CommSemiring R] {k r : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)]
    (A : ∀ j : Fin k, κ j → ι j → R) {t : TensorD R k ι} (h : HasTensorDDecomp t r) :
    HasTensorDDecomp (applyLinearMapsD A t) r := by
  obtain ⟨D⟩ := h
  refine ⟨⟨D.coeff, fun a j y => ∑ u : ι j, A j y u * D.factors a j u, fun y => ?_⟩⟩
  simp only [applyLinearMapsD]
  calc
    (∑ x : ∀ j, ι j, (∏ j, A j (y j) (x j)) * t x)
        = ∑ x : ∀ j, ι j, (∏ j, A j (y j) (x j)) *
            ∑ a : Fin r, D.coeff a * ∏ j, D.factors a j (x j) := by
          refine Finset.sum_congr rfl fun x _ => by rw [D.decomp x]
    _ = ∑ a : Fin r, D.coeff a * ∑ x : ∀ j, ι j,
            ∏ j, (A j (y j) (x j) * D.factors a j (x j)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.prod_mul_distrib]; ring
    _ = ∑ a : Fin r, D.coeff a * ∏ j, ∑ u : ι j, A j (y j) u * D.factors a j u := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          exact (Fintype.prod_sum (fun j u => A j (y j) u * D.factors a j u)).symm

/-- **Tensor Restriction (`t ≥ s`, `TensorRestrictsTo`):** `t` restricts to `s` if there exist
leg-wise linear maps `A_1, …, A_k` such that `(A_1 ⊗ ⋯ ⊗ A_k)(t) = s`. -/
def TensorRestrictsTo {R : Type*} [CommSemiring R] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v}
    [∀ j, Fintype (ι j)] (t : TensorD R k ι) (s : TensorD R k κ) : Prop :=
  ∃ A : ∀ j : Fin k, κ j → ι j → R, applyLinearMapsD A t = s

/-- Reflexivity of tensor restriction. -/
theorem TensorRestrictsTo.refl {R : Type*} [CommSemiring R] {k : Nat} {ι : Fin k → Type u}
    [∀ j, Fintype (ι j)] (t : TensorD R k ι) : TensorRestrictsTo t t := by
  classical
  exact ⟨idLinearMapsD R, applyLinearMapsD_id t⟩

/-- Transitivity of tensor restriction. -/
theorem TensorRestrictsTo.trans {R : Type*} [CommSemiring R] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v} {μ : Fin k → Type w}
    [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {t : TensorD R k ι} {s : TensorD R k κ} {u : TensorD R k μ}
    (h₁ : TensorRestrictsTo t s) (h₂ : TensorRestrictsTo s u) :
    TensorRestrictsTo t u := by
  obtain ⟨A, rfl⟩ := h₁
  obtain ⟨B, rfl⟩ := h₂
  exact ⟨fun j z a => ∑ b : κ j, B j z b * A j b a, (applyLinearMapsD_comp B A t).symm⟩

/-- Tensor restriction never increases exact tensor rank: `t ≥ s → R(s) ≤ R(t)`. -/
theorem orderDTensorRank_le_of_restricts {R : Type*} [CommSemiring R] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {t : TensorD R k ι} {s : TensorD R k κ} (h : TensorRestrictsTo t s) :
    orderDTensorRank s ≤ orderDTensorRank t := by
  obtain ⟨A, rfl⟩ := h
  rw [orderDTensorRank_le_iff]
  exact hasTensorDDecomp_applyLinearMapsD A (hasTensorDDecomp_orderDTensorRank t)

/-- Combine two leg-wise linear-map families onto `Fin.append ι κ → Fin.append ι' κ'`. -/
def appendLinearMapsD {R : Type*} {k ℓ : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin ℓ → Type u} {κ' : Fin ℓ → Type v}
    (A₁ : ∀ i : Fin k, ι' i → ι i → R) (A₂ : ∀ j : Fin ℓ, κ' j → κ j → R) :
    ∀ m : Fin (k + ℓ), Fin.append ι' κ' m → Fin.append ι κ m → R :=
  Fin.addCases
    (motive := fun m => Fin.append ι' κ' m → Fin.append ι κ m → R)
    (fun i y x => A₁ i (cast (Fin.append_left ι' κ' i) y) (cast (Fin.append_left ι κ i) x))
    (fun j y x => A₂ j (cast (Fin.append_right ι' κ' j) y) (cast (Fin.append_right ι κ j) x))

/-- Leg-wise linear maps commute with `outerTensorD`. -/
theorem applyLinearMapsD_outerTensorD {R : Type*} [CommSemiring R] {k ℓ : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin ℓ → Type u} {κ' : Fin ℓ → Type v}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    (A₁ : ∀ i : Fin k, ι' i → ι i → R) (A₂ : ∀ j : Fin ℓ, κ' j → κ j → R)
    (t₁ : TensorD R k ι) (t₂ : TensorD R ℓ κ) :
    applyLinearMapsD (appendLinearMapsD A₁ A₂) (outerTensorD t₁ t₂) =
      outerTensorD (applyLinearMapsD A₁ t₁) (applyLinearMapsD A₂ t₂) := by
  funext y
  simp only [applyLinearMapsD, outerTensorD]
  rw [← Equiv.sum_comp (splitAppendEquiv ι κ).symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  simp only [splitAppendEquiv, Equiv.coe_fn_symm_mk, splitLeft_joinDep, splitRight_joinDep]
  rw [Fin.prod_univ_add]
  simp only [appendLinearMapsD, Fin.addCases_left, Fin.addCases_right, joinDep]
  have h1 : (∏ i : Fin k, A₁ i (cast (Fin.append_left ι' κ' i) (y (Fin.castAdd ℓ i)))
      (cast (Fin.append_left ι κ i) (cast (Fin.append_left ι κ i).symm (x₁ i)))) =
      ∏ i : Fin k, A₁ i (splitLeft y i) (x₁ i) :=
    Finset.prod_congr rfl fun i _ => by simp [splitLeft]
  have h2 : (∏ j : Fin ℓ, A₂ j (cast (Fin.append_right ι' κ' j) (y (Fin.natAdd k j)))
      (cast (Fin.append_right ι κ j) (cast (Fin.append_right ι κ j).symm (x₂ j)))) =
      ∏ j : Fin ℓ, A₂ j (splitRight y j) (x₂ j) :=
    Finset.prod_congr rfl fun j _ => by simp [splitRight]
  rw [h1, h2]
  ring

/-- Kronecker product of two leg-wise linear-map families on `k`-tensors. -/
def kronLinearMapsD {R : Type*} [Mul R] {k : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin k → Type u} {κ' : Fin k → Type v}
    (A₁ : ∀ j : Fin k, ι' j → ι j → R) (A₂ : ∀ j : Fin k, κ' j → κ j → R) :
    ∀ j : Fin k, (ι' j × κ' j) → (ι j × κ j) → R :=
  fun j y x => A₁ j y.1 x.1 * A₂ j y.2 x.2

/-- Leg-wise linear maps commute with `kronTensorD`. -/
theorem applyLinearMapsD_kronTensorD {R : Type*} [CommSemiring R] {k : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin k → Type u} {κ' : Fin k → Type v}
    [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    (A₁ : ∀ j : Fin k, ι' j → ι j → R) (A₂ : ∀ j : Fin k, κ' j → κ j → R)
    (t₁ : TensorD R k ι) (t₂ : TensorD R k κ) :
    applyLinearMapsD (kronLinearMapsD A₁ A₂) (kronTensorD t₁ t₂) =
      kronTensorD (applyLinearMapsD A₁ t₁) (applyLinearMapsD A₂ t₂) := by
  funext y
  simp only [applyLinearMapsD, kronTensorD, kronLinearMapsD]
  let e : ((∀ j, ι j) × (∀ j, κ j)) ≃ (∀ j, ι j × κ j) :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun z => (fun j => (z j).1, fun j => (z j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib]
  ring

/-- Restriction is monotonic under `outerTensorD`. -/
theorem TensorRestrictsTo.outer {R : Type*} [CommSemiring R] {k ℓ : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin ℓ → Type u} {κ' : Fin ℓ → Type v}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {t₁ : TensorD R k ι} {s₁ : TensorD R k ι'}
    {t₂ : TensorD R ℓ κ} {s₂ : TensorD R ℓ κ'}
    (h₁ : TensorRestrictsTo t₁ s₁) (h₂ : TensorRestrictsTo t₂ s₂) :
    TensorRestrictsTo (outerTensorD t₁ t₂) (outerTensorD s₁ s₂) := by
  obtain ⟨A₁, rfl⟩ := h₁
  obtain ⟨A₂, rfl⟩ := h₂
  exact ⟨appendLinearMapsD A₁ A₂, applyLinearMapsD_outerTensorD A₁ A₂ t₁ t₂⟩

/-- Restriction is monotonic under `kronTensorD`. -/
theorem TensorRestrictsTo.kron {R : Type*} [CommSemiring R] {k : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin k → Type u} {κ' : Fin k → Type v}
    [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {t₁ : TensorD R k ι} {s₁ : TensorD R k ι'}
    {t₂ : TensorD R k κ} {s₂ : TensorD R k κ'}
    (h₁ : TensorRestrictsTo t₁ s₁) (h₂ : TensorRestrictsTo t₂ s₂) :
    TensorRestrictsTo (kronTensorD t₁ t₂) (kronTensorD s₁ s₂) := by
  obtain ⟨A₁, rfl⟩ := h₁
  obtain ⟨A₂, rfl⟩ := h₂
  exact ⟨kronLinearMapsD A₁ A₂, applyLinearMapsD_kronTensorD A₁ A₂ t₁ t₂⟩

/-- **Rank-`r` Order-`k` Unit Tensor (`T_r(k) = ∑_{i : Fin r} b_i^{\otimes k}`):**
Defined cleanly for every `r, k : Nat` as `∑ i : Fin r, ∏ j : Fin k, [x j = i]`. -/
def unitTensorD (R : Type*) [CommSemiring R] (r k : Nat) : TensorD R k (fun _ => Fin r) :=
  fun x => ∑ i : Fin r, ∏ j : Fin k, if x j = i then (1 : R) else 0

/-- Exact action of leg-wise linear maps on `unitTensorD R r k`:
`(A_1 ⊗ ⋯ ⊗ A_k)(T_r(k))(y) = ∑ i : Fin r, ∏ j : Fin k, A j (y j) i`. -/
theorem applyLinearMapsD_unitTensorD {R : Type*} [CommSemiring R] {r k : Nat}
    {κ : Fin k → Type v} (A : ∀ j : Fin k, κ j → Fin r → R) (y : ∀ j : Fin k, κ j) :
    applyLinearMapsD A (unitTensorD R r k) y = ∑ i : Fin r, ∏ j : Fin k, A j (y j) i := by
  simp only [applyLinearMapsD, unitTensorD]
  calc
    (∑ x : Fin k → Fin r, (∏ j : Fin k, A j (y j) (x j)) *
        ∑ i : Fin r, ∏ j : Fin k, if x j = i then (1 : R) else 0)
        = ∑ i : Fin r, ∑ x : Fin k → Fin r,
            ∏ j : Fin k, (A j (y j) (x j) * if x j = i then (1 : R) else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.prod_mul_distrib]
    _ = ∑ i : Fin r, ∏ j : Fin k, A j (y j) i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Fintype.prod_sum (fun j u => A j (y j) u * if u = i then (1 : R) else 0)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro u _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h

/-- `unitTensorD R r k` maps to `unitTensorD S r k` under any ring homomorphism `φ : R →+* S`. -/
theorem mapTensorD_unitTensorD {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (r k : Nat) :
    mapTensorD φ (unitTensorD R r k) = unitTensorD S r k := by
  funext x
  simp only [mapTensorD, unitTensorD, map_sum, map_prod]
  refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- `unitTensorD R r k` always admits a rank-`r` decomposition. -/
theorem hasTensorDDecomp_unitTensorD (R : Type*) [CommSemiring R] (r k : Nat) :
    HasTensorDDecomp (unitTensorD R r k) r :=
  ⟨⟨fun _ => 1, fun i _ u => if u = i then 1 else 0, fun x => by simp [unitTensorD]⟩⟩

/-- Rank upper bound `orderDTensorRank (unitTensorD R r k) ≤ r`. -/
theorem orderDTensorRank_unitTensorD_le (R : Type*) [CommSemiring R] (r k : Nat) :
    orderDTensorRank (unitTensorD R r k) ≤ r :=
  (orderDTensorRank_le_iff _).mpr (hasTensorDDecomp_unitTensorD R r k)

/-- `unitTensorD R (r₁ * r₂) (k + ℓ)` restricts to
`outerTensorD (unitTensorD R r₁ k) (unitTensorD R r₂ ℓ)`. -/
theorem unitTensorD_restricts_outer (R : Type*) [CommSemiring R] (r₁ r₂ k ℓ : Nat) :
    TensorRestrictsTo (unitTensorD R (r₁ * r₂) (k + ℓ))
      (outerTensorD (unitTensorD R r₁ k) (unitTensorD R r₂ ℓ)) := by
  let A : ∀ m : Fin (k + ℓ),
      Fin.append (fun _ : Fin k => Fin r₁) (fun _ : Fin ℓ => Fin r₂) m → Fin (r₁ * r₂) → R :=
    Fin.addCases
      (motive := fun m =>
        Fin.append (fun _ : Fin k => Fin r₁) (fun _ : Fin ℓ => Fin r₂) m → Fin (r₁ * r₂) → R)
      (fun i y a =>
        if cast (Fin.append_left (fun _ : Fin k => Fin r₁) (fun _ : Fin ℓ => Fin r₂) i) y =
            (finProdFinEquiv.symm a).1 then 1 else 0)
      (fun j y a =>
        if cast (Fin.append_right (fun _ : Fin k => Fin r₁) (fun _ : Fin ℓ => Fin r₂) j) y =
            (finProdFinEquiv.symm a).2 then 1 else 0)
  refine ⟨A, ?_⟩
  funext y
  rw [applyLinearMapsD_unitTensorD]
  simp only [outerTensorD, unitTensorD]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Fin.prod_univ_add]
  simp only [A, Fin.addCases_left, Fin.addCases_right, splitLeft, splitRight, Equiv.symm_apply_apply]
  rfl

/-- `unitTensorD R (r₁ * r₂) k` restricts to
`kronTensorD (unitTensorD R r₁ k) (unitTensorD R r₂ k)`. -/
theorem unitTensorD_restricts_kron (R : Type*) [CommSemiring R] (r₁ r₂ k : Nat) :
    TensorRestrictsTo (unitTensorD R (r₁ * r₂) k)
      (kronTensorD (unitTensorD R r₁ k) (unitTensorD R r₂ k)) := by
  refine ⟨fun _ p a => if p = finProdFinEquiv.symm a then 1 else 0, ?_⟩
  funext y
  rw [applyLinearMapsD_unitTensorD]
  simp only [kronTensorD, unitTensorD]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply]
  by_cases ha : (y j).1 = i₁ <;> by_cases hb : (y j).2 = i₂ <;> simp [Prod.ext_iff, ha, hb]

/-- Characterization of exact tensor rank via unit-tensor restriction: for `1 ≤ k`,
`HasTensorDDecomp s r ↔ TensorRestrictsTo (unitTensorD R r k) s`. -/
theorem hasTensorDDecomp_iff_unitTensorD_restricts {R : Type*} [CommSemiring R] {k r : Nat}
    (hk : 1 ≤ k) {κ : Fin k → Type v} (s : TensorD R k κ) :
    HasTensorDDecomp s r ↔ TensorRestrictsTo (unitTensorD R r k) s := by
  constructor
  · rintro ⟨D⟩
    let j0 : Fin k := ⟨0, hk⟩
    let A : ∀ j : Fin k, κ j → Fin r → R :=
      fun j y i => if j = j0 then D.coeff i * D.factors i j y else D.factors i j y
    refine ⟨A, ?_⟩
    funext y
    rw [applyLinearMapsD_unitTensorD, D.decomp y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => A j (y j) i) (Finset.mem_univ j0)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => D.factors i j (y j)) (Finset.mem_univ j0)]
    simp only [A, ↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  · rintro ⟨A, rfl⟩
    exact hasTensorDDecomp_applyLinearMapsD A (hasTensorDDecomp_unitTensorD R r k)

/-- **Polynomial Degeneration with Approximation Degree `d` and Error Degree `e` (`t ▷_d^e s`):**
There exist polynomial-entry linear maps `A_j(ε)` and a polynomial tensor `q(ε)` of degree `≤ e`
with constant term `q(0) = s` such that `(A_1(ε) ⊗ ⋯ ⊗ A_k(ε))(t) = ε^d q(ε)`. -/
def TensorDegeneratesTo {F : Type*} [CommRing F] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v}
    [∀ j, Fintype (ι j)] (t : TensorD F k ι) (s : TensorD F k κ) (d e : Nat) : Prop :=
  ∃ (A : ∀ j : Fin k, κ j → ι j → Polynomial F)
    (q : TensorD (Polynomial F) k κ),
    (∀ y m, e < m → (q y).coeff m = 0) ∧
    (∀ y, (q y).coeff 0 = s y) ∧
    applyLinearMapsD A (mapTensorD Polynomial.C t) = fun y => Polynomial.X ^ d * q y

/-- Equivalence between `TensorDegeneratesTo t s d e` and the explicit remainder-tensor sum form
`ε^d s + ∑_{m < e} ε^{d + m + 1} s_{m+1}` from CJZ '18 Section 2. -/
theorem tensorDegeneratesTo_iff_rem {F : Type*} [CommRing F] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v}
    [∀ j, Fintype (ι j)] (t : TensorD F k ι) (s : TensorD F k κ) (d e : Nat) :
    TensorDegeneratesTo t s d e ↔
      ∃ (A : ∀ j : Fin k, κ j → ι j → Polynomial F)
        (rem : Fin e → TensorD F k κ),
        applyLinearMapsD A (mapTensorD Polynomial.C t) =
          fun y => Polynomial.X ^ d * Polynomial.C (s y) +
            ∑ m : Fin e, Polynomial.X ^ (d + m.1 + 1) * Polynomial.C (rem m y) := by
  constructor
  · rintro ⟨A, q, hdeg, h0, heq⟩
    refine ⟨A, fun m y => (q y).coeff (m.1 + 1), ?_⟩
    rw [heq]
    funext y
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C,
      Polynomial.finsetSum_coeff]
    by_cases hn : d ≤ n
    · simp only [hn, ↓reduceIte]
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · simp only [Nat.sub_self, h0 y, ↓reduceIte]
        have hzero : (∑ m : Fin e, if d + m.1 + 1 ≤ d then
            (if d - (d + m.1 + 1) = 0 then (q y).coeff (m.1 + 1) else 0) else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by
            have hnot : ¬ (d + m.1 + 1 ≤ d) := by omega
            simp [hnot]
        rw [hzero, add_zero]
      · have hne0 : n - d ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, zero_add]
        by_cases hle : n - d ≤ e
        · let m₀ : Fin e := ⟨n - d - 1, by omega⟩
          rw [Finset.sum_eq_single m₀]
          · have heq_idx : d + m₀.1 + 1 = n := by simp [m₀]; omega
            simp [heq_idx, m₀, show n - d - 1 + 1 = n - d by omega]
          · intro m _ hmne
            by_cases hle' : d + m.1 + 1 ≤ n
            · have hnz : n - (d + m.1 + 1) ≠ 0 := by
                intro hz; apply hmne; exact Fin.ext (by simp [m₀]; omega)
              simp [hle', hnz]
            · simp [hle']
          · intro h; exact absurd (Finset.mem_univ m₀) h
        · rw [hdeg y (n - d) (by omega)]
          symm
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hle' : d + m.1 + 1 ≤ n
          · have hnz : n - (d + m.1 + 1) ≠ 0 := by omega
            simp [hle', hnz]
          · simp [hle']
    · simp only [hn, ↓reduceIte, zero_add]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      have hnot : ¬ (d + m.1 + 1 ≤ n) := by omega
      simp [hnot]
  · rintro ⟨A, rem, heq⟩
    refine ⟨A, fun y => Polynomial.C (s y) +
        ∑ m : Fin e, Polynomial.X ^ (m.1 + 1) * Polynomial.C (rem m y), ?_, ?_, ?_⟩
    · intro y n hn
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
        Polynomial.coeff_X_pow_mul']
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hle : m.1 + 1 ≤ n
      · have hnz : n - (m.1 + 1) ≠ 0 := by omega
        simp [hle, hnz]
      · simp [hle]
    · intro y
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
        Polynomial.coeff_X_pow_mul']
      have hzero : (∑ m : Fin e, if m.1 + 1 ≤ 0 then
          (Polynomial.C (rem m y)).coeff (0 - (m.1 + 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ => by simp
      rw [hzero, add_zero]
    · rw [heq]
      funext y
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by
        rw [← mul_assoc, ← pow_add, show d + (m.1 + 1) = d + m.1 + 1 by omega]

/-- Monotonicity of `TensorDegeneratesTo` in the error degree `e`. -/
theorem TensorDegeneratesTo.mono_err {F : Type*} [CommRing F] {k d e₁ e₂ : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)]
    {t : TensorD F k ι} {s : TensorD F k κ}
    (h : TensorDegeneratesTo t s d e₁) (hle : e₁ ≤ e₂) :
    TensorDegeneratesTo t s d e₂ := by
  obtain ⟨A, q, hdeg, h0, heq⟩ := h
  exact ⟨A, q, fun y m hm => hdeg y m (lt_of_le_of_lt hle hm), h0, heq⟩

/-- Shifting approximation degree upward (`d₁ ≤ d₂`) on any order `k ≥ 1` by multiplying leg `0`
by `X^(d₂ - d₁)`. -/
theorem TensorDegeneratesTo.mono_deg {F : Type*} [CommRing F] {k d₁ d₂ e : Nat} (hk : 1 ≤ k)
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)]
    {t : TensorD F k ι} {s : TensorD F k κ}
    (h : TensorDegeneratesTo t s d₁ e) (hle : d₁ ≤ d₂) :
    TensorDegeneratesTo t s d₂ e := by
  obtain ⟨A, q, hdeg, h0, heq⟩ := h
  let j0 : Fin k := ⟨0, hk⟩
  let A' : ∀ j : Fin k, κ j → ι j → Polynomial F :=
    fun j y x => if j = j0 then Polynomial.X ^ (d₂ - d₁) * A j y x else A j y x
  refine ⟨A', q, hdeg, h0, ?_⟩
  funext y
  have hy := congrFun heq y
  simp only [applyLinearMapsD] at hy ⊢
  calc
    (∑ x : ∀ j, ι j, (∏ j, A' j (y j) (x j)) * mapTensorD Polynomial.C t x)
        = Polynomial.X ^ (d₂ - d₁) *
            ∑ x : ∀ j, ι j, (∏ j, A j (y j) (x j)) * mapTensorD Polynomial.C t x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ (fun j => A' j (y j) (x j)) (Finset.mem_univ j0)]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => A j (y j) (x j)) (Finset.mem_univ j0)]
          simp only [A', ↓reduceIte]
          have hrest :
              (∏ j ∈ Finset.univ.erase j0,
                if j = j0 then Polynomial.X ^ (d₂ - d₁) * A j (y j) (x j) else A j (y j) (x j)) =
              ∏ j ∈ Finset.univ.erase j0, A j (y j) (x j) :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [hrest]
          ring
    _ = Polynomial.X ^ (d₂ - d₁) * (Polynomial.X ^ d₁ * q y) := by rw [hy]
    _ = Polynomial.X ^ d₂ * q y := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

/-- Pre-composition of a degeneration with a restriction: `u ≥ t` and `t ▷_d^e s` imply `u ▷_d^e s`. -/
theorem TensorDegeneratesTo.of_restricts_left {F : Type*} [CommRing F] {k d e : Nat}
    {μ : Fin k → Type u} {ι : Fin k → Type v} {κ : Fin k → Type w}
    [∀ j, Fintype (μ j)] [∀ j, Fintype (ι j)]
    {u : TensorD F k μ} {t : TensorD F k ι} {s : TensorD F k κ}
    (hres : TensorRestrictsTo u t) (hdeg : TensorDegeneratesTo t s d e) :
    TensorDegeneratesTo u s d e := by
  obtain ⟨M, rfl⟩ := hres
  obtain ⟨A, q, hqdeg, hq0, heq⟩ := hdeg
  have hmap : mapTensorD Polynomial.C (applyLinearMapsD M u) =
      applyLinearMapsD (fun j y x => Polynomial.C (M j y x)) (mapTensorD Polynomial.C u) := by
    funext y
    simp only [mapTensorD, applyLinearMapsD, map_sum, map_mul, map_prod]
  rw [hmap, applyLinearMapsD_comp] at heq
  exact ⟨fun j z a => ∑ b : ι j, A j z b * Polynomial.C (M j b a), q, hqdeg, hq0, heq⟩

/-- Every restriction `t ≥ s` is a degree-`0`, error-`0` degeneration `t ▷_0^0 s`. -/
theorem TensorRestrictsTo.toDegeneratesTo {F : Type*} [CommRing F] {k : Nat}
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)]
    {t : TensorD F k ι} {s : TensorD F k κ} (h : TensorRestrictsTo t s) :
    TensorDegeneratesTo t s 0 0 := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨fun j y x => Polynomial.C (A j y x),
    fun y => Polynomial.C (applyLinearMapsD A t y),
    fun y m hm => by simp [Polynomial.coeff_C, Nat.ne_of_gt hm],
    fun y => Polynomial.coeff_C_zero, ?_⟩
  funext y
  simp only [applyLinearMapsD, mapTensorD, pow_zero, one_mul, map_sum, map_mul, map_prod]

/-- **CJZ '18 Proposition 4 (Outer Tensor Product Form, `cjz18_prop_4_outer`):**
If `t₁ ▷_{d₁}^{e₁} s₁` and `t₂ ▷_{d₂}^{e₂} s₂`, then
`t₁ ⊗ t₂ ▷_{d₁ + d₂}^{e₁ + e₂} s₁ ⊗ s₂`. -/
theorem cjz18_prop_4_outer {F : Type*} [CommRing F] {k ℓ d₁ d₂ e₁ e₂ : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin ℓ → Type u} {κ' : Fin ℓ → Type v}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    {t₁ : TensorD F k ι} {s₁ : TensorD F k ι'}
    {t₂ : TensorD F ℓ κ} {s₂ : TensorD F ℓ κ'}
    (h₁ : TensorDegeneratesTo t₁ s₁ d₁ e₁) (h₂ : TensorDegeneratesTo t₂ s₂ d₂ e₂) :
    TensorDegeneratesTo (outerTensorD t₁ t₂) (outerTensorD s₁ s₂) (d₁ + d₂) (e₁ + e₂) := by
  obtain ⟨A₁, q₁, hdeg₁, h0₁, heq₁⟩ := h₁
  obtain ⟨A₂, q₂, hdeg₂, h0₂, heq₂⟩ := h₂
  refine ⟨appendLinearMapsD A₁ A₂, outerTensorD q₁ q₂, ?_, ?_, ?_⟩
  · intro y m hm
    simp only [outerTensorD, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases h1 : e₁ < p.1
    · rw [hdeg₁ _ _ h1, zero_mul]
    · have h2 : e₂ < p.2 := by omega
      rw [hdeg₂ _ _ h2, mul_zero]
  · intro y
    simp only [outerTensorD, Polynomial.mul_coeff_zero, h0₁, h0₂]
  · have hmap : mapTensorD Polynomial.C (outerTensorD t₁ t₂) =
        outerTensorD (mapTensorD Polynomial.C t₁) (mapTensorD Polynomial.C t₂) := by
      funext x; simp [mapTensorD, outerTensorD]
    rw [hmap, applyLinearMapsD_outerTensorD, heq₁, heq₂]
    funext y
    simp only [outerTensorD]
    rw [pow_add]
    ring

/-- **CJZ '18 Proposition 4 (Kronecker Product Form, `cjz18_prop_4_kron`):**
If `t₁ ▷_{d₁}^{e₁} s₁` and `t₂ ▷_{d₂}^{e₂} s₂` (for `k`-tensors), then
`t₁ ⊠ t₂ ▷_{d₁ + d₂}^{e₁ + e₂} s₁ ⊠ s₂`. -/
theorem cjz18_prop_4_kron {F : Type*} [CommRing F] {k d₁ d₂ e₁ e₂ : Nat}
    {ι : Fin k → Type u} {ι' : Fin k → Type v}
    {κ : Fin k → Type u} {κ' : Fin k → Type v}
    [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {t₁ : TensorD F k ι} {s₁ : TensorD F k ι'}
    {t₂ : TensorD F k κ} {s₂ : TensorD F k κ'}
    (h₁ : TensorDegeneratesTo t₁ s₁ d₁ e₁) (h₂ : TensorDegeneratesTo t₂ s₂ d₂ e₂) :
    TensorDegeneratesTo (kronTensorD t₁ t₂) (kronTensorD s₁ s₂) (d₁ + d₂) (e₁ + e₂) := by
  obtain ⟨A₁, q₁, hdeg₁, h0₁, heq₁⟩ := h₁
  obtain ⟨A₂, q₂, hdeg₂, h0₂, heq₂⟩ := h₂
  refine ⟨kronLinearMapsD A₁ A₂, kronTensorD q₁ q₂, ?_, ?_, ?_⟩
  · intro y m hm
    simp only [kronTensorD, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases h1 : e₁ < p.1
    · rw [hdeg₁ _ _ h1, zero_mul]
    · have h2 : e₂ < p.2 := by omega
      rw [hdeg₂ _ _ h2, mul_zero]
  · intro y
    simp only [kronTensorD, Polynomial.mul_coeff_zero, h0₁, h0₂]
  · have hmap : mapTensorD Polynomial.C (kronTensorD t₁ t₂) =
        kronTensorD (mapTensorD Polynomial.C t₁) (mapTensorD Polynomial.C t₂) := by
      funext x; simp [mapTensorD, kronTensorD]
    rw [hmap, applyLinearMapsD_kronTensorD, heq₁, heq₂]
    funext y
    simp only [kronTensorD]
    rw [pow_add]
    ring

/-- Polynomial truncation to degree `≤ d`: `truncPoly d p = ∑ m ∈ range (d + 1), C (p.coeff m) * X^m`. -/
noncomputable def truncPoly {F : Type*} [CommSemiring F] (d : Nat) (p : Polynomial F) :
    Polynomial F :=
  ∑ m ∈ Finset.range (d + 1), Polynomial.C (p.coeff m) * Polynomial.X ^ m

/-- Coefficient formula for `truncPoly d p`: agrees with `p.coeff n` for `n ≤ d`, and `0` for `d < n`. -/
theorem coeff_truncPoly {F : Type*} [CommSemiring F] (d : Nat) (p : Polynomial F) (n : Nat) :
    (truncPoly d p).coeff n = if n ≤ d then p.coeff n else 0 := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n ≤ d
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hlt : m < d + 1 := Finset.mem_range.mp hm
    have hne : n ≠ m := by omega
    simp [hne]

/-- Helper: if two finite families of polynomials agree on all coefficients `≤ d`, then their
products agree on all coefficients `≤ d`. -/
private theorem coeff_prod_congr_le {F α : Type*} [CommSemiring F] (s : Finset α)
    (f g : α → Polynomial F) (d : Nat)
    (h : ∀ a ∈ s, ∀ m ≤ d, (f a).coeff m = (g a).coeff m) :
    ∀ n ≤ d, (∏ a ∈ s, f a).coeff n = (∏ a ∈ s, g a).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n _; simp
  | @insert a s ha ih =>
      intro n hn
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      rw [h a (Finset.mem_insert_self a s) p.1 (by omega)]
      rw [ih (fun b hb m hm => h b (Finset.mem_insert_of_mem hb) m hm) p.2 (by omega)]

/-- Helper: if every polynomial `f a` (`a ∈ s`) has zero coefficients above `d`, then `∏ a ∈ s, f a`
has zero coefficients above `s.card * d`. -/
private theorem coeff_prod_eq_zero_of_gt {F α : Type*} [CommSemiring F] (s : Finset α)
    (f : α → Polynomial F) (d : Nat)
    (h : ∀ a ∈ s, ∀ m, d < m → (f a).coeff m = 0) :
    ∀ n, s.card * d < n → (∏ a ∈ s, f a).coeff n = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro n hn
      simp only [Finset.card_empty, zero_mul] at hn
      simp [Polynomial.coeff_one, Nat.ne_of_gt hn]
  | @insert a s ha ih =>
      intro n hn
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul] at hn
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      by_cases h1 : d < p.1
      · rw [h a (Finset.mem_insert_self a s) p.1 h1, zero_mul]
      · have h2 : s.card * d < p.2 := by omega
        rw [ih (fun b hb m hm => h b (Finset.mem_insert_of_mem hb) m hm) p.2 h2, mul_zero]

/-- **CJZ '18 Proposition 5 (`cjz18_prop_5`):**
For `k`-tensors with `1 ≤ k`, truncating the polynomial matrices of a degree-`d` degeneration
`t ▷_d^e s` to degree `≤ d` bounds the error degree by `k * d - d`: `t ▷_d^{k * d - d} s`. -/
theorem cjz18_prop_5 {F : Type*} [CommRing F] {k d e : Nat} (hk : 1 ≤ k)
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)]
    {t : TensorD F k ι} {s : TensorD F k κ}
    (h : TensorDegeneratesTo t s d e) :
    TensorDegeneratesTo t s d (k * d - d) := by
  obtain ⟨A, q, _, h0, heq⟩ := h
  let B : ∀ j : Fin k, κ j → ι j → Polynomial F := fun j y x => truncPoly d (A j y x)
  let P : TensorD (Polynomial F) k κ := applyLinearMapsD B (mapTensorD Polynomial.C t)
  have hP_le : ∀ y n, n ≤ d → (P y).coeff n = (Polynomial.X ^ d * q y).coeff n := by
    intro y n hn
    have hy := congrFun heq y
    rw [← hy]
    simp only [P, applyLinearMapsD, mapTensorD, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact coeff_prod_congr_le Finset.univ (fun j => B j (y j) (x j)) (fun j => A j (y j) (x j)) d
      (fun j _ m hm => by simp [B, coeff_truncPoly, hm]) n hn
  have hP_gt : ∀ y n, k * d < n → (P y).coeff n = 0 := by
    intro y n hn
    simp only [P, applyLinearMapsD, mapTensorD, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0' : (∏ j : Fin k, B j (y j) (x j)).coeff n = 0 := by
      have hcard : (Finset.univ : Finset (Fin k)).card * d < n := by simpa using hn
      exact coeff_prod_eq_zero_of_gt Finset.univ (fun j => B j (y j) (x j)) d
        (fun j _ m hm => by simp [B, coeff_truncPoly, Nat.not_le.mpr hm]) n hcard
    rw [h0', zero_mul]
  let q' : TensorD (Polynomial F) k κ :=
    fun y => ∑ m ∈ Finset.range (k * d - d + 1), Polynomial.C ((P y).coeff (d + m)) * Polynomial.X ^ m
  have hq'_coeff : ∀ y m, (q' y).coeff m = if m ≤ k * d - d then (P y).coeff (d + m) else 0 := by
    intro y m
    simp only [q', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ≤ k * d - d
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hlt : r < k * d - d + 1 := Finset.mem_range.mp hr
      have hne : m ≠ r := by omega
      simp [hne]
  refine ⟨B, q', ?_, ?_, ?_⟩
  · intro y m hm
    rw [hq'_coeff]
    simp [Nat.not_le.mpr hm]
  · intro y
    rw [hq'_coeff]
    simp only [Nat.zero_le, ↓reduceIte, Nat.add_zero]
    rw [hP_le y d le_rfl, Polynomial.coeff_X_pow_mul']
    simp [h0 y]
  · funext y
    change P y = Polynomial.X ^ d * q' y
    ext n
    rw [Polynomial.coeff_X_pow_mul', hq'_coeff]
    by_cases hn : d ≤ n
    · simp only [hn, ↓reduceIte]
      by_cases hkd : n - d ≤ k * d - d
      · simp only [hkd, ↓reduceIte, Nat.add_sub_cancel' hn]
      · simp only [hkd, ↓reduceIte]
        have hgt : k * d < n := by
          have hdle : d ≤ k * d := Nat.le_mul_of_pos_left d hk
          omega
        exact hP_gt y n hgt
    · simp only [hn, ↓reduceIte]
      rw [hP_le y n (by omega), Polynomial.coeff_X_pow_mul']
      simp [hn]

/-- Predicate asserting `s` has degree-`d`, error-`e` border rank `≤ r`: `T_r(k) ▷_d^e s`. -/
def HasBorderRankDegErrD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) (r d e : Nat) : Prop :=
  TensorDegeneratesTo (unitTensorD F r k) s d e

/-- Predicate asserting `s` has approximation-degree-`d` border rank `≤ r`: `∃ e, T_r(k) ▷_d^e s`. -/
def HasBorderRankDegD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) (r d : Nat) : Prop :=
  ∃ e : Nat, HasBorderRankDegErrD s r d e

/-- Predicate asserting `s` has error-degree-`e` border rank `≤ r`: `∃ d, T_r(k) ▷_d^e s`. -/
def HasBorderRankErrD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) (r e : Nat) : Prop :=
  ∃ d : Nat, HasBorderRankDegErrD s r d e

/-- Predicate asserting `s` has algebraic border rank `≤ r`: `∃ d e, T_r(k) ▷_d^e s`. -/
def HasBorderRankD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) (r : Nat) : Prop :=
  ∃ d e : Nat, HasBorderRankDegErrD s r d e

/-- Direct rank-`r` characterization of `HasBorderRankDegErrD`: polynomial factor matrices `A`
applied to `T_r(k)` equal `X^d * q` with `deg(q) ≤ e` and `q(0) = s`. -/
theorem hasBorderRankDegErrD_iff {F : Type*} [CommRing F] {k r d e : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) :
    HasBorderRankDegErrD s r d e ↔
      ∃ (A : ∀ j : Fin k, κ j → Fin r → Polynomial F)
        (q : TensorD (Polynomial F) k κ),
        (∀ y m, e < m → (q y).coeff m = 0) ∧
        (∀ y, (q y).coeff 0 = s y) ∧
        (∀ y, (∑ i : Fin r, ∏ j : Fin k, A j (y j) i) = Polynomial.X ^ d * q y) := by
  unfold HasBorderRankDegErrD TensorDegeneratesTo
  constructor
  · rintro ⟨A, q, hdeg, h0, heq⟩
    refine ⟨A, q, hdeg, h0, fun y => ?_⟩
    have hy := congrFun heq y
    rw [mapTensorD_unitTensorD, applyLinearMapsD_unitTensorD] at hy
    exact hy
  · rintro ⟨A, q, hdeg, h0, heq⟩
    refine ⟨A, q, hdeg, h0, ?_⟩
    funext y
    rw [mapTensorD_unitTensorD, applyLinearMapsD_unitTensorD]
    exact heq y

/-- Zero-padding monotonicity of `HasBorderRankDegErrD` in the rank `r` for `1 ≤ k`. -/
theorem HasBorderRankDegErrD.mono_rank {F : Type*} [CommRing F] {k r₁ r₂ d e : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} {s : TensorD F k κ}
    (h : HasBorderRankDegErrD s r₁ d e) (hle : r₁ ≤ r₂) :
    HasBorderRankDegErrD s r₂ d e := by
  rw [hasBorderRankDegErrD_iff] at h ⊢
  obtain ⟨A, q, hdeg, h0, heq⟩ := h
  let A' : ∀ j : Fin k, κ j → Fin r₂ → Polynomial F :=
    fun j y i => if hi : i.1 < r₁ then A j y ⟨i.1, hi⟩ else 0
  refine ⟨A', q, hdeg, h0, fun y => ?_⟩
  rw [← heq y]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin r₂ => i.1 < r₁)]
  have hzero :
      (∑ i ∈ Finset.univ.filter (fun i : Fin r₂ => ¬ i.1 < r₁), ∏ j : Fin k, A' j (y j) i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : ¬ i.1 < r₁ := (Finset.mem_filter.mp hi).2
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simp [A', hnot])
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun i : Fin r₁ => (⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ : Fin r₂))
    ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
  · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin r₂ → Nat) hEq)
  · intro i hi
    have hlt : i.1 < r₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    exact ⟨⟨i.1, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro i _
    refine Finset.prod_congr rfl fun j _ => by simp [A', i.2]

/-- Cast-free axis-and-mode equivalence preserves `HasBorderRankDegErrD`. -/
theorem hasBorderRankDegErrD_of_modeEquiv {F : Type*} [CommRing F] {d d' r deg err : Nat}
    {ι : Fin d → Type u} {ι' : Fin d' → Type v}
    (σ : Fin d' ≃ Fin d) (e : ∀ j : Fin d', ι' j ≃ ι (σ j))
    (t : TensorD F d ι) (t' : TensorD F d' ι')
    (heq : ∀ x : ∀ i : Fin d, ι i, t' (fun j => (e j).symm (x (σ j))) = t x) :
    HasBorderRankDegErrD t' r deg err ↔ HasBorderRankDegErrD t r deg err := by
  rw [hasBorderRankDegErrD_iff, hasBorderRankDegErrD_iff]
  constructor
  · rintro ⟨A, q, hqdeg, hq0, hsum⟩
    refine ⟨fun i u a => A (σ.symm i)
        ((e (σ.symm i)).symm (cast (congrArg ι (σ.apply_symm_apply i).symm) u)) a,
      fun x => q (fun j => (e j).symm (x (σ j))),
      fun x m hm => hqdeg _ m hm,
      fun x => by rw [hq0, heq x],
      fun x => ?_⟩
    rw [← hsum (fun j => (e j).symm (x (σ j)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.prod_comp σ.symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    congr 2
    have h1 : cast (congrArg ι (σ.apply_symm_apply i).symm) (x i) ≍ x i := cast_heq _ _
    have h2 : x (σ (σ.symm i)) ≍ x i := dep_app_heq x (σ.apply_symm_apply i)
    exact eq_of_heq (h1.trans h2.symm)
  · rintro ⟨A, q, hqdeg, hq0, hsum⟩
    let liftY : (∀ j : Fin d', ι' j) → (∀ i : Fin d, ι i) := fun y i =>
      cast (congrArg ι (σ.apply_symm_apply i)) (e (σ.symm i) (y (σ.symm i)))
    have hlift_inv : ∀ y : ∀ j : Fin d', ι' j, (fun j => (e j).symm (liftY y (σ j))) = y := by
      intro y; funext j
      apply (e j).injective
      rw [Equiv.apply_symm_apply]
      apply eq_of_heq
      have h1 : liftY y (σ j) ≍ e (σ.symm (σ j)) (y (σ.symm (σ j))) := cast_heq _ _
      exact h1.trans (by rw [σ.symm_apply_apply j])
    refine ⟨fun j u a => A (σ j) (e j u) a, fun y => q (liftY y),
      fun y m hm => hqdeg _ m hm,
      fun y => by rw [hq0, ← heq (liftY y), hlift_inv y],
      fun y => ?_⟩
    rw [← hsum (liftY y)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hx : liftY y (σ j) = e j (y j) := by
      have h := congrFun (hlift_inv y) j
      exact (e j).symm.injective (by rw [h, Equiv.symm_apply_apply])
    rw [hx]

/-- Every exact rank-`r` tensor (`1 ≤ k`) satisfies `HasBorderRankDegErrD s r d e` for every `d, e`. -/
theorem hasBorderRankDegErrD_of_hasTensorDDecomp {F : Type*} [CommRing F] {k r : Nat}
    (hk : 1 ≤ k) {κ : Fin k → Type v} {s : TensorD F k κ} (h : HasTensorDDecomp s r)
    (d e : Nat) : HasBorderRankDegErrD s r d e := by
  have h0 : HasBorderRankDegErrD s r 0 0 :=
    ((hasTensorDDecomp_iff_unitTensorD_restricts hk s).mp h).toDegeneratesTo
  exact (h0.mono_deg hk (Nat.zero_le d)).mono_err (Nat.zero_le e)

/-- Existence of a finite degree-`d`, error-`e` border rank for every finite tensor with `1 ≤ k`. -/
theorem exists_hasBorderRankDegErrD {F : Type*} [CommRing F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) (d e : Nat) :
    ∃ r : Nat, HasBorderRankDegErrD s r d e :=
  ⟨orderDTensorRank s,
    hasBorderRankDegErrD_of_hasTensorDDecomp hk (hasTensorDDecomp_orderDTensorRank s) d e⟩

/-- Refined border rank `R_d^e(s)` (minimum `r` with `T_r(k) ▷_d^e s`). -/
noncomputable def borderRankDegErrD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) (d e : Nat) : Nat := by
  classical
  exact if h : ∃ r, HasBorderRankDegErrD s r d e then Nat.find h else 0

/-- Approximation-degree border rank `R_d(s)` (minimum `r` with `∃ e, T_r(k) ▷_d^e s`). -/
noncomputable def borderRankDegD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) (d : Nat) : Nat := by
  classical
  exact if h : ∃ r, HasBorderRankDegD s r d then Nat.find h else 0

/-- Error-degree border rank `R^e(s)` (minimum `r` with `∃ d, T_r(k) ▷_d^e s`). -/
noncomputable def borderRankErrD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) (e : Nat) : Nat := by
  classical
  exact if h : ∃ r, HasBorderRankErrD s r e then Nat.find h else 0

/-- Algebraic border rank `\underline{R}(s)` (minimum `r` with `∃ d e, T_r(k) ▷_d^e s`). -/
noncomputable def borderRankD {F : Type*} [CommRing F] {k : Nat} {κ : Fin k → Type v}
    (s : TensorD F k κ) : Nat := by
  classical
  exact if h : ∃ r, HasBorderRankD s r then Nat.find h else 0

/-- Characterization `borderRankDegErrD s d e ≤ r ↔ HasBorderRankDegErrD s r d e` for `1 ≤ k`. -/
theorem borderRankDegErrD_le_iff {F : Type*} [CommRing F] {k r d e : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    borderRankDegErrD s d e ≤ r ↔ HasBorderRankDegErrD s r d e := by
  classical
  have hex := exists_hasBorderRankDegErrD hk s d e
  simp only [borderRankDegErrD, hex, ↓reduceDIte]
  constructor
  · intro hle; exact (Nat.find_spec hex).mono_rank hk hle
  · intro h; exact Nat.find_min' hex h

/-- Characterization `borderRankDegD s d ≤ r ↔ HasBorderRankDegD s r d` for `1 ≤ k`. -/
theorem borderRankDegD_le_iff {F : Type*} [CommRing F] {k r d : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    borderRankDegD s d ≤ r ↔ HasBorderRankDegD s r d := by
  classical
  have hex : ∃ r', HasBorderRankDegD s r' d :=
    let ⟨r', hr'⟩ := exists_hasBorderRankDegErrD hk s d 0; ⟨r', 0, hr'⟩
  simp only [borderRankDegD, hex, ↓reduceDIte]
  constructor
  · intro hle
    obtain ⟨e, he⟩ := Nat.find_spec hex
    exact ⟨e, he.mono_rank hk hle⟩
  · intro h; exact Nat.find_min' hex h

/-- Characterization `borderRankErrD s e ≤ r ↔ HasBorderRankErrD s r e` for `1 ≤ k`. -/
theorem borderRankErrD_le_iff {F : Type*} [CommRing F] {k r e : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    borderRankErrD s e ≤ r ↔ HasBorderRankErrD s r e := by
  classical
  have hex : ∃ r', HasBorderRankErrD s r' e :=
    let ⟨r', hr'⟩ := exists_hasBorderRankDegErrD hk s 0 e; ⟨r', 0, hr'⟩
  simp only [borderRankErrD, hex, ↓reduceDIte]
  constructor
  · intro hle
    obtain ⟨d, hd⟩ := Nat.find_spec hex
    exact ⟨d, hd.mono_rank hk hle⟩
  · intro h; exact Nat.find_min' hex h

/-- Characterization `borderRankD s ≤ r ↔ HasBorderRankD s r` for `1 ≤ k`. -/
theorem borderRankD_le_iff {F : Type*} [CommRing F] {k r : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    borderRankD s ≤ r ↔ HasBorderRankD s r := by
  classical
  have hex : ∃ r', HasBorderRankD s r' :=
    let ⟨r', hr'⟩ := exists_hasBorderRankDegErrD hk s 0 0; ⟨r', 0, 0, hr'⟩
  simp only [borderRankD, hex, ↓reduceDIte]
  constructor
  · intro hle
    obtain ⟨d, e, hde⟩ := Nat.find_spec hex
    exact ⟨d, e, hde.mono_rank hk hle⟩
  · intro h; exact Nat.find_min' hex h

/-- `borderRankD s ≤ orderDTensorRank s` for every finite tensor with `1 ≤ k`. -/
theorem borderRankD_le_orderDTensorRank {F : Type*} [CommRing F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    borderRankD s ≤ orderDTensorRank s := by
  rw [borderRankD_le_iff hk]
  exact ⟨0, 0, hasBorderRankDegErrD_of_hasTensorDDecomp hk (hasTensorDDecomp_orderDTensorRank s) 0 0⟩

/-- `borderRankD s ≤ borderRankErrD s e` for every `e` and `1 ≤ k`. -/
theorem borderRankD_le_borderRankErrD {F : Type*} [CommRing F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) (e : Nat) :
    borderRankD s ≤ borderRankErrD s e := by
  rw [borderRankD_le_iff hk]
  obtain ⟨d, hd⟩ := (borderRankErrD_le_iff hk s).mp le_rfl
  exact ⟨d, e, hd⟩

/-- **CJZ '18 Proposition 6 (`cjz18_prop_6`):**
`R_{d₁ + d₂}^{e₁ + e₂}(s₁ ⊗ s₂) ≤ R_{d₁}^{e₁}(s₁) * R_{d₂}^{e₂}(s₂)`. -/
theorem cjz18_prop_6 {F : Type*} [CommRing F] {k ℓ d₁ d₂ e₁ e₂ : Nat}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    (s₁ : TensorD F k ι) (s₂ : TensorD F ℓ κ) :
    borderRankDegErrD (outerTensorD s₁ s₂) (d₁ + d₂) (e₁ + e₂) ≤
      borderRankDegErrD s₁ d₁ e₁ * borderRankDegErrD s₂ d₂ e₂ := by
  have hkℓ : 1 ≤ k + ℓ := by omega
  rw [borderRankDegErrD_le_iff hkℓ]
  have h₁ : HasBorderRankDegErrD s₁ (borderRankDegErrD s₁ d₁ e₁) d₁ e₁ :=
    (borderRankDegErrD_le_iff hk s₁).mp le_rfl
  have h₂ : HasBorderRankDegErrD s₂ (borderRankDegErrD s₂ d₂ e₂) d₂ e₂ :=
    (borderRankDegErrD_le_iff hℓ s₂).mp le_rfl
  exact (cjz18_prop_4_outer h₁ h₂).of_restricts_left (unitTensorD_restricts_outer F _ _ k ℓ)

/-- Submultiplicativity of `borderRankD` under `outerTensorD`:
`\underline{R}(s₁ ⊗ s₂) ≤ \underline{R}(s₁) * \underline{R}(s₂)`. -/
theorem borderRankD_outer_le {F : Type*} [CommRing F] {k ℓ : Nat}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    (s₁ : TensorD F k ι) (s₂ : TensorD F ℓ κ) :
    borderRankD (outerTensorD s₁ s₂) ≤ borderRankD s₁ * borderRankD s₂ := by
  have hkℓ : 1 ≤ k + ℓ := by omega
  rw [borderRankD_le_iff hkℓ]
  obtain ⟨d₁, e₁, h₁⟩ := (borderRankD_le_iff hk s₁).mp le_rfl
  obtain ⟨d₂, e₂, h₂⟩ := (borderRankD_le_iff hℓ s₂).mp le_rfl
  exact ⟨d₁ + d₂, e₁ + e₂,
    (cjz18_prop_4_outer h₁ h₂).of_restricts_left (unitTensorD_restricts_outer F _ _ k ℓ)⟩

/-- Submultiplicativity of `borderRankErrD` under `outerTensorD`:
`R^{e₁ + e₂}(s₁ ⊗ s₂) ≤ R^{e₁}(s₁) * R^{e₂}(s₂)`. -/
theorem borderRankErrD_outer_le {F : Type*} [CommRing F] {k ℓ e₁ e₂ : Nat}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {ι : Fin k → Type u} {κ : Fin ℓ → Type u}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)]
    (s₁ : TensorD F k ι) (s₂ : TensorD F ℓ κ) :
    borderRankErrD (outerTensorD s₁ s₂) (e₁ + e₂) ≤
      borderRankErrD s₁ e₁ * borderRankErrD s₂ e₂ := by
  have hkℓ : 1 ≤ k + ℓ := by omega
  rw [borderRankErrD_le_iff hkℓ]
  obtain ⟨d₁, h₁⟩ := (borderRankErrD_le_iff hk s₁).mp le_rfl
  obtain ⟨d₂, h₂⟩ := (borderRankErrD_le_iff hℓ s₂).mp le_rfl
  exact ⟨d₁ + d₂,
    (cjz18_prop_4_outer h₁ h₂).of_restricts_left (unitTensorD_restricts_outer F _ _ k ℓ)⟩

/-- **CJZ '18 Proposition 7 (`cjz18_prop_7`):**
For every `k`-tensor `s` (`1 ≤ k`) and approximation degree `d`,
`R_d(s) = R_d^{k * d - d}(s)`. -/
theorem cjz18_prop_7 {F : Type*} [CommRing F] {k d : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type v} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    borderRankDegD s d = borderRankDegErrD s d (k * d - d) := by
  apply le_antisymm
  · rw [borderRankDegD_le_iff hk]
    exact ⟨k * d - d, (borderRankDegErrD_le_iff hk s).mp le_rfl⟩
  · rw [borderRankDegErrD_le_iff hk]
    obtain ⟨e, he⟩ := (borderRankDegD_le_iff hk s).mp le_rfl
    exact cjz18_prop_5 hk he

/-- **Exact Order-3 Border-Rank Bridge (`hasBorderRankD_toTensorD_iff_hasCurveBorderRankLe`):**
For every 3-tensor `T : Tensor3 F a b c`, `HasBorderRankD (toTensorD T) r` is equivalent to
`PNP.KoszulFlatteningTensorCore.HasCurveBorderRankLe T r`. -/
theorem hasBorderRankD_toTensorD_iff_hasCurveBorderRankLe {F : Type*} [CommRing F]
    {a b c r : Nat} (T : Tensor3 F a b c) :
    HasBorderRankD (toTensorD T) r ↔ HasCurveBorderRankLe T r := by
  constructor
  · rintro ⟨d, e, h⟩
    rw [hasBorderRankDegErrD_iff] at h
    obtain ⟨A, q, _, hq0, heq⟩ := h
    let rem : Tensor3 (Polynomial F) a b c :=
      fun i j k => Polynomial.divX (q (fun m => match m with
        | ⟨0, _⟩ => i
        | ⟨1, _⟩ => j
        | ⟨2, _⟩ => k))
    refine ⟨d, fun t i => A 0 i t, fun t j => A 1 j t, fun t k => A 2 k t, rem, ?_⟩
    intro i j k
    let y : ∀ m : Fin 3, Fin (![a, b, c] m)
      | ⟨0, _⟩ => i
      | ⟨1, _⟩ => j
      | ⟨2, _⟩ => k
    have hy := heq y
    simp only [Fin.prod_univ_three] at hy
    change ∑ t : Fin r, A 0 i t * A 1 j t * A 2 k t = _
    rw [hy]
    have hq_split : q y = Polynomial.C (T i j k) + Polynomial.X * Polynomial.divX (q y) := by
      have hx := Polynomial.X_mul_divX_add (q y)
      rw [hq0 y] at hx
      change q y = Polynomial.C (toTensorD T y) + Polynomial.X * Polynomial.divX (q y)
      rw [add_comm]
      exact hx.symm
    rw [hq_split, mul_add, ← mul_assoc, ← pow_succ]
  · rintro ⟨d, u, v, w, rem, heq⟩
    let q : TensorD (Polynomial F) 3 (fun m : Fin 3 => Fin (![a, b, c] m)) :=
      fun y => Polynomial.C (T (y 0) (y 1) (y 2)) + Polynomial.X * rem (y 0) (y 1) (y 2)
    let e : Nat := Finset.univ.sup (fun y => (q y).natDegree)
    refine ⟨d, e, ?_⟩
    rw [hasBorderRankDegErrD_iff]
    let A : ∀ m : Fin 3, Fin (![a, b, c] m) → Fin r → Polynomial F
      | ⟨0, _⟩ => fun i t => u t i
      | ⟨1, _⟩ => fun j t => v t j
      | ⟨2, _⟩ => fun k t => w t k
    refine ⟨A, q, ?_, ?_, ?_⟩
    · intro y m hm
      have hle : (q y).natDegree ≤ e := Finset.le_sup (f := fun z => (q z).natDegree) (Finset.mem_univ y)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hm)
    · intro y
      simp [q, toTensorD]
    · intro y
      simp only [Fin.prod_univ_three, A, q]
      rw [heq (y 0) (y 1) (y 2), mul_add, ← mul_assoc, ← pow_succ]

/-- **Exact Order-3 Border-Rank Equality (`borderRankD_toTensorD_eq_curveBorderRank`):**
`borderRankD (toTensorD T) = KoszulFlatteningTensorCore.curveBorderRank T`. -/
theorem borderRankD_toTensorD_eq_curveBorderRank {F : Type*} [CommRing F] {a b c : Nat}
    (T : Tensor3 F a b c) :
    borderRankD (toTensorD T) = curveBorderRank T := by
  apply le_antisymm
  · rw [borderRankD_le_iff (by decide : 1 ≤ 3), hasBorderRankD_toTensorD_iff_hasCurveBorderRankLe]
    exact hasCurveBorderRankLe_curveBorderRank T
  · apply curveBorderRank_le_of_hasCurveBorderRankLe
    rw [← hasBorderRankD_toTensorD_iff_hasCurveBorderRankLe]
    exact (borderRankD_le_iff (by decide : 1 ≤ 3) (toTensorD T)).mp le_rfl

/-! ## Section 3: Repaired Theorem 8, Remark 9, & Corollaries 10–12 -/

/-- Predicate asserting that `F` contains `n` distinct nonzero elements (equivalent to `|F| ≥ n + 1`
when `F` is finite, and automatic whenever `[Infinite F]`). -/
def HasDistinctNonzeroPoints (F : Type*) [Zero F] (n : Nat) : Prop :=
  ∃ α : Fin n → F, Function.Injective α ∧ ∀ j : Fin n, α j ≠ 0

/-- Extract `n` distinct nonzero elements from any field `F` with `|F| ≥ n + 1` (or `[Infinite F]`). -/
theorem hasDistinctNonzeroPoints_of_card {F : Type*} [Zero F] (n : Nat)
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), n + 1 ≤ @Fintype.card F hFin) :
    HasDistinctNonzeroPoints F n := by
  classical
  obtain ⟨S, hScard⟩ := exists_finset_card_of_infinite_or_le (n + 1) hF
  let T : Finset F := S.erase 0
  have hTcard : n ≤ T.card := by
    by_cases h0 : (0 : F) ∈ S
    · have hc : T.card = S.card - 1 := Finset.card_erase_of_mem h0
      omega
    · have hc : T = S := Finset.erase_eq_of_notMem h0
      rw [hc, hScard]
      omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hTcard
  let e : Fin n ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
  refine ⟨fun j => (e j).1, ?_, ?_⟩
  · intro j₁ j₂ hEq
    exact e.injective (Subtype.ext hEq)
  · intro j
    have hmem : (e j).1 ∈ T := hUsub (e j).2
    exact (Finset.mem_erase.mp hmem).1

/-- Any `[Infinite F]` has `n` distinct nonzero elements for every `n`. -/
theorem hasDistinctNonzeroPoints_of_infinite {F : Type*} [Zero F] [Infinite F] (n : Nat) :
    HasDistinctNonzeroPoints F n :=
  hasDistinctNonzeroPoints_of_card n (Or.inl inferInstance)

/-- Monotonicity of `HasDistinctNonzeroPoints` in `n`. -/
theorem HasDistinctNonzeroPoints.mono {F : Type*} [Zero F] {n₁ n₂ : Nat}
    (h : HasDistinctNonzeroPoints F n₂) (hle : n₁ ≤ n₂) : HasDistinctNonzeroPoints F n₁ := by
  obtain ⟨α, hinj, hnz⟩ := h
  refine ⟨fun j => α ⟨j.1, lt_of_lt_of_le j.2 hle⟩, ?_, fun j => hnz _⟩
  intro j₁ j₂ hEq
  exact Fin.ext (congrArg (Fin.val : Fin n₂ → Nat) (hinj hEq))

/-- **Lagrange Evaluation-at-Zero Identity (`lagrange_eval_zero`):**
Given `e + 1` distinct points `α : Fin (e + 1) → F` in a field `F`, define
`β j = ∏_{m ≠ j} α_m * (α_m - α_j)⁻¹`. Then every polynomial `p : Polynomial F` of degree `≤ e`
satisfies `∑ j, β j * p.eval (α j) = p.coeff 0`. -/
theorem lagrange_eval_zero {F : Type*} [Field F] {e : Nat}
    (α : Fin (e + 1) → F) (hinj : Function.Injective α)
    (p : Polynomial F) (hdeg : ∀ m, e < m → p.coeff m = 0) :
    (∑ j : Fin (e + 1),
      (∏ m ∈ Finset.univ.erase j, α m * (α m - α j)⁻¹) * p.eval (α j)) = p.coeff 0 := by
  classical
  let L : Fin (e + 1) → Polynomial F := fun j =>
    ∏ m ∈ Finset.univ.erase j,
      Polynomial.C ((α j - α m)⁻¹) * (Polynomial.X - Polynomial.C (α m))
  let P : Polynomial F := (∑ j : Fin (e + 1), Polynomial.C (p.eval (α j)) * L j) - p
  have hL_eval_self : ∀ j : Fin (e + 1), (L j).eval (α j) = 1 := by
    intro j
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun m hm => ?_
    have hne : α j - α m ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hm).1 (hinj h.symm))
    exact inv_mul_cancel₀ hne
  have hL_eval_ne : ∀ j r : Fin (e + 1), r ≠ j → (L j).eval (α r) = 0 := by
    intro j r hrj
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩) (by simp)
  have hP_eval : ∀ r : Fin (e + 1), P.eval (α r) = 0 := by
    intro r
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [Finset.sum_eq_single r]
    · rw [hL_eval_self r, mul_one, sub_self]
    · intro j _ hne
      rw [hL_eval_ne j r hne.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hL_coeff : ∀ j : Fin (e + 1), ∀ m, e < m → (L j).coeff m = 0 := by
    intro j m hm
    have hcard : (Finset.univ.erase j : Finset (Fin (e + 1))).card * 1 < m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    refine coeff_prod_eq_zero_of_gt (Finset.univ.erase j)
      (fun r => Polynomial.C ((α j - α r)⁻¹) * (Polynomial.X - Polynomial.C (α r))) 1 ?_ m hcard
    intro r _ n hn
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    have hn1 : 1 ≠ n := by omega
    have hn0 : n ≠ 0 := by omega
    simp [hn1, hn0]
  have hP_zero : P = 0 := by
    by_contra hPne
    have hP_deg : P.natDegree ≤ e := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      rw [hdeg m hm, sub_zero]
      refine Finset.sum_eq_zero fun j _ => by rw [hL_coeff j m hm, mul_zero]
    have himg : (Finset.univ.image α) ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hP_eval r
    have hcard : e + 1 ≤ P.natDegree := by
      calc e + 1 = (Finset.univ : Finset (Fin (e + 1))).card := by simp
        _ = (Finset.univ.image α).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have h0 := congrArg (Polynomial.eval 0) hP_zero
  simp only [P, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at h0
  rw [Polynomial.coeff_zero_eq_eval_zero, ← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hneg : -(α m - α j) = α j - α m := by ring
  rw [← hneg, inv_neg]
  ring

/-- **CJZ '18 Theorem 8 (Repaired `[CJZ18-E1]` — `cjz18_theorem_8`):**
Let `t, s` be `k`-tensors (`1 ≤ k`) over a field `F` containing `e + 1` distinct nonzero elements
(e.g., `|F| ≥ e + 2`). If `t ▷_d^e s`, then `t ⊠ T_{e+1}(k) ≥ s`.
Crucially, `β_j α_j^{-d}` is applied ONLY to leg `0` while legs `1..k-1` use `A_i(α_j)` without
`β_j`, repairing the published proof's extraneous `β_j^k` factor. -/
theorem cjz18_theorem_8 {F : Type*} [Field F] {k d e : Nat} (hk : 1 ≤ k)
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)]
    {t : TensorD F k ι} {s : TensorD F k κ}
    (hdeg : TensorDegeneratesTo t s d e)
    (hF : HasDistinctNonzeroPoints F (e + 1)) :
    TensorRestrictsTo (kronTensorD t (unitTensorD F (e + 1) k)) s := by
  classical
  obtain ⟨A, q, hqdeg, hq0, heq⟩ := hdeg
  obtain ⟨α, hinj, hnz⟩ := hF
  let β : Fin (e + 1) → F := fun j => ∏ m ∈ Finset.univ.erase j, α m * (α m - α j)⁻¹
  let i0 : Fin k := ⟨0, hk⟩
  let B : ∀ i : Fin k, κ i → (ι i × Fin (e + 1)) → F := fun i y p =>
    if i = i0 then β p.2 * (α p.2 ^ d)⁻¹ * (A i y p.1).eval (α p.2)
    else (A i y p.1).eval (α p.2)
  refine ⟨B, ?_⟩
  funext y
  simp only [applyLinearMapsD, kronTensorD, unitTensorD]
  let eIdx : ((∀ i, ι i) × (Fin k → Fin (e + 1))) ≃ (∀ i, ι i × Fin (e + 1)) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
  have hcollapse :
      (∑ x : ∀ i, ι i, ∑ c : Fin k → Fin (e + 1),
          (∏ i : Fin k, B i (y i) (x i, c i)) *
            (t x * ∑ j : Fin (e + 1), ∏ i : Fin k, if c i = j then (1 : F) else 0)) =
      ∑ j : Fin (e + 1), ∑ x : ∀ i, ι i, (∏ i : Fin k, B i (y i) (x i, j)) * t x := by
    calc
      (∑ x : ∀ i, ι i, ∑ c : Fin k → Fin (e + 1),
          (∏ i : Fin k, B i (y i) (x i, c i)) *
            (t x * ∑ j : Fin (e + 1), ∏ i : Fin k, if c i = j then (1 : F) else 0))
          = ∑ x : ∀ i, ι i, ∑ j : Fin (e + 1),
              (∑ c : Fin k → Fin (e + 1),
                ∏ i : Fin k, (B i (y i) (x i, c i) * if c i = j then (1 : F) else 0)) * t x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have h1 : ∀ c : Fin k → Fin (e + 1),
                (∏ i : Fin k, B i (y i) (x i, c i)) *
                  (t x * ∑ j : Fin (e + 1), ∏ i : Fin k, if c i = j then (1 : F) else 0) =
                ∑ j : Fin (e + 1),
                  (∏ i : Fin k, (B i (y i) (x i, c i) * if c i = j then (1 : F) else 0)) * t x := by
              intro c
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.prod_mul_distrib]; ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j : Fin (e + 1), ∑ x : ∀ i, ι i, (∏ i : Fin k, B i (y i) (x i, j)) * t x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
            congr 1
            rw [← Fintype.prod_sum
              (fun i u => B i (y i) (x i, u) * if u = j then (1 : F) else 0)]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro u _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ j) h
  change (∑ x : ∀ i, ι i, ∑ c : Fin k → Fin (e + 1),
      (∏ i : Fin k, B i (y i) (x i, c i)) *
        (t x * ∑ j : Fin (e + 1), ∏ i : Fin k, if c i = j then (1 : F) else 0)) = s y
  rw [hcollapse]
  have hterm : ∀ j : Fin (e + 1),
      (∑ x : ∀ i, ι i, (∏ i : Fin k, B i (y i) (x i, j)) * t x) = β j * (q y).eval (α j) := by
    intro j
    have hprod : ∀ x : ∀ i, ι i,
        (∏ i : Fin k, B i (y i) (x i, j)) =
          β j * (α j ^ d)⁻¹ * ∏ i : Fin k, (A i (y i) (x i)).eval (α j) := by
      intro x
      rw [← Finset.mul_prod_erase Finset.univ (fun i => B i (y i) (x i, j)) (Finset.mem_univ i0)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (A i (y i) (x i)).eval (α j))
        (Finset.mem_univ i0)]
      simp only [B, ↓reduceIte, mul_assoc]
      congr 3
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    simp_rw [hprod]
    have hsum :
        (∑ x : ∀ i, ι i, (β j * (α j ^ d)⁻¹ * ∏ i : Fin k, (A i (y i) (x i)).eval (α j)) * t x) =
        β j * (α j ^ d)⁻¹ * (applyLinearMapsD A (mapTensorD Polynomial.C t) y).eval (α j) := by
      simp only [applyLinearMapsD, mapTensorD, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_prod, Polynomial.eval_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, heq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : α j ^ d ≠ 0 := pow_ne_zero d (hnz j)
    calc β j * (α j ^ d)⁻¹ * (α j ^ d * (q y).eval (α j))
        = β j * ((α j ^ d)⁻¹ * α j ^ d) * (q y).eval (α j) := by ring
      _ = β j * (q y).eval (α j) := by rw [inv_mul_cancel₀ hpow, mul_one]
  simp_rw [hterm]
  rw [lagrange_eval_zero α hinj (q y) (hqdeg y), hq0 y]

/-- Rank-bound form of CJZ '18 Theorem 8: if `t ▷_d^e s` (`1 ≤ k`) and `|F| ≥ e + 2`, then
`R(s) ≤ (e + 1) * R(t)`. -/
theorem cjz18_theorem_8_rank {F : Type*} [Field F] {k d e : Nat} (hk : 1 ≤ k)
    {ι : Fin k → Type u} {κ : Fin k → Type v} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {t : TensorD F k ι} {s : TensorD F k κ}
    (hdeg : TensorDegeneratesTo t s d e)
    (hF : HasDistinctNonzeroPoints F (e + 1)) :
    orderDTensorRank s ≤ (e + 1) * orderDTensorRank t := by
  have hres := cjz18_theorem_8 hk hdeg hF
  calc orderDTensorRank s
      ≤ orderDTensorRank (kronTensorD t (unitTensorD F (e + 1) k)) :=
        orderDTensorRank_le_of_restricts hres
    _ ≤ orderDTensorRank t * orderDTensorRank (unitTensorD F (e + 1) k) :=
        orderDTensorRank_kron_le t (unitTensorD F (e + 1) k)
    _ ≤ orderDTensorRank t * (e + 1) :=
        Nat.mul_le_mul_left _ (orderDTensorRank_unitTensorD_le F (e + 1) k)
    _ = (e + 1) * orderDTensorRank t := Nat.mul_comm _ _

/-- **CJZ '18 Remark 9 Tensor (`χ_d(k)`):**
`chiTensorD F d k a = 1` if `∑ i : Fin k, (a i).1 = d`, else `0`. -/
def chiTensorD (F : Type*) [Zero F] [One F] (d k : Nat) :
    TensorD F k (fun _ => Fin (d + 1)) :=
  fun a => if (∑ i : Fin k, (a i).1) = d then 1 else 0

/-- Helper: exact `d`-th coefficient of a product of `k` polynomials equals the sum over weak
`k`-compositions `a : Fin k → Fin (d + 1)` summing to `d`. -/
private theorem coeff_fin_prod_eq_sum_comp {F : Type*} [CommSemiring F] :
    ∀ (k d : Nat) (p : Fin k → Polynomial F),
      (∏ i : Fin k, p i).coeff d =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin (d + 1) => (∑ i : Fin k, (a i).1) = d),
          ∏ i : Fin k, (p i).coeff (a i).1
  | 0, d, p => by
      by_cases hd : d = 0
      · subst hd; simp [Polynomial.coeff_one]
      · simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one, hd, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a ha => ?_
        have h := (Finset.mem_filter.mp ha).2
        simp at h
        exact absurd h.symm hd
  | k + 1, d, p => by
      classical
      rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
      have hsub : ∀ q ∈ Finset.antidiagonal d,
          (p 0).coeff q.1 * (∏ i : Fin k, p i.succ).coeff q.2 =
          ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → Fin (d + 1) =>
              (a 0).1 = q.1 ∧ (∑ i : Fin k, (a i.succ).1) = q.2),
            ∏ i : Fin (k + 1), (p i).coeff (a i).1 := by
        intro q hq
        have hsum : q.1 + q.2 = d := Finset.mem_antidiagonal.mp hq
        rw [coeff_fin_prod_eq_sum_comp k q.2 (fun i => p i.succ), Finset.mul_sum]
        refine Finset.sum_nbij
          (fun b : Fin k → Fin (q.2 + 1) =>
            Fin.cons (⟨q.1, by omega⟩ : Fin (d + 1)) (fun i => ⟨(b i).1, by omega⟩))
          ?_ ?_ ?_ ?_
        · intro b hb
          have hbs := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hbs⟩)
        · intro b₁ _ b₂ _ hEq
          funext i
          have hi := congrFun hEq i.succ
          simp only [Fin.cons_succ] at hi
          exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → Nat) hi)
        · intro a ha
          obtain ⟨ha0, has⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hle_b : ∀ i : Fin k, (a i.succ).1 ≤ q.2 := by
            intro i
            rw [← has]
            exact Finset.single_le_sum (f := fun j => (a j.succ).1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          refine ⟨fun i => ⟨(a i.succ).1, Nat.lt_succ_of_le (hle_b i)⟩, ?_, ?_⟩
          · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, has⟩)
          · funext i
            refine Fin.cases ?_ ?_ i
            · exact Fin.ext ha0.symm
            · intro j; exact Fin.ext rfl
        · intro b _
          rw [Fin.prod_univ_succ]
          simp
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.sum_univ_succ]
        constructor
        · rintro ⟨q, hq, ha0, has⟩; omega
        · intro hsum
          exact ⟨((a 0).1, ∑ i : Fin k, (a i.succ).1), hsum, rfl, rfl⟩
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a h₁ h₂
        have ha₁ := (Finset.mem_filter.mp h₁).2
        have ha₂ := (Finset.mem_filter.mp h₂).2
        exact hne (Prod.ext (ha₁.1.symm.trans ha₂.1) (ha₁.2.symm.trans ha₂.2))

/-- Exact cardinality of weak `k`-compositions of `d`:
`|{a : Fin k → Fin (d + 1) | ∑ i, a i = d}| = Nat.choose (k + d - 1) d` for `1 ≤ k`. -/
theorem card_weak_compositions :
    ∀ (k d : Nat), 1 ≤ k →
      (Finset.univ.filter (fun a : Fin k → Fin (d + 1) => (∑ i : Fin k, (a i).1) = d)).card =
        Nat.choose (k + d - 1) d
  | 0, _, hk => by omega
  | 1, d, _ => by
      have hcard :
          (Finset.univ.filter (fun a : Fin 1 → Fin (d + 1) => (∑ i : Fin 1, (a i).1) = d)) =
          {fun _ => ⟨d, Nat.lt_succ_self d⟩} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one,
          Finset.mem_singleton]
        constructor
        · intro h; funext i; fin_cases i; exact Fin.ext h
        · intro h; subst h; rfl
      rw [hcard, Finset.card_singleton, show 1 + d - 1 = d by omega, Nat.choose_self]
  | k + 2, 0, _ => by
      have hcard :
          (Finset.univ.filter (fun a : Fin (k + 2) → Fin 1 => (∑ i : Fin (k + 2), (a i).1) = 0)) =
          {fun _ => 0} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.ext (by omega)
        · intro h; subst h; simp
      rw [hcard, Finset.card_singleton, Nat.choose_zero_right]
  | k + 2, d + 1, _ => by
      classical
      let S := Finset.univ.filter
        (fun a : Fin (k + 2) → Fin (d + 2) => (∑ i : Fin (k + 2), (a i).1) = d + 1)
      let S0 := S.filter (fun a => (a 0).1 = 0)
      let S1 := S.filter (fun a => ¬ (a 0).1 = 0)
      have hsplit : S.card = S0.card + S1.card :=
        (Finset.card_filter_add_card_filter_not (s := S) (fun a => (a 0).1 = 0)).symm
      have hS0 : S0.card = Nat.choose (k + 1 + (d + 1) - 1) (d + 1) := by
        rw [← card_weak_compositions (k + 1) (d + 1) (by omega)]
        symm
        refine Finset.card_nbij (fun b : Fin (k + 1) → Fin (d + 2) => Fin.cons 0 b) ?_ ?_ ?_
        · intro b hb
          have hbs : (∑ i : Fin (k + 1), (b i).1) = d + 1 :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          refine Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
          simpa [Fin.sum_univ_succ] using hbs
        · intro b₁ _ b₂ _ hEq
          funext i
          have := congrFun hEq i.succ
          simpa using this
        · intro a ha
          have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          have haS : (∑ i : Fin (k + 2), (a i).1) = d + 1 := (Finset.mem_filter.mp ha'.1).2
          have ha0 : (a 0).1 = 0 := ha'.2
          rw [Fin.sum_univ_succ] at haS
          refine ⟨fun i => a i.succ, ?_, ?_⟩
          · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            change (∑ i : Fin (k + 1), (a i.succ).1) = d + 1
            omega
          · funext i
            refine Fin.cases ?_ (fun _ => rfl) i
            exact Fin.ext ha0.symm
      have hS1 : S1.card = Nat.choose (k + 2 + d - 1) d := by
        rw [← card_weak_compositions (k + 2) d (by omega)]
        symm
        refine Finset.card_nbij
          (fun b : Fin (k + 2) → Fin (d + 1) =>
            Fin.cons (⟨(b 0).1 + 1, by omega⟩ : Fin (d + 2)) (fun i => ⟨(b i.succ).1, by omega⟩))
          ?_ ?_ ?_
        · intro b hb
          have hbs : (∑ i : Fin (k + 2), (b i).1) = d :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          rw [Fin.sum_univ_succ] at hbs
          refine Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
          · dsimp only
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · dsimp only
            simp only [Fin.cons_zero]
            omega
        · intro b₁ _ b₂ _ hEq
          funext i
          refine Fin.cases ?_ ?_ i
          · have h0 : (b₁ 0).1 + 1 = (b₂ 0).1 + 1 :=
              congrArg (Fin.val : Fin (d + 2) → Nat) (congrFun hEq 0)
            exact Fin.ext (by omega)
          · intro j
            have hj : (b₁ j.succ).1 = (b₂ j.succ).1 :=
              congrArg (Fin.val : Fin (d + 2) → Nat) (congrFun hEq j.succ)
            exact Fin.ext hj
        · intro a ha
          have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          have haS : (∑ i : Fin (k + 2), (a i).1) = d + 1 := (Finset.mem_filter.mp ha'.1).2
          have ha0 : (a 0).1 ≠ 0 := ha'.2
          rw [Fin.sum_univ_succ] at haS
          have hle0 : (a 0).1 - 1 ≤ d := by omega
          have hle_succ : ∀ i : Fin (k + 1), (a i.succ).1 ≤ d := by
            intro i
            have hs : (a i.succ).1 ≤ ∑ j : Fin (k + 1), (a j.succ).1 :=
              Finset.single_le_sum (f := fun j => (a j.succ).1) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ i)
            omega
          refine ⟨Fin.cons (⟨(a 0).1 - 1, Nat.lt_succ_of_le hle0⟩ : Fin (d + 1))
            (fun i => ⟨(a i.succ).1, Nat.lt_succ_of_le (hle_succ i)⟩), ?_, ?_⟩
          · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · funext i
            refine Fin.cases ?_ ?_ i
            · exact Fin.ext (by simp; omega)
            · intro j; exact Fin.ext rfl
      change S.card = Nat.choose (k + 2 + (d + 1) - 1) (d + 1)
      rw [hsplit, hS0, hS1]
      have heq1 : k + 2 + (d + 1) - 1 = (k + d + 1) + 1 := by omega
      have heq2 : k + 1 + (d + 1) - 1 = k + d + 1 := by omega
      have heq3 : k + 2 + d - 1 = k + d + 1 := by omega
      rw [heq1, heq2, heq3, Nat.add_comm, ← Nat.choose_succ_succ]

/-- `chiTensorD F d k` restricts from `unitTensorD F (Nat.choose (k + d - 1) d) k` over every
commutative semiring `F` (for `1 ≤ k`). -/
theorem unitTensorD_restricts_chiTensorD (F : Type*) [CommSemiring F] {k : Nat} (hk : 1 ≤ k)
    (d : Nat) :
    TensorRestrictsTo (unitTensorD F (Nat.choose (k + d - 1) d) k) (chiTensorD F d k) := by
  classical
  let S := Finset.univ.filter (fun a : Fin k → Fin (d + 1) => (∑ i : Fin k, (a i).1) = d)
  have hcard : S.card = Nat.choose (k + d - 1) d := card_weak_compositions k d hk
  let e : Fin (Nat.choose (k + d - 1) d) ≃ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  refine ⟨fun i y r => if y = (e r).1 i then 1 else 0, ?_⟩
  funext y
  rw [applyLinearMapsD_unitTensorD]
  rw [Equiv.sum_comp e (fun a : S => ∏ i : Fin k, if y i = a.1 i then (1 : F) else 0)]
  rw [Finset.sum_coe_sort S (fun a => ∏ i : Fin k, if y i = a i then (1 : F) else 0)]
  unfold chiTensorD
  by_cases hy : (∑ i : Fin k, (y i).1) = d
  · simp only [hy, ↓reduceIte]
    have hmem : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rw [Finset.sum_eq_single y]
    · simp
    · intro a _ hne
      have hdiff : ∃ i : Fin k, y i ≠ a i := by
        by_contra hall; push Not at hall
        exact hne (funext fun i => (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hdiff
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    · intro h; exact absurd hmem h
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : y ≠ a := fun h => hy (h ▸ (Finset.mem_filter.mp ha).2)
    have hdiff : ∃ i : Fin k, y i ≠ a i := by
      by_contra hall; push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hdiff
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Rank upper bound `orderDTensorRank (chiTensorD F d k) ≤ Nat.choose (k + d - 1) d` for `1 ≤ k`. -/
theorem orderDTensorRank_chiTensorD_le (F : Type*) [CommSemiring F] {k : Nat} (hk : 1 ≤ k)
    (d : Nat) :
    orderDTensorRank (chiTensorD F d k) ≤ Nat.choose (k + d - 1) d :=
  (orderDTensorRank_le_of_restricts (unitTensorD_restricts_chiTensorD F hk d)).trans
    (orderDTensorRank_unitTensorD_le F _ k)

/-- **CJZ '18 Remark 9 (Characteristic-Free Small-Field Debordering, `cjz18_remark_9`):**
Over **every** commutative ring `F` (including `𝔽₂`), if `t ▷_d^e s` (`1 ≤ k`), then:
1. `t ⊠ χ_d(k) ≥ s`,
2. `t ⊠ T_{C(k + d - 1, d)}(k) ≥ s`, and
3. `R(s) ≤ Nat.choose (k + d - 1) d * R(t)` (with `Nat.choose (k + d - 1) d = Nat.choose (k + d - 1) (k - 1)`). -/
theorem cjz18_remark_9 {F : Type*} [CommRing F] {k d e : Nat} (hk : 1 ≤ k)
    {ι : Fin k → Type} {κ : Fin k → Type v} [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]
    {t : TensorD F k ι} {s : TensorD F k κ}
    (hdeg : TensorDegeneratesTo t s d e) :
    TensorRestrictsTo (kronTensorD t (chiTensorD F d k)) s ∧
    TensorRestrictsTo (kronTensorD t (unitTensorD F (Nat.choose (k + d - 1) d) k)) s ∧
    orderDTensorRank s ≤ Nat.choose (k + d - 1) d * orderDTensorRank t ∧
    Nat.choose (k + d - 1) d = Nat.choose (k + d - 1) (k - 1) := by
  classical
  obtain ⟨A, q, _, hq0, heq⟩ := hdeg
  have hchi : TensorRestrictsTo (kronTensorD t (chiTensorD F d k)) s := by
    let B : ∀ i : Fin k, κ i → (ι i × Fin (d + 1)) → F := fun i y p => (A i y p.1).coeff p.2.1
    refine ⟨B, ?_⟩
    funext y
    simp only [applyLinearMapsD, kronTensorD, chiTensorD]
    let eIdx : ((∀ i, ι i) × (Fin k → Fin (d + 1))) ≃ (∀ i, ι i × Fin (d + 1)) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    have hsum :
        (∑ x : ∀ i, ι i, ∑ a : Fin k → Fin (d + 1),
            (∏ i : Fin k, B i (y i) (x i, a i)) *
              (t x * if (∑ i : Fin k, (a i).1) = d then (1 : F) else 0)) =
        (applyLinearMapsD A (mapTensorD Polynomial.C t) y).coeff d := by
      simp only [applyLinearMapsD, mapTensorD, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [coeff_fin_prod_eq_sum_comp k d (fun i => A i (y i) (x i)), Finset.sum_mul,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp [B]
    change (∑ x : ∀ i, ι i, ∑ a : Fin k → Fin (d + 1),
        (∏ i : Fin k, B i (y i) (x i, a i)) *
          (t x * if (∑ i : Fin k, (a i).1) = d then (1 : F) else 0)) = s y
    rw [hsum, heq, Polynomial.coeff_X_pow_mul']
    simp [hq0 y]
  have hunit : TensorRestrictsTo (kronTensorD t (unitTensorD F (Nat.choose (k + d - 1) d) k)) s :=
    ((TensorRestrictsTo.refl t).kron (unitTensorD_restricts_chiTensorD F hk d)).trans hchi
  have hrank : orderDTensorRank s ≤ Nat.choose (k + d - 1) d * orderDTensorRank t := by
    calc orderDTensorRank s
        ≤ orderDTensorRank (kronTensorD t (unitTensorD F (Nat.choose (k + d - 1) d) k)) :=
          orderDTensorRank_le_of_restricts hunit
      _ ≤ orderDTensorRank t * orderDTensorRank (unitTensorD F (Nat.choose (k + d - 1) d) k) :=
          orderDTensorRank_kron_le _ _
      _ ≤ orderDTensorRank t * Nat.choose (k + d - 1) d :=
          Nat.mul_le_mul_left _ (orderDTensorRank_unitTensorD_le F _ k)
      _ = Nat.choose (k + d - 1) d * orderDTensorRank t := Nat.mul_comm _ _
  have hsymm : Nat.choose (k + d - 1) d = Nat.choose (k + d - 1) (k - 1) := by
    have hle : d ≤ k + d - 1 := by omega
    rw [← Nat.choose_symm hle]
    congr 1
    omega
  exact ⟨hchi, hunit, hrank, hsymm⟩

/-- Order sum of a finite family `ks : Fin n → Nat` defined recursively for clean dependent typing. -/
def sumOrders : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, ks => sumOrders (fun i => ks i.castSucc) + ks (Fin.last _)

/-- `sumOrders ks` equals the standard `Finset` sum `∑ i : Fin n, ks i`. -/
theorem sumOrders_eq_sum : ∀ {n : Nat} (ks : Fin n → Nat), sumOrders ks = ∑ i : Fin n, ks i
  | 0, _ => by simp [sumOrders]
  | _ + 1, ks => by
      rw [sumOrders, Fin.sum_univ_castSucc, sumOrders_eq_sum]

/-- Mode index family for the `n`-fold outer tensor product of `ks i`-tensors. -/
def outerProdFinIdx : ∀ {n : Nat} {ks : Fin n → Nat},
    (∀ i : Fin n, Fin (ks i) → Type u) → Fin (sumOrders ks) → Type u
  | 0, _, _ => Fin.elim0
  | _ + 1, _, ιs => Fin.append (outerProdFinIdx (fun i => ιs i.castSucc)) (ιs (Fin.last _))

/-- Explicit `Fintype` builder on every mode of `outerProdFinIdx ιs`. -/
@[instance_reducible] def fintypeOuterProdFinIdx : ∀ {n : Nat} {ks : Fin n → Nat}
    {ιs : ∀ i : Fin n, Fin (ks i) → Type u}
    (_h : ∀ i j, Fintype (ιs i j)) (m : Fin (sumOrders ks)), Fintype (outerProdFinIdx ιs m)
  | 0, _, _, _, m => Fin.elim0 m
  | _ + 1, _, _, h, m =>
      fintypeFinAppend (fintypeOuterProdFinIdx (fun i j => h i.castSucc j)) (h (Fin.last _)) m

/-- `Fintype` instance on every mode of `outerProdFinIdx ιs`. -/
instance instFintypeOuterProdFinIdx {n : Nat} {ks : Fin n → Nat}
    {ιs : ∀ i : Fin n, Fin (ks i) → Type u} [h : ∀ i j, Fintype (ιs i j)] :
    ∀ m : Fin (sumOrders ks), Fintype (outerProdFinIdx ιs m) :=
  fintypeOuterProdFinIdx h

/-- `n`-fold outer tensor product `t_1 ⊗ ⋯ ⊗ t_n`. -/
def outerProdFinD {F : Type*} [CommSemiring F] : ∀ {n : Nat} {ks : Fin n → Nat}
    {ιs : ∀ i : Fin n, Fin (ks i) → Type u},
    (∀ i : Fin n, TensorD F (ks i) (ιs i)) → TensorD F (sumOrders ks) (outerProdFinIdx ιs)
  | 0, _, _, _ => fun _ => 1
  | _ + 1, _, _, ts => outerTensorD (outerProdFinD (fun i => ts i.castSucc)) (ts (Fin.last _))

/-- Iterated `n`-fold version of Proposition 4 for `outerProdFinD`. -/
theorem tensorDegeneratesTo_outerProdFinD {F : Type*} [CommRing F] :
    ∀ {n : Nat} {ks : Fin n → Nat}
      {ιs : ∀ i : Fin n, Fin (ks i) → Type u} {κs : ∀ i : Fin n, Fin (ks i) → Type v}
      [∀ i j, Fintype (ιs i j)]
      {ts : ∀ i : Fin n, TensorD F (ks i) (ιs i)}
      {ss : ∀ i : Fin n, TensorD F (ks i) (κs i)}
      (ds es : Fin n → Nat),
      (∀ i : Fin n, TensorDegeneratesTo (ts i) (ss i) (ds i) (es i)) →
      TensorDegeneratesTo (outerProdFinD ts) (outerProdFinD ss)
        (∑ i : Fin n, ds i) (∑ i : Fin n, es i)
  | 0, _, _, _, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, outerProdFinD, sumOrders, outerProdFinIdx]
      let _ : ∀ j : Fin 0, Fintype (Fin.elim0 (α := Type u) j) := fun j => Fin.elim0 j
      have hres : TensorRestrictsTo
          (fun _ : ∀ j : Fin 0, Fin.elim0 (α := Type u) j => (1 : F))
          (fun _ : ∀ j : Fin 0, Fin.elim0 (α := Type v) j => (1 : F)) := by
        refine ⟨fun j => Fin.elim0 j, ?_⟩
        funext y
        simp only [applyLinearMapsD]
        let x0 : ∀ j : Fin 0, Fin.elim0 (α := Type u) j := fun j => Fin.elim0 j
        rw [Finset.sum_eq_single x0]
        · simp
        · intro x _ hne; exact absurd (funext fun j => Fin.elim0 j) hne
        · intro h; exact absurd (Finset.mem_univ x0) h
      exact hres.toDegeneratesTo
  | n + 1, ks, ιs, κs, _, ts, ss, ds, es, h => by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have ih := tensorDegeneratesTo_outerProdFinD
        (ks := fun i => ks i.castSucc) (ιs := fun i => ιs i.castSucc) (κs := fun i => κs i.castSucc)
        (fun i => ds i.castSucc) (fun i => es i.castSucc) (fun i => h i.castSucc)
      exact cjz18_prop_4_outer ih (h (Fin.last n))

/-- **CJZ '18 Corollary 10(1) (`cjz18_cor_10_part1`):**
If `t_i ▷_{d_i}^{e_i} s_i` for `i : Fin n`, `1 ≤ ∑ i, k_i`, and `F` has `(∑ i, e_i) + 1` distinct
nonzero elements, then `(t_1 ⊗ ⋯ ⊗ t_n) ⊠ T_{∑ e_i + 1}(∑ k_i) ≥ s_1 ⊗ ⋯ ⊗ s_n`. -/
theorem cjz18_cor_10_part1 {F : Type*} [Field F] {n : Nat} {ks : Fin n → Nat}
    {ιs : ∀ i : Fin n, Fin (ks i) → Type u} {κs : ∀ i : Fin n, Fin (ks i) → Type v}
    [∀ i j, Fintype (ιs i j)]
    {ts : ∀ i : Fin n, TensorD F (ks i) (ιs i)}
    {ss : ∀ i : Fin n, TensorD F (ks i) (κs i)}
    (ds es : Fin n → Nat)
    (hk : 1 ≤ sumOrders ks)
    (hdeg : ∀ i : Fin n, TensorDegeneratesTo (ts i) (ss i) (ds i) (es i))
    (hF : HasDistinctNonzeroPoints F ((∑ i : Fin n, es i) + 1)) :
    TensorRestrictsTo
      (kronTensorD (outerProdFinD ts) (unitTensorD F ((∑ i : Fin n, es i) + 1) (sumOrders ks)))
      (outerProdFinD ss) :=
  cjz18_theorem_8 hk (tensorDegeneratesTo_outerProdFinD ds es hdeg) hF

/-- **CJZ '18 Corollary 10(2) (`cjz18_cor_10_part2`):**
If `t_i ▷_{d_i} s_i` (`1 ≤ k_i`) for `i : Fin n`, `1 ≤ n`, and `F` has `(∑ i, (k_i - 1) d_i) + 1`
distinct nonzero elements, then
`(t_1 ⊗ ⋯ ⊗ t_n) ⊠ T_{∑ (k_i - 1) d_i + 1}(∑ k_i) ≥ s_1 ⊗ ⋯ ⊗ s_n`. -/
theorem cjz18_cor_10_part2 {F : Type*} [Field F] {n : Nat} {ks : Fin n → Nat}
    {ιs : ∀ i : Fin n, Fin (ks i) → Type u} {κs : ∀ i : Fin n, Fin (ks i) → Type v}
    [∀ i j, Fintype (ιs i j)]
    {ts : ∀ i : Fin n, TensorD F (ks i) (ιs i)}
    {ss : ∀ i : Fin n, TensorD F (ks i) (κs i)}
    (ds : Fin n → Nat)
    (hn : 1 ≤ n)
    (hks : ∀ i : Fin n, 1 ≤ ks i)
    (hdeg : ∀ i : Fin n, ∃ e : Nat, TensorDegeneratesTo (ts i) (ss i) (ds i) e)
    (hF : HasDistinctNonzeroPoints F ((∑ i : Fin n, (ks i - 1) * ds i) + 1)) :
    TensorRestrictsTo
      (kronTensorD (outerProdFinD ts)
        (unitTensorD F ((∑ i : Fin n, (ks i - 1) * ds i) + 1) (sumOrders ks)))
      (outerProdFinD ss) := by
  have hk_sum : 1 ≤ sumOrders ks := by
    rw [sumOrders_eq_sum]
    have h0 := hks ⟨0, hn⟩
    have hle : ks ⟨0, hn⟩ ≤ ∑ i : Fin n, ks i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hdeg' : ∀ i : Fin n, TensorDegeneratesTo (ts i) (ss i) (ds i) ((ks i - 1) * ds i) := by
    intro i
    obtain ⟨e, he⟩ := hdeg i
    have h5 := cjz18_prop_5 (hks i) he
    have heq : ks i * ds i - ds i = (ks i - 1) * ds i := by
      rw [Nat.sub_mul, Nat.one_mul]
    rwa [heq] at h5
  exact cjz18_cor_10_part1 ds (fun i => (ks i - 1) * ds i) hk_sum hdeg' hF

/-- Iterated `n`-th power degeneration: if `T_r(k) ▷_d^e s`, then `T_{r^n}(k * n) ▷_{n*d}^{n*e} s^{\otimes n}`. -/
theorem hasBorderRankDegErrD_outerPowD {F : Type*} [CommRing F] {k r d e : Nat}
    {κ : Fin k → Type u} {s : TensorD F k κ}
    (h : HasBorderRankDegErrD s r d e) (n : Nat) :
    HasBorderRankDegErrD (outerPowD s n) (r ^ n) (n * d) (n * e) := by
  induction n with
  | zero =>
      simp only [pow_zero, zero_mul, outerPowD]
      rw [hasBorderRankDegErrD_iff]
      refine ⟨fun j => Fin.elim0 j, fun _ => 1,
        fun _ m hm => by simp [Polynomial.coeff_one, Nat.ne_of_gt hm],
        fun _ => Polynomial.coeff_one_zero, fun _ => by simp⟩
  | succ n ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
      exact (cjz18_prop_4_outer ih h).of_restricts_left
        (unitTensorD_restricts_outer F (r ^ n) r (k * n) k)

/-- Direct witness form of CJZ '18 Corollary 11(1):
if `HasBorderRankDegErrD s r d e`, `1 ≤ k`, `1 ≤ n`, and `F` has `n * e + 1` distinct nonzero
elements, then `orderDTensorRank (outerPowD s n) ≤ (n * e + 1) * r ^ n`. -/
theorem cjz18_cor_11_part1_of_witness {F : Type*} [Field F] {k r d e n : Nat}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {κ : Fin k → Type u} [∀ j, Fintype (κ j)]
    {s : TensorD F k κ} (h : HasBorderRankDegErrD s r d e)
    (hF : HasDistinctNonzeroPoints F (n * e + 1)) :
    orderDTensorRank (outerPowD s n) ≤ (n * e + 1) * r ^ n := by
  have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
  have hpow := hasBorderRankDegErrD_outerPowD h n
  have h8 := cjz18_theorem_8_rank hkn hpow hF
  exact h8.trans (Nat.mul_le_mul_left _ (orderDTensorRank_unitTensorD_le F (r ^ n) (k * n)))

/-- **CJZ '18 Corollary 11(1) (`cjz18_cor_11_part1`):**
For `1 ≤ k`, `1 ≤ n`, and `|F| ≥ n * e + 2`,
`R(s^{\otimes n}) ≤ (n * e + 1) * R^e(s) ^ n`. -/
theorem cjz18_cor_11_part1 {F : Type*} [Field F] {k e n : Nat}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {κ : Fin k → Type u} [∀ j, Fintype (κ j)]
    (s : TensorD F k κ) (hF : HasDistinctNonzeroPoints F (n * e + 1)) :
    orderDTensorRank (outerPowD s n) ≤ (n * e + 1) * (borderRankErrD s e) ^ n := by
  obtain ⟨d, hd⟩ := (borderRankErrD_le_iff hk s).mp le_rfl
  exact cjz18_cor_11_part1_of_witness hk hn hd hF

/-- **CJZ '18 Corollary 11(2) (`cjz18_cor_11_part2`):**
For `1 ≤ k`, `1 ≤ n`, and `|F| ≥ (k - 1) * n * d + 2`,
`R(s^{\otimes n}) ≤ ((k - 1) * n * d + 1) * R_d(s) ^ n`. -/
theorem cjz18_cor_11_part2 {F : Type*} [Field F] {k d n : Nat}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {κ : Fin k → Type u} [∀ j, Fintype (κ j)]
    (s : TensorD F k κ) (hF : HasDistinctNonzeroPoints F ((k - 1) * n * d + 1)) :
    orderDTensorRank (outerPowD s n) ≤ ((k - 1) * n * d + 1) * (borderRankDegD s d) ^ n := by
  obtain ⟨e, he⟩ := (borderRankDegD_le_iff hk s).mp le_rfl
  have h5 := cjz18_prop_5 hk he
  have heq : n * (k * d - d) = (k - 1) * n * d := by
    rw [show k * d - d = (k - 1) * d by rw [Nat.sub_mul, Nat.one_mul]]
    ring
  rw [← heq] at hF ⊢
  exact cjz18_cor_11_part1_of_witness hk hn h5 hF

/-- Explicit square specialization (`n = 2`) of Corollary 11(1) directly for `outerTensorD s s`:
if `HasBorderRankDegErrD s r d e`, `1 ≤ k`, and `|F| ≥ 2 * e + 2`, then
`R(s ⊗ s) ≤ (2 * e + 1) * r ^ 2`. -/
theorem cjz18_cor_11_square {F : Type*} [Field F] {k r d e : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)]
    {s : TensorD F k κ} (h : HasBorderRankDegErrD s r d e)
    (hF : HasDistinctNonzeroPoints F (2 * e + 1)) :
    orderDTensorRank (outerTensorD s s) ≤ (2 * e + 1) * r ^ 2 := by
  rw [← orderDTensorRank_outerPowD_two s]
  exact cjz18_cor_11_part1_of_witness hk (by decide : 1 ≤ 2) h hF

/-- Elementary `Nat` exponential domination: if `r < R`, then for every linear slope `e`, there
exists `n ≥ 1` such that `(n * e + 1) * r ^ n < R ^ n`. -/
theorem exists_nat_linear_mul_pow_lt_pow {r R : Nat} (h : r < R) (e : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ (n * e + 1) * r ^ n < R ^ n := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨1, le_rfl, ?_⟩
    simpa using h
  · have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hRge : r + 1 ≤ R := h
    let n : Nat := 2 * r ^ 2 * (e + 1) + 2
    refine ⟨n, by omega, ?_⟩
    have hbinom : n * (n - 1) / 2 * r ^ (n - 2) ≤ (r + 1) ^ n := by
      have h1 : 1 ^ 2 * r ^ (n - 2) * Nat.choose n 2 ≤
          ∑ m ∈ Finset.range (n + 1), 1 ^ m * r ^ (n - m) * Nat.choose n m :=
        Finset.single_le_sum
          (f := fun m => 1 ^ m * r ^ (n - m) * Nat.choose n m)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hadd := add_pow 1 r n; simp only [Nat.cast_id] at hadd
      rw [← hadd, Nat.add_comm 1 r, one_pow, one_mul, Nat.choose_two_right, Nat.mul_comm] at h1
      exact h1
    have hmul : (n * e + 1) * r ^ 2 < n * (n - 1) / 2 := by
      have hn1 : n - 1 = 2 * r ^ 2 * (e + 1) + 1 := by omega
      have hdiv : n * (n - 1) / 2 = (r ^ 2 * (e + 1) + 1) * (2 * r ^ 2 * (e + 1) + 1) := by
        have h2 : n * (n - 1) = 2 * ((r ^ 2 * (e + 1) + 1) * (2 * r ^ 2 * (e + 1) + 1)) := by
          rw [hn1]; simp only [n]; ring
        rw [h2, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [hdiv]
      have hne_le : n * e + 1 ≤ 2 * r ^ 2 * (e + 1) ^ 2 + 2 * (e + 1) := by
        simp only [n]; nlinarith
      have hsq : r ^ 2 ≥ 1 := by nlinarith
      nlinarith
    have hrpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    have hrpow_pos : 0 < r ^ (n - 2) := Nat.pow_pos hrpos
    calc (n * e + 1) * r ^ n
        = ((n * e + 1) * r ^ 2) * r ^ (n - 2) := by rw [hrpow]; ring
      _ < (n * (n - 1) / 2) * r ^ (n - 2) := Nat.mul_lt_mul_of_pos_right hmul hrpow_pos
      _ ≤ (r + 1) ^ n := hbinom
      _ ≤ R ^ n := Nat.pow_le_pow_left hRge n

/-- Helper: a nonzero tensor `s ≠ 0` over a field has `outerPowD s n ≠ 0` for all `n`. -/
private theorem outerPowD_ne_zero_of_ne_zero {F : Type*} [Field F] {k : Nat}
    {ι : Fin k → Type u} {s : TensorD F k ι} (hs : s ≠ 0) (n : Nat) :
    outerPowD s n ≠ 0 := by
  have hex : ∃ x : ∀ i, ι i, s x ≠ 0 := by
    by_contra h; push Not at h; exact hs (funext h)
  obtain ⟨x, hx⟩ := hex
  induction n with
  | zero =>
      intro h0
      have h1 := congrFun h0 (fun j => Fin.elim0 j)
      exact one_ne_zero h1
  | succ n ih =>
      have hexn : ∃ y : ∀ m : Fin (k * n), outerPowIdx ι n m, outerPowD s n y ≠ 0 := by
        by_contra h; push Not at h; exact ih (funext h)
      obtain ⟨y, hy⟩ := hexn
      intro h0
      have hval := congrFun h0 (joinDep y x)
      simp only [outerPowD, outerTensorD_joinDep] at hval
      exact mul_ne_zero hy hx hval

/-- Helper: any nonzero tensor has `1 ≤ borderRankD s`. -/
private theorem one_le_borderRankD_of_ne_zero {F : Type*} [Field F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] {s : TensorD F k κ} (hs : s ≠ 0) :
    1 ≤ borderRankD s := by
  by_contra hlt
  have h0 : borderRankD s = 0 := by omega
  have hbr : HasBorderRankD s 0 := (borderRankD_le_iff hk s).mp (Nat.le_of_eq h0)
  obtain ⟨d, e, hde⟩ := hbr
  rw [hasBorderRankDegErrD_iff] at hde
  obtain ⟨_, q, _, hq0, heq⟩ := hde
  apply hs
  funext y
  have hy := heq y
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hy
  have hqy : q y = 0 :=
    (mul_eq_zero.mp hy.symm).resolve_left (pow_ne_zero d Polynomial.X_ne_zero)
  rw [← hq0 y, hqy, Polynomial.coeff_zero]
  rfl

/-- Helper: `borderRankD` of the zero tensor is `0` (for `1 ≤ k`). -/
private theorem borderRankD_zero {F : Type*} [CommRing F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] :
    borderRankD (fun (_ : ∀ j : Fin k, κ j) => (0 : F)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [borderRankD_le_iff hk]
  refine ⟨0, 0, ?_⟩
  rw [hasBorderRankDegErrD_iff]
  exact ⟨fun _ _ i => i.elim0, fun _ => 0, fun _ _ _ => Polynomial.coeff_zero _,
    fun _ => Polynomial.coeff_zero 0, fun _ => by simp⟩

/-- Helper: `outerPowD 0 n = 0` for `1 ≤ n`. -/
private theorem outerPowD_zero_eq_zero {F : Type*} [CommSemiring F] {k n : Nat} (hn : 1 ≤ n)
    {ι : Fin k → Type u} :
    outerPowD (fun (_ : ∀ j : Fin k, ι j) => (0 : F)) n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
      funext x
      simp [outerPowD, outerTensorD]

/-- Submultiplicativity of `borderRankD` on iterated outer powers:
`\underline{R}(s^{\otimes (m + n)}) ≤ \underline{R}(s^{\otimes m}) * \underline{R}(s^{\otimes n})`. -/
theorem borderRankD_outerPowD_add_le {F : Type*} [CommRing F] {k m n : Nat}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    borderRankD (outerPowD s (m + n)) ≤
      borderRankD (outerPowD s m) * borderRankD (outerPowD s n) := by
  obtain ⟨e, hEq⟩ := exists_modeEquiv_outerPowD_add s m n
  have hkm : 1 ≤ k * m := Nat.mul_pos hk hm
  have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
  have hkmn : 1 ≤ k * (m + n) := Nat.mul_pos hk (by omega)
  have hre : borderRankD (outerPowD s (m + n)) =
      borderRankD (outerTensorD (outerPowD s m) (outerPowD s n)) := by
    apply le_antisymm
    · rw [borderRankD_le_iff hkmn]
      obtain ⟨d, er, hde⟩ := (borderRankD_le_iff (by omega : 1 ≤ k * m + k * n)
        (outerTensorD (outerPowD s m) (outerPowD s n))).mp le_rfl
      exact ⟨d, er, (hasBorderRankDegErrD_of_modeEquiv _ e _ _ hEq).mpr hde⟩
    · rw [borderRankD_le_iff (by omega : 1 ≤ k * m + k * n)]
      obtain ⟨d, er, hde⟩ := (borderRankD_le_iff hkmn (outerPowD s (m + n))).mp le_rfl
      exact ⟨d, er, (hasBorderRankDegErrD_of_modeEquiv _ e _ _ hEq).mp hde⟩
  rw [hre]
  exact borderRankD_outer_le hkm hkn (outerPowD s m) (outerPowD s n)

/-- Helper: Fekete submultiplicative limit for any `f : Nat → Nat` with `f (m + n) ≤ f m * f n`
(`1 ≤ m, n`) and `1 ≤ f n` for all `1 ≤ n`. -/
private theorem exists_tendsto_submult_rpow (f : Nat → Nat)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ f n)
    (hsub : ∀ m n, 1 ≤ m → 1 ≤ n → f (m + n) ≤ f m * f n) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ n, 1 ≤ n → L ≤ (f n : ℝ) ^ ((n : ℝ)⁻¹)) ∧
      Tendsto (fun n : Nat => (f n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 L) := by
  let u : Nat → ℝ := fun n => if n = 0 then 0 else Real.log (f n : ℝ)
  have hu_sub : Subadditive u := by
    intro m n
    by_cases hm : m = 0
    · subst hm; simp [u]
    · by_cases hn : n = 0
      · subst hn; simp [u]
      · have hmn : m + n ≠ 0 := by omega
        simp only [u, hm, hn, hmn, ↓reduceIte]
        have hfm : (0 : ℝ) < (f m : ℝ) := by exact_mod_cast hpos m (Nat.pos_of_ne_zero hm)
        have hfn : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast hpos n (Nat.pos_of_ne_zero hn)
        have hfmn : (0 : ℝ) < (f (m + n) : ℝ) := by exact_mod_cast hpos (m + n) (by omega)
        have hle : (f (m + n) : ℝ) ≤ (f m : ℝ) * (f n : ℝ) := by
          exact_mod_cast hsub m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
        calc Real.log (f (m + n) : ℝ)
            ≤ Real.log ((f m : ℝ) * (f n : ℝ)) := Real.log_le_log hfmn hle
          _ = Real.log (f m : ℝ) + Real.log (f n : ℝ) := Real.log_mul hfm.ne' hfn.ne'
  have hu_nonneg : ∀ n, 0 ≤ u n / n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [u]
    · simp only [u, hn, ↓reduceIte]
      have hge1 : (1 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hpos n (Nat.pos_of_ne_zero hn)
      exact div_nonneg (Real.log_nonneg hge1) (Nat.cast_nonneg n)
  have hbdd : BddBelow (range fun n => u n / n) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nonneg n⟩
  have htend_log : Tendsto (fun n => u n / n) atTop (𝓝 hu_sub.lim) := hu_sub.tendsto_lim hbdd
  refine ⟨Real.exp hu_sub.lim, (Real.exp_pos _).le, ?_, ?_⟩
  · intro n hn
    have hne : n ≠ 0 := by omega
    have hle := hu_sub.lim_le_div hbdd hne
    have hfm : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast hpos n hn
    calc Real.exp hu_sub.lim
        ≤ Real.exp (u n / n) := Real.exp_le_exp.mpr hle
      _ = Real.exp (Real.log (f n : ℝ) * (n : ℝ)⁻¹) := by simp [u, hne, div_eq_mul_inv]
      _ = (f n : ℝ) ^ ((n : ℝ)⁻¹) := (Real.rpow_def_of_pos hfm _).symm
  · have htend_exp : Tendsto (fun n => Real.exp (u n / n)) atTop (𝓝 (Real.exp hu_sub.lim)) :=
      (Real.continuous_exp.tendsto hu_sub.lim).comp htend_log
    refine htend_exp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    have hfm : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast hpos n hn
    simp only [u, hne, ↓reduceIte, div_eq_mul_inv]
    exact (Real.rpow_def_of_pos hfm _).symm

/-- Helper: `((n * e + 1 : ℕ) : ℝ) ^ ((n : ℝ)⁻¹) → 1` as `n → ∞`. -/
private theorem tendsto_linear_rpow_inv_one (e : Nat) :
    Tendsto (fun n : Nat => ((n * e + 1 : Nat) : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let M : Nat := m + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let N : Nat := 2 * M ^ 2 * (e + 1) + 2
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hge1 : (1 : ℝ) ≤ ((n * e + 1 : Nat) : ℝ) ^ ((n : ℝ)⁻¹) :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (by positivity)
  have hpow_nat : (n * e + 1) * M ^ n ≤ (M + 1) ^ n := by
    have hbinom : n * (n - 1) / 2 * M ^ (n - 2) ≤ (M + 1) ^ n := by
      have h1 : 1 ^ 2 * M ^ (n - 2) * Nat.choose n 2 ≤
          ∑ j ∈ Finset.range (n + 1), 1 ^ j * M ^ (n - j) * Nat.choose n j :=
        Finset.single_le_sum
          (f := fun j => 1 ^ j * M ^ (n - j) * Nat.choose n j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hadd := add_pow 1 M n; simp only [Nat.cast_id] at hadd
      rw [← hadd, Nat.add_comm 1 M, one_pow, one_mul, Nat.choose_two_right, Nat.mul_comm] at h1
      exact h1
    have hlin : (n * e + 1) * M ^ 2 ≤ n * (n - 1) / 2 := by
      have h2 : 2 * ((n * e + 1) * M ^ 2) ≤ n * (n - 1) := by
        have hM1 : 1 ≤ M := by omega
        have hNle : 2 * M ^ 2 * (e + 1) + 2 ≤ n := hn
        have hn1' : 2 * M ^ 2 * (e + 1) + 1 ≤ n - 1 := by omega
        have hstep1 : 2 * (n * e + 1) * M ^ 2 ≤ n * (2 * M ^ 2 * (e + 1) + 1) := by
          have : 2 * M ^ 2 ≤ n := by nlinarith
          nlinarith
        have hstep2 : n * (2 * M ^ 2 * (e + 1) + 1) ≤ n * (n - 1) :=
          Nat.mul_le_mul_left n hn1'
        linarith
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
    have hrpow : M ^ n = M ^ 2 * M ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    calc (n * e + 1) * M ^ n
        = ((n * e + 1) * M ^ 2) * M ^ (n - 2) := by rw [hrpow]; ring
      _ ≤ (n * (n - 1) / 2) * M ^ (n - 2) := Nat.mul_le_mul_right _ hlin
      _ ≤ (M + 1) ^ n := hbinom
  have hreal_pow : ((n * e + 1 : Nat) : ℝ) ≤ (1 + 1 / (M : ℝ)) ^ n := by
    have h1 : ((n * e + 1 : Nat) : ℝ) * (M : ℝ) ^ n ≤ ((M : ℝ) + 1) ^ n := by
      exact_mod_cast hpow_nat
    have hMpow : (0 : ℝ) < (M : ℝ) ^ n := pow_pos hMpos n
    have hdiv : ((n * e + 1 : Nat) : ℝ) ≤ ((M : ℝ) + 1) ^ n / (M : ℝ) ^ n :=
      (le_div_iff₀ hMpow).mpr h1
    rw [← div_pow, add_div, div_self hMpos.ne'] at hdiv
    exact hdiv
  have hle_root : ((n * e + 1 : Nat) : ℝ) ^ ((n : ℝ)⁻¹) ≤ 1 + 1 / (M : ℝ) := by
    have hpos_base : (0 : ℝ) ≤ 1 + 1 / (M : ℝ) := by positivity
    calc ((n * e + 1 : Nat) : ℝ) ^ ((n : ℝ)⁻¹)
        ≤ (((1 + 1 / (M : ℝ)) ^ n : ℝ)) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hreal_pow (by positivity)
      _ = ((1 + 1 / (M : ℝ)) ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ = (1 + 1 / (M : ℝ)) ^ ((n : ℝ) * (n : ℝ)⁻¹) := (Real.rpow_mul hpos_base _ _).symm
      _ = 1 + 1 / (M : ℝ) := by rw [mul_inv_cancel₀ hnpos.ne', Real.rpow_one]
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have hm' : 1 / (M : ℝ) < ε := by simpa [M] using hm
  linarith

/-- Asymptotic outer tensor rank `lim_{n → ∞} R(s^{\otimes n})^{1/n}` (defined as `0` for `s = 0`
and `sInf { R(s^{\otimes n})^{1/n} | n ≥ 1 }` in general). -/
noncomputable def asymptoticOuterRank {F : Type*} [CommSemiring F] {k : Nat}
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) : ℝ :=
  sInf ((fun n : Nat => (orderDTensorRank (outerPowD s n) : ℝ) ^ ((n : ℝ)⁻¹)) '' Ici 1)

/-- Asymptotic outer border rank `lim_{n → ∞} \underline{R}(s^{\otimes n})^{1/n}`. -/
noncomputable def asymptoticOuterBorderRank {F : Type*} [CommRing F] {k : Nat}
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) : ℝ :=
  sInf ((fun n : Nat => (borderRankD (outerPowD s n) : ℝ) ^ ((n : ℝ)⁻¹)) '' Ici 1)

/-- Convergence of `R(s^{\otimes n})^{1/n}` to `asymptoticOuterRank s` via Fekete's lemma. -/
theorem tendsto_asymptoticOuterRank {F : Type*} [Field F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    Tendsto (fun n : Nat => (orderDTensorRank (outerPowD s n) : ℝ) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (asymptoticOuterRank s)) := by
  by_cases hs : s = 0
  · subst hs
    have hval : ∀ n, 1 ≤ n →
        (orderDTensorRank (outerPowD (0 : TensorD F k κ) n) : ℝ) ^ ((n : ℝ)⁻¹) = 0 := by
      intro n hn
      have h0 : outerPowD (0 : TensorD F k κ) n = 0 := outerPowD_zero_eq_zero hn
      rw [h0]
      have hr0 : orderDTensorRank (0 : TensorD F (k * n) (outerPowIdx κ n)) = 0 :=
        orderDTensorRank_zero
      rw [hr0, Nat.cast_zero, Real.zero_rpow (inv_ne_zero (by exact_mod_cast (by omega : n ≠ 0)))]
    have hinf : asymptoticOuterRank (0 : TensorD F k κ) = 0 := by
      unfold asymptoticOuterRank
      have himg : ((fun n : Nat => (orderDTensorRank (outerPowD (0 : TensorD F k κ) n) : ℝ) ^
          ((n : ℝ)⁻¹)) '' Ici 1) = {0} := by
        ext x
        simp only [mem_image, mem_Ici, mem_singleton_iff]
        exact ⟨fun ⟨n, hn, hx⟩ => hx ▸ hval n hn,
          fun hx => ⟨1, le_rfl, (hval 1 le_rfl).trans hx.symm⟩⟩
      rw [himg, csInf_singleton]
    rw [hinf]
    exact tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hval n hn).symm)
  · obtain ⟨L, _, hL_le, hL_tend⟩ := exists_tendsto_submult_rpow
      (fun n => orderDTensorRank (outerPowD s n))
      (fun n hn => (one_le_borderRankD_of_ne_zero (Nat.mul_pos hk hn)
        (outerPowD_ne_zero_of_ne_zero hs n)).trans
        (borderRankD_le_orderDTensorRank (Nat.mul_pos hk hn) (outerPowD s n)))
      (fun m n _ _ => orderDTensorRank_outerPowD_add_le s)
    have hEq : asymptoticOuterRank s = L := by
      apply le_antisymm
      · refine ge_of_tendsto hL_tend ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
        rintro _ ⟨m, _, rfl⟩
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · refine le_csInf ⟨_, ⟨1, (Set.mem_Ici.mpr le_rfl), rfl⟩⟩ ?_
        rintro _ ⟨n, hn, rfl⟩
        exact hL_le n hn
    rwa [hEq]

/-- Convergence of `\underline{R}(s^{\otimes n})^{1/n}` to `asymptoticOuterBorderRank s` via
Fekete's lemma. -/
theorem tendsto_asymptoticOuterBorderRank {F : Type*} [Field F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    Tendsto (fun n : Nat => (borderRankD (outerPowD s n) : ℝ) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (asymptoticOuterBorderRank s)) := by
  by_cases hs : s = 0
  · subst hs
    have hval : ∀ n, 1 ≤ n →
        (borderRankD (outerPowD (0 : TensorD F k κ) n) : ℝ) ^ ((n : ℝ)⁻¹) = 0 := by
      intro n hn
      have h0 : outerPowD (0 : TensorD F k κ) n = 0 := outerPowD_zero_eq_zero hn
      rw [h0]
      have hr0 : borderRankD (0 : TensorD F (k * n) (outerPowIdx κ n)) = 0 :=
        borderRankD_zero (Nat.mul_pos hk hn)
      rw [hr0, Nat.cast_zero, Real.zero_rpow (inv_ne_zero (by exact_mod_cast (by omega : n ≠ 0)))]
    have hinf : asymptoticOuterBorderRank (0 : TensorD F k κ) = 0 := by
      unfold asymptoticOuterBorderRank
      have himg : ((fun n : Nat => (borderRankD (outerPowD (0 : TensorD F k κ) n) : ℝ) ^
          ((n : ℝ)⁻¹)) '' Ici 1) = {0} := by
        ext x
        simp only [mem_image, mem_Ici, mem_singleton_iff]
        exact ⟨fun ⟨n, hn, hx⟩ => hx ▸ hval n hn,
          fun hx => ⟨1, le_rfl, (hval 1 le_rfl).trans hx.symm⟩⟩
      rw [himg, csInf_singleton]
    rw [hinf]
    exact tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hval n hn).symm)
  · obtain ⟨L, _, hL_le, hL_tend⟩ := exists_tendsto_submult_rpow
      (fun n => borderRankD (outerPowD s n))
      (fun n hn => one_le_borderRankD_of_ne_zero (Nat.mul_pos hk hn)
        (outerPowD_ne_zero_of_ne_zero hs n))
      (fun m n hm hn => borderRankD_outerPowD_add_le hk hm hn s)
    have hEq : asymptoticOuterBorderRank s = L := by
      apply le_antisymm
      · refine ge_of_tendsto hL_tend ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
        rintro _ ⟨m, _, rfl⟩
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · refine le_csInf ⟨_, ⟨1, (Set.mem_Ici.mpr le_rfl), rfl⟩⟩ ?_
        rintro _ ⟨n, hn, rfl⟩
        exact hL_le n hn
    rwa [hEq]

/-- **CJZ '18 Corollary 12(1) (`cjz18_cor_12_part1`):**
Over any infinite field `[Infinite F]`, `asymptoticOuterRank s ≤ borderRankD s`. -/
theorem cjz18_cor_12_part1 {F : Type*} [Field F] [Infinite F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    asymptoticOuterRank s ≤ (borderRankD s : ℝ) := by
  obtain ⟨d, e, hde⟩ := (borderRankD_le_iff hk s).mp le_rfl
  have ht1 := tendsto_asymptoticOuterRank hk s
  have ht2 : Tendsto (fun n : Nat => ((n * e + 1 : Nat) : ℝ) ^ ((n : ℝ)⁻¹) * (borderRankD s : ℝ))
      atTop (𝓝 (1 * (borderRankD s : ℝ))) :=
    (tendsto_linear_rpow_inv_one e).mul tendsto_const_nhds
  rw [one_mul] at ht2
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h11 : orderDTensorRank (outerPowD s n) ≤ (n * e + 1) * (borderRankD s) ^ n :=
    cjz18_cor_11_part1_of_witness hk hn hde (hasDistinctNonzeroPoints_of_infinite _)
  have hreal : (orderDTensorRank (outerPowD s n) : ℝ) ≤
      ((n * e + 1 : Nat) : ℝ) * (borderRankD s : ℝ) ^ n := by exact_mod_cast h11
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc (orderDTensorRank (outerPowD s n) : ℝ) ^ ((n : ℝ)⁻¹)
      ≤ (((n * e + 1 : Nat) : ℝ) * (borderRankD s : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hreal (by positivity)
    _ = ((n * e + 1 : Nat) : ℝ) ^ ((n : ℝ)⁻¹) * ((borderRankD s : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = ((n * e + 1 : Nat) : ℝ) ^ ((n : ℝ)⁻¹) * (borderRankD s : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_inv_cancel₀ hnpos.ne', Real.rpow_one]

/-- **CJZ '18 Corollary 12(2) (`cjz18_cor_12_part2`):**
Over any infinite field `[Infinite F]`,
`asymptoticOuterRank s = asymptoticOuterBorderRank s`. -/
theorem cjz18_cor_12_part2 {F : Type*} [Field F] [Infinite F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    asymptoticOuterRank s = asymptoticOuterBorderRank s := by
  apply le_antisymm
  · refine ge_of_tendsto (tendsto_asymptoticOuterBorderRank hk s) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hkm : 1 ≤ k * m := Nat.mul_pos hk hm
    have h1 := cjz18_cor_12_part1 hkm (outerPowD s m)
    have hsubseq : Tendsto (fun n : Nat =>
        (orderDTensorRank (outerPowD s (m * n)) : ℝ) ^ (((m * n : Nat) : ℝ)⁻¹))
        atTop (𝓝 (asymptoticOuterRank s)) :=
      (tendsto_asymptoticOuterRank hk s).comp
        (tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.mul_le_mul_left m hab)
          (fun b => ⟨b, by nlinarith⟩))
    have hpow_tend : Tendsto (fun n : Nat =>
        ((orderDTensorRank (outerPowD s (m * n)) : ℝ) ^ (((m * n : Nat) : ℝ)⁻¹)) ^ m)
        atTop (𝓝 ((asymptoticOuterRank s) ^ m)) :=
      (continuous_pow m).continuousAt.tendsto.comp hsubseq
    have hpow_eq : Tendsto (fun n : Nat =>
        (orderDTensorRank (outerPowD (outerPowD s m) n) : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 ((asymptoticOuterRank s) ^ m)) := by
      refine hpow_tend.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [orderDTensorRank_outerPowD_mul s m n]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul,
        mul_inv, mul_comm (m : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hmpos.ne', mul_one]
    have hpow_lim : asymptoticOuterRank (outerPowD s m) = (asymptoticOuterRank s) ^ m :=
      tendsto_nhds_unique (tendsto_asymptoticOuterRank hkm (outerPowD s m)) hpow_eq
    have hnonneg : 0 ≤ asymptoticOuterRank s := by
      refine ge_of_tendsto' (tendsto_asymptoticOuterRank hk s) fun n =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [hpow_lim] at h1
    calc asymptoticOuterRank s
        = ((asymptoticOuterRank s) ^ m) ^ ((m : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
            mul_inv_cancel₀ hmpos.ne', Real.rpow_one]
      _ ≤ (borderRankD (outerPowD s m) : ℝ) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hnonneg m) h1 (by positivity)
  · refine le_of_tendsto_of_tendsto (tendsto_asymptoticOuterBorderRank hk s)
      (tendsto_asymptoticOuterRank hk s) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast borderRankD_le_orderDTensorRank (Nat.mul_pos hk hn) (outerPowD s n))
      (by positivity)

/-- **CJZ '18 Corollary 12(3) (`cjz18_cor_12_part3`):**
Over any infinite field `[Infinite F]`, if `borderRankD s < orderDTensorRank s` (`1 ≤ k`), then
there exists `n ≥ 1` such that `orderDTensorRank (outerPowD s n) < (orderDTensorRank s) ^ n`
(strict non-multiplicativity under the outer tensor product!). -/
theorem cjz18_cor_12_part3 {F : Type*} [Field F] [Infinite F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] {s : TensorD F k κ}
    (hlt : borderRankD s < orderDTensorRank s) :
    ∃ n : Nat, 1 ≤ n ∧ orderDTensorRank (outerPowD s n) < (orderDTensorRank s) ^ n := by
  obtain ⟨d, e, hde⟩ := (borderRankD_le_iff hk s).mp le_rfl
  obtain ⟨n, hn, hstrict⟩ := exists_nat_linear_mul_pow_lt_pow hlt e
  refine ⟨n, hn, ?_⟩
  exact lt_of_le_of_lt
    (cjz18_cor_11_part1_of_witness hk hn hde (hasDistinctNonzeroPoints_of_infinite _))
    hstrict

/-- Unified CJZ '18 Corollary 12 bundle (all three parts over any `[Infinite F]`). -/
theorem cjz18_cor_12 {F : Type*} [Field F] [Infinite F] {k : Nat} (hk : 1 ≤ k)
    {κ : Fin k → Type u} [∀ j, Fintype (κ j)] (s : TensorD F k κ) :
    (Tendsto (fun n : Nat => (orderDTensorRank (outerPowD s n) : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (asymptoticOuterRank s)) ∧
      asymptoticOuterRank s ≤ (borderRankD s : ℝ)) ∧
    (Tendsto (fun n : Nat => (borderRankD (outerPowD s n) : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (asymptoticOuterBorderRank s)) ∧
      asymptoticOuterRank s = asymptoticOuterBorderRank s) ∧
    (borderRankD s < orderDTensorRank s →
      ∃ n : Nat, 1 ≤ n ∧ orderDTensorRank (outerPowD s n) < (orderDTensorRank s) ^ n) :=
  ⟨⟨tendsto_asymptoticOuterRank hk s, cjz18_cor_12_part1 hk s⟩,
   ⟨tendsto_asymptoticOuterBorderRank hk s, cjz18_cor_12_part2 hk s⟩,
   cjz18_cor_12_part3 hk⟩

/-- Finite-field explicit-power non-multiplicativity criterion: given a witness
`HasBorderRankDegErrD s r d e` and any `n ≥ 1` with `(n * e + 1) * r ^ n < R(s) ^ n` over a field
containing `n * e + 1` distinct nonzero elements, `orderDTensorRank (outerPowD s n) < R(s) ^ n`. -/
theorem strict_nonmult_of_borderRank_witness {F : Type*} [Field F] {k r d e n : Nat}
    (hk : 1 ≤ k) (hn : 1 ≤ n) {κ : Fin k → Type u} [∀ j, Fintype (κ j)]
    {s : TensorD F k κ} (h : HasBorderRankDegErrD s r d e)
    (hF : HasDistinctNonzeroPoints F (n * e + 1))
    (hstrict : (n * e + 1) * r ^ n < (orderDTensorRank s) ^ n) :
    orderDTensorRank (outerPowD s n) < (orderDTensorRank s) ^ n :=
  lt_of_le_of_lt (cjz18_cor_11_part1_of_witness hk hn h hF) hstrict

end PNP.CJZ18TensorDegenerationAndDeborderingCore
