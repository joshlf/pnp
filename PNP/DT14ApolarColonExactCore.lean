/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Ideal.Colon
import PNP.LandsbergExactMatMulRankCore
import PNP.Shafiei12ApolarIdealCore

/-!
# Derksen–Teitler (2015) Apolar Colon-Ideal Exact Sequence and Rank Core

This module builds the algebraic apolarity, graded colon-ideal, and simultaneous rank foundations
for Harm Derksen and Zach Teitler's *"Lower bound for ranks of invariant forms"*
(*Journal of Pure and Applied Algebra* **219**(12):5429–5441, 2015,
`doi:10.1016/j.jpaa.2015.05.025`, `arXiv:1409.0061`), with zero black-box commutative-algebra or
scheme-theoretic axioms:

1. **Differential Apolarity Action and Factorial Bridge (`Section 1`):**
   - Defines the differential apolarity action `diffAction g f` (`g(∂) f`) directly on monomials
     via falling factorials over any `[CommSemiring R]`, proving `diffAction (g₁ * g₂) f =
     diffAction g₁ (diffAction g₂ f)`, `diffAction (X i) f = MvPolynomial.pderiv i f`,
     homogeneity preservation, variable-renaming equivariance, and the exact linear-power formula
     `diffAction Θ (linForm a ^ d) = (d.descFactorial k) • eval a Θ • linForm a ^ (d - k)`.
   - Defines the diagonal factorial scaling map `factScale` satisfying
     `factScale (diffAction g f) = contract g (factScale f)` over every `[CommSemiring R]`,
     which is a graded linear automorphism in characteristic zero and the identity on multilinear
     forms (`det_n`, `perm_n`, `pf_n`, `hf_n`, minors, and matrix-multiplication forms), yielding
     an exact bridge to `PNP.Shafiei12ApolarIdealCore`.
2. **Linear-Series Apolar Ideals, Differential Spaces, and Duality (`Section 2`):**
   - Defines the apolar ideal `diffApolarIdeal W` (`W^⊥`), graded differential space
     `diffDegSpace K W k`, total differential space `diffSpaceTotal K W` (`Diff(W)`), and graded
     ideal quotients `homogQuot K I k` (`(S / I)_k`).
   - Proves the exact nondegenerate degree-`k` apolar duality isomorphism
     `homogQuot K (diffApolarIdeal W) k ≃ₗ[K] Module.Dual K (diffDegSpace K W k)` over any
     `[Field K] [CharZero K]`, yielding `finrank (S / W^⊥) = finrank (Diff(W))` for arbitrary
     linear series `W ⊆ S^d V` (not only single forms).
3. **Graded Colon-Ideal Short Exact Sequence (`Lemmas 2.3–2.5`) and Telescoping (`Section 3`):**
   - Proves **Lemma 2.3** (`0 → (S/(I:Θ))_{t-e} → (S/I)_t → (S/(I+(Θ)))_t → 0`),
     **Lemma 2.4** (`(Θ W)^⊥ = (W^⊥ : Θ)`), and **Lemma 2.5**
     (`ℓ(S / (W^⊥ + (Θ))) = dim Diff(W) - dim Diff(Θ W)`).
   - Proves the elementary telescoping quotient-length bound: if `I ≤ W^⊥` is homogeneous with
     `dim (S / I)_t ≤ r` for all `t` and `∂ ∈ S_1` is a non-zerodivisor on `S / I`, then
     `dim (S / (W^⊥ + (∂))) ≤ dim (S / I)_d ≤ r` (and `dim Diff(W) ≤ δ · r` for a degree-`δ`
     apolar non-zerodivisor `Θ ∈ (W^⊥)_δ`, formalizing the Ranestad–Schreyer comparison).
4. **Apolarity Lemma, Simultaneous Ranks `r(W) ≥ sr(W) ≥ cr(W)`, and Sylvester Bound (`Section 4`):**
   - Proves both directions of the reduced Apolarity Lemma for linear series (`W ⊆ span{ℓ_j^d} ↔
     ⋂ I_{[ℓ_j]} ⊆ W^⊥`), defines algebraic cactus rank `cr(W)` and smoothable rank `sr(W)` via
     homogeneous zero-dimensional apolar ideals and `K[t]`-flat degenerations, proves
     `r(W) ≥ sr(W) ≥ cr(W)` and finite Waring rank existence in characteristic zero, and deduces
     the Sylvester lower bound `cr(W) ≥ dim Diff(W)_t`.
-/

set_option autoImplicit false

namespace PNP.DT14ApolarColonExactCore

open scoped BigOperators
open MvPolynomial
open PNP.Shafiei12ApolarIdealCore
open PNP.LandsbergExactMatMulRankCore

private theorem ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private theorem coeff_zero' {σ R : Type*} [CommSemiring R] (μ : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by simp

private theorem coeff_add' {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_sub' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p - q).coeff μ = p.coeff μ - q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

private theorem descFactorial_add_mul_factorial (a b : ℕ) :
    (a + b).descFactorial a * b.factorial = (a + b).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_add, Nat.succ_descFactorial_succ, Nat.factorial_succ]
      calc
        (a + b + 1) * (a + b).descFactorial a * b.factorial
            = (a + b + 1) * ((a + b).descFactorial a * b.factorial) := by ring
        _ = (a + b + 1) * (a + b).factorial := by rw [ih]

/-! ## Section 1: Differential Apolarity Action and Factorial Bridge -/

/-- Product of factorials `∏ i ∈ μ.support, (μ i)!` associated to a monomial exponent `μ`. -/
def monoFact {σ : Type*} (μ : σ →₀ ℕ) : ℕ :=
  ∏ i ∈ μ.support, (μ i).factorial

/-- `monoFact` of the zero exponent vector is `1`. -/
@[simp] theorem monoFact_zero {σ : Type*} : monoFact (0 : σ →₀ ℕ) = 1 := by
  simp [monoFact]

/-- `monoFact` of a single-variable power `single i k` is `k!`. -/
@[simp] theorem monoFact_single {σ : Type*} (i : σ) (k : ℕ) :
    monoFact (Finsupp.single i k) = k.factorial := by
  by_cases hk : k = 0
  · subst hk; simp [monoFact]
  · simp [monoFact, Finsupp.support_single, hk]

/-- `monoFact μ` equals the product over any finite set `s` containing `μ.support`. -/
theorem monoFact_eq_prod_of_subset {σ : Type*} {μ : σ →₀ ℕ} {s : Finset σ}
    (hs : μ.support ⊆ s) : monoFact μ = ∏ i ∈ s, (μ i).factorial := by
  unfold monoFact
  refine Finset.prod_subset hs fun i _ hi => ?_
  have h0 : μ i = 0 := Finsupp.notMem_support_iff.mp hi
  simp [h0]

/-- `monoFact μ` is always strictly positive. -/
theorem monoFact_pos {σ : Type*} (μ : σ →₀ ℕ) : 0 < monoFact μ := by
  unfold monoFact
  exact Finset.prod_pos fun i _ => Nat.factorial_pos (μ i)

/-- Every multilinear exponent (`∀ i, μ i ≤ 1`) has `monoFact μ = 1`. -/
theorem monoFact_eq_one_of_le_one {σ : Type*} {μ : σ →₀ ℕ} (hμ : ∀ i, μ i ≤ 1) :
    monoFact μ = 1 := by
  unfold monoFact
  refine Finset.prod_eq_one fun i _ => ?_
  have hi := hμ i
  interval_cases h : μ i <;> simp

/-- Falling-factorial weight `∏ i ∈ α.support, (α i + γ i).descFactorial (α i)`. -/
def descFactProd {σ : Type*} (α γ : σ →₀ ℕ) : ℕ :=
  ∏ i ∈ α.support, (α i + γ i).descFactorial (α i)

/-- `descFactProd α γ` equals the product over any finite set `s` containing `α.support`. -/
theorem descFactProd_eq_prod_of_subset {σ : Type*} {α γ : σ →₀ ℕ} {s : Finset σ}
    (hs : α.support ⊆ s) :
    descFactProd α γ = ∏ i ∈ s, (α i + γ i).descFactorial (α i) := by
  unfold descFactProd
  refine Finset.prod_subset hs fun i _ hi => ?_
  have h0 : α i = 0 := Finsupp.notMem_support_iff.mp hi
  simp [h0]

/-- Multiplicative identity linking falling factorials to `monoFact`:
`descFactProd α γ * monoFact γ = monoFact (α + γ)`. -/
theorem descFactProd_mul_monoFact {σ : Type*} [DecidableEq σ] (α γ : σ →₀ ℕ) :
    descFactProd α γ * monoFact γ = monoFact (α + γ) := by
  let s : Finset σ := α.support ∪ γ.support
  have hα : α.support ⊆ s := Finset.subset_union_left
  have hγ : γ.support ⊆ s := Finset.subset_union_right
  have hαγ : (α + γ).support ⊆ s := Finsupp.support_add
  rw [descFactProd_eq_prod_of_subset hα, monoFact_eq_prod_of_subset hγ,
    monoFact_eq_prod_of_subset hαγ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.add_apply]
  exact descFactorial_add_mul_factorial (α i) (γ i)

/-- Composition law for falling-factorial products:
`descFactProd (α₁ + α₂) γ = descFactProd α₁ γ * descFactProd α₂ (α₁ + γ)`. -/
theorem descFactProd_add_left {σ : Type*} [DecidableEq σ] (α₁ α₂ γ : σ →₀ ℕ) :
    descFactProd (α₁ + α₂) γ = descFactProd α₁ γ * descFactProd α₂ (α₁ + γ) := by
  have hpos : 0 < monoFact γ := monoFact_pos γ
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc
    descFactProd (α₁ + α₂) γ * monoFact γ
        = monoFact (α₁ + α₂ + γ) := descFactProd_mul_monoFact (α₁ + α₂) γ
    _ = monoFact (α₂ + (α₁ + γ)) := by rw [add_comm α₁ α₂, add_assoc]
    _ = descFactProd α₂ (α₁ + γ) * monoFact (α₁ + γ) := (descFactProd_mul_monoFact α₂ (α₁ + γ)).symm
    _ = descFactProd α₂ (α₁ + γ) * (descFactProd α₁ γ * monoFact γ) := by
          rw [← descFactProd_mul_monoFact α₁ γ]
    _ = descFactProd α₁ γ * descFactProd α₂ (α₁ + γ) * monoFact γ := by ring

/-- `descFactProd 0 γ = 1`. -/
@[simp] theorem descFactProd_zero_left {σ : Type*} (γ : σ →₀ ℕ) : descFactProd 0 γ = 1 := by
  simp [descFactProd]

/-- `descFactProd (single i 1) γ = γ i + 1`. -/
@[simp] theorem descFactProd_single_one {σ : Type*} (i : σ) (γ : σ →₀ ℕ) :
    descFactProd (Finsupp.single i 1) γ = γ i + 1 := by
  simp [descFactProd, add_comm]

private theorem coeff_sum_monomial_scale {σ R : Type*} [CommSemiring R]
    (w : (σ →₀ ℕ) → R) (p : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (∑ x ∈ p.support, MvPolynomial.monomial x (p.coeff x * w x)).coeff μ = p.coeff μ * w μ := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd h h'
  · rw [Finset.sum_eq_zero]
    · have h0 : p.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp h
      rw [h0, zero_mul]
    · intro b hb; simp [show b ≠ μ from fun heq => h (heq ▸ hb)]

/-- Diagonal factorial-scaling linear map `∑ a_μ X^μ ↦ ∑ (a_μ * monoFact μ) X^μ`. -/
noncomputable def factScale {σ R : Type*} [CommSemiring R] :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun f := ∑ μ ∈ f.support, MvPolynomial.monomial μ (f.coeff μ * (monoFact μ : R))
  map_add' f g := by
    ext μ
    rw [coeff_add', coeff_sum_monomial_scale, coeff_sum_monomial_scale,
      coeff_sum_monomial_scale, coeff_add', add_mul]
  map_smul' c f := by
    ext μ
    change (∑ x ∈ (c • f).support, MvPolynomial.monomial x ((c • f).coeff x * (monoFact x : R))).coeff μ =
      (c • (∑ x ∈ f.support, MvPolynomial.monomial x (f.coeff x * (monoFact x : R)))).coeff μ
    rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_sum_monomial_scale, coeff_sum_monomial_scale,
      MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- Coefficient formula for `factScale`: `(factScale f).coeff μ = f.coeff μ * monoFact μ`. -/
@[simp] theorem coeff_factScale {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (factScale f).coeff μ = f.coeff μ * (monoFact μ : R) :=
  coeff_sum_monomial_scale (fun x => (monoFact x : R)) f μ

/-- `factScale` preserves homogeneity of any degree `d`. -/
theorem factScale_isHomogeneous {σ R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) : (factScale f).IsHomogeneous d := by
  intro μ hμ
  rw [coeff_factScale] at hμ
  exact hf (left_ne_zero_of_mul hμ)

/-- `factScale` is the identity on every multilinear polynomial. -/
theorem factScale_eq_self_of_isMultilinear {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hf : IsMultilinear f) : factScale f = f := by
  ext μ
  rw [coeff_factScale]
  by_cases h0 : f.coeff μ = 0
  · simp [h0]
  · rw [monoFact_eq_one_of_le_one (hf μ (MvPolynomial.mem_support_iff.mpr h0)),
      Nat.cast_one, mul_one]

/-- Inverse factorial-scaling linear map in characteristic zero. -/
noncomputable def invFactScale {σ K : Type*} [Field K] :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K where
  toFun f := ∑ μ ∈ f.support, MvPolynomial.monomial μ (f.coeff μ * ((monoFact μ : K))⁻¹)
  map_add' f g := by
    ext μ
    rw [coeff_add', coeff_sum_monomial_scale, coeff_sum_monomial_scale,
      coeff_sum_monomial_scale, coeff_add', add_mul]
  map_smul' c f := by
    ext μ
    change (∑ x ∈ (c • f).support, MvPolynomial.monomial x ((c • f).coeff x * ((monoFact x : K))⁻¹)).coeff μ =
      (c • (∑ x ∈ f.support, MvPolynomial.monomial x (f.coeff x * ((monoFact x : K))⁻¹))).coeff μ
    rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_sum_monomial_scale, coeff_sum_monomial_scale,
      MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- Coefficient formula for `invFactScale`. -/
@[simp] theorem coeff_invFactScale {σ K : Type*} [Field K]
    (f : MvPolynomial σ K) (μ : σ →₀ ℕ) :
    (invFactScale f).coeff μ = f.coeff μ * ((monoFact μ : K))⁻¹ :=
  coeff_sum_monomial_scale (fun x => ((monoFact x : K))⁻¹) f μ

/-- In characteristic zero, `factScale` is a graded `K`-linear automorphism of `MvPolynomial σ K`. -/
noncomputable def factScaleEquiv (σ K : Type*) [Field K] [CharZero K] :
    MvPolynomial σ K ≃ₗ[K] MvPolynomial σ K :=
  LinearEquiv.ofLinearMap factScale invFactScale
    (by
      ext f μ
      simp only [LinearMap.comp_apply, LinearMap.id_apply, coeff_factScale, coeff_invFactScale]
      have hne : (monoFact μ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (monoFact_pos μ))
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one])
    (by
      ext f μ
      simp only [LinearMap.comp_apply, LinearMap.id_apply, coeff_invFactScale, coeff_factScale]
      have hne : (monoFact μ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (monoFact_pos μ))
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one])

/-- **Differential Apolarity Action (`diffAction g f`):**
The polynomial `g` acts on `f` as a constant-coefficient differential operator `g(∂_1, ..., ∂_n) f`,
with exact monomial formula `(X^α)(∂)(X^β) = (∏ i, descFactorial (β i) (α i)) X^{β - α}` when
`α ≤ β` and `0` otherwise. -/
noncomputable def diffAction {σ R : Type*} [CommSemiring R]
    (g f : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ α ∈ g.support, ∑ β ∈ f.support,
    if α ≤ β then
      MvPolynomial.monomial (β - α)
        (g.coeff α * f.coeff β * (descFactProd α (β - α) : R))
    else 0

/-- Exact coefficient formula for `diffAction g f`. -/
theorem coeff_diffAction {σ R : Type*} [CommSemiring R]
    (g f : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (diffAction g f).coeff γ =
      ∑ α ∈ g.support, g.coeff α * f.coeff (α + γ) * (descFactProd α γ : R) := by
  classical
  unfold diffAction
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : α + γ ∈ f.support
  · rw [Finset.sum_eq_single (α + γ)]
    · have hle : α ≤ α + γ := le_self_add
      rw [ite_pos' hle, add_tsub_cancel_left, MvPolynomial.coeff_monomial, ite_pos' rfl]
    · intro β _ hne
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial, ite_neg']
        intro heq
        exact hne (by rw [← heq, add_tsub_cancel_of_le hle])
      · simp
    · intro h'; exact absurd hmem h'
  · rw [Finset.sum_eq_zero]
    · have h0 : f.coeff (α + γ) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      simp [h0]
    · intro β hβ
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial, ite_neg']
        intro heq
        apply hmem
        have : α + γ = β := by rw [← heq, add_tsub_cancel_of_le hle]
        rwa [this]
      · simp

/-- `coeff_diffAction` summed over any finite set `s` containing `g.support`. -/
theorem coeff_diffAction_eq_sum_of_subset {σ R : Type*} [CommSemiring R]
    (g f : MvPolynomial σ R) (γ : σ →₀ ℕ) {s : Finset (σ →₀ ℕ)} (hs : g.support ⊆ s) :
    (diffAction g f).coeff γ =
      ∑ α ∈ s, g.coeff α * f.coeff (α + γ) * (descFactProd α γ : R) := by
  rw [coeff_diffAction]
  refine Finset.sum_subset hs fun α _ hα => ?_
  have h0 : g.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
  simp [h0]

/-- Exact coefficient formula when differentiating by a single monomial. -/
theorem coeff_diffAction_monomial {σ R : Type*} [CommSemiring R]
    (α : σ →₀ ℕ) (c : R) (f : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (diffAction (MvPolynomial.monomial α c) f).coeff γ =
      c * f.coeff (α + γ) * (descFactProd α γ : R) := by
  classical
  rw [coeff_diffAction_eq_sum_of_subset (MvPolynomial.monomial α c) f γ
    (s := {α}) MvPolynomial.support_monomial_subset]
  simp [MvPolynomial.coeff_monomial]

/-- `diffAction 0 f = 0`. -/
@[simp] theorem diffAction_zero_left {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    diffAction 0 f = 0 := by
  ext γ; simp [coeff_diffAction]

/-- `diffAction g 0 = 0`. -/
@[simp] theorem diffAction_zero_right {σ R : Type*} [CommSemiring R] (g : MvPolynomial σ R) :
    diffAction g 0 = 0 := by
  ext γ; simp [coeff_diffAction]

/-- `diffAction 1 f = f`. -/
@[simp] theorem diffAction_one_left {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    diffAction 1 f = f := by
  ext γ
  rw [show (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 from rfl,
    coeff_diffAction_monomial]
  simp

/-- `diffAction (C c) f = c • f`. -/
@[simp] theorem diffAction_C_left {σ R : Type*} [CommSemiring R] (c : R) (f : MvPolynomial σ R) :
    diffAction (C c) f = c • f := by
  ext γ
  rw [show (C c : MvPolynomial σ R) = MvPolynomial.monomial 0 c from rfl,
    coeff_diffAction_monomial, MvPolynomial.coeff_smul, smul_eq_mul]
  simp

/-- `diffAction` is additive in the operator argument. -/
theorem diffAction_add_left {σ R : Type*} [CommSemiring R]
    (g₁ g₂ f : MvPolynomial σ R) :
    diffAction (g₁ + g₂) f = diffAction g₁ f + diffAction g₂ f := by
  classical
  ext γ
  let s := g₁.support ∪ g₂.support
  rw [coeff_diffAction_eq_sum_of_subset (g₁ + g₂) f γ (s := s) MvPolynomial.support_add,
    coeff_add',
    coeff_diffAction_eq_sum_of_subset g₁ f γ (s := s) Finset.subset_union_left,
    coeff_diffAction_eq_sum_of_subset g₂ f γ (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_add']; ring

/-- `diffAction` is additive in the polynomial argument. -/
theorem diffAction_add_right {σ R : Type*} [CommSemiring R]
    (g f₁ f₂ : MvPolynomial σ R) :
    diffAction g (f₁ + f₂) = diffAction g f₁ + diffAction g f₂ := by
  ext γ
  rw [coeff_diffAction, coeff_add', coeff_diffAction, coeff_diffAction,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_add']; ring

/-- `diffAction` is scalar-linear in the operator argument. -/
theorem diffAction_smul_left {σ R : Type*} [CommSemiring R]
    (c : R) (g f : MvPolynomial σ R) :
    diffAction (c • g) f = c • diffAction g f := by
  classical
  ext γ
  rw [coeff_diffAction_eq_sum_of_subset (c • g) f γ (s := g.support) MvPolynomial.support_smul,
    MvPolynomial.coeff_smul, smul_eq_mul, coeff_diffAction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

/-- `diffAction` is scalar-linear in the polynomial argument. -/
theorem diffAction_smul_right {σ R : Type*} [CommSemiring R]
    (c : R) (g f : MvPolynomial σ R) :
    diffAction g (c • f) = c • diffAction g f := by
  ext γ
  rw [coeff_diffAction, MvPolynomial.coeff_smul, smul_eq_mul, coeff_diffAction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

/-- `diffAction` preserves negation in the operator argument. -/
theorem diffAction_neg_left {σ R : Type*} [CommRing R] (g f : MvPolynomial σ R) :
    diffAction (-g) f = -diffAction g f := by
  rw [← neg_one_smul R g, diffAction_smul_left, neg_one_smul]

/-- `diffAction` preserves subtraction in the operator argument. -/
theorem diffAction_sub_left {σ R : Type*} [CommRing R] (g₁ g₂ f : MvPolynomial σ R) :
    diffAction (g₁ - g₂) f = diffAction g₁ f - diffAction g₂ f := by
  rw [sub_eq_add_neg, diffAction_add_left, diffAction_neg_left, ← sub_eq_add_neg]

/-- `diffAction` preserves subtraction in the polynomial argument. -/
theorem diffAction_sub_right {σ R : Type*} [CommRing R] (g f₁ f₂ : MvPolynomial σ R) :
    diffAction g (f₁ - f₂) = diffAction g f₁ - diffAction g f₂ := by
  rw [sub_eq_add_neg, diffAction_add_right, ← neg_one_smul R f₂, diffAction_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- `diffAction` distributes over finite sums in the operator argument. -/
theorem diffAction_sum_left {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → MvPolynomial σ R) (f : MvPolynomial σ R) :
    diffAction (∑ i ∈ s, g i) f = ∑ i ∈ s, diffAction (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, diffAction_add_left, ih, Finset.sum_insert ha]

/-- `diffAction` distributes over finite sums in the polynomial argument. -/
theorem diffAction_sum_right {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (g : MvPolynomial σ R) (f : ι → MvPolynomial σ R) :
    diffAction g (∑ i ∈ s, f i) = ∑ i ∈ s, diffAction g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, diffAction_add_right, ih, Finset.sum_insert ha]

/-- **Differential-Contraction Intertwining Theorem (`factScale_diffAction`):**
Over every commutative semiring `R`, `factScale (diffAction g f) = contract g (factScale f)`. -/
theorem factScale_diffAction {σ R : Type*} [CommSemiring R]
    (g f : MvPolynomial σ R) :
    factScale (diffAction g f) = contract g (factScale f) := by
  classical
  ext γ
  rw [coeff_factScale, coeff_diffAction, coeff_contract, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_factScale]
  have hm : (descFactProd α γ : R) * (monoFact γ : R) = (monoFact (α + γ) : R) := by
    rw [← Nat.cast_mul, descFactProd_mul_monoFact α γ]
  calc
    g.coeff α * f.coeff (α + γ) * (descFactProd α γ : R) * (monoFact γ : R)
        = g.coeff α * f.coeff (α + γ) * ((descFactProd α γ : R) * (monoFact γ : R)) := by ring
    _ = g.coeff α * (f.coeff (α + γ) * (monoFact (α + γ) : R)) := by rw [hm]; ring

/-- **Associativity Law (`diffAction_mul`):**
`diffAction (g₁ * g₂) f = diffAction g₁ (diffAction g₂ f)` over every `[CommSemiring R]`. -/
theorem diffAction_mul {σ R : Type*} [CommSemiring R]
    (g₁ g₂ f : MvPolynomial σ R) :
    diffAction (g₁ * g₂) f = diffAction g₁ (diffAction g₂ f) := by
  classical
  induction g₁ using MvPolynomial.induction_on' with
  | monomial α₁ c₁ =>
      induction g₂ using MvPolynomial.induction_on' with
      | monomial α₂ c₂ =>
          ext γ
          rw [MvPolynomial.monomial_mul_monomial, coeff_diffAction_monomial, coeff_diffAction_monomial,
            coeff_diffAction_monomial]
          have hadd : α₁ + α₂ + γ = α₂ + (α₁ + γ) := by
            rw [add_comm α₁ α₂, add_assoc]
          have hd : (descFactProd (α₁ + α₂) γ : R) =
              (descFactProd α₁ γ : R) * (descFactProd α₂ (α₁ + γ) : R) := by
            rw [← Nat.cast_mul, descFactProd_add_left α₁ α₂ γ]
          rw [hadd, hd]; ring
      | add p q ihp ihq =>
          rw [mul_add, diffAction_add_left, diffAction_add_left, diffAction_add_right, ihp, ihq]
  | add p q ihp ihq =>
      rw [add_mul, diffAction_add_left, diffAction_add_left, ihp, ihq]

/-- Differentiating by `X i` coincides identically with `MvPolynomial.pderiv i`. -/
theorem diffAction_X_eq_pderiv {σ R : Type*} [CommSemiring R]
    (i : σ) (f : MvPolynomial σ R) :
    diffAction (X i) f = MvPolynomial.pderiv i f := by
  ext γ
  rw [MvPolynomial.X, coeff_diffAction_monomial, MvPolynomial.coeff_pderiv,
    descFactProd_single_one, one_mul, add_comm (Finsupp.single i 1) γ]
  push_cast; rfl

/-- `diffAction` sends `(S_k, S_d)` into `S_{d - k}` when `k ≤ d`. -/
theorem diffAction_isHomogeneous {σ R : Type*} [CommSemiring R] {k d : ℕ}
    {g f : MvPolynomial σ R} (hg : g.IsHomogeneous k) (hf : f.IsHomogeneous d) (hkd : k ≤ d) :
    (diffAction g f).IsHomogeneous (d - k) := by
  intro γ hγ
  rw [coeff_diffAction] at hγ
  obtain ⟨α, hα, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  have hgα : g.coeff α ≠ 0 := by
    intro h0; exact hterm (by simp [h0])
  have hfαγ : f.coeff (α + γ) ≠ 0 := by
    intro h0; exact hterm (by simp [h0])
  have h1 : α.degree = k := (weight_one_eq_degree α).symm.trans (hg hgα)
  have h2 : (α + γ).degree = d := (weight_one_eq_degree (α + γ)).symm.trans (hf hfαγ)
  rw [weight_one_eq_degree]
  have hadd := finsupp_degree_add α γ
  omega

/-- Differentiating a degree-`d` form by an operator of degree `k > d` yields `0`. -/
theorem diffAction_eq_zero_of_lt {σ R : Type*} [CommSemiring R] {k d : ℕ}
    {g f : MvPolynomial σ R} (hg : g.IsHomogeneous k) (hf : f.IsHomogeneous d) (hdk : d < k) :
    diffAction g f = 0 := by
  ext γ
  rw [coeff_zero', coeff_diffAction]
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hgα : g.coeff α = 0
  · simp [hgα]
  · by_cases hfαγ : f.coeff (α + γ) = 0
    · simp [hfαγ]
    · exfalso
      have h1 : α.degree = k := (weight_one_eq_degree α).symm.trans (hg hgα)
      have h2 : (α + γ).degree = d := (weight_one_eq_degree (α + γ)).symm.trans (hf hfαγ)
      have hadd := finsupp_degree_add α γ
      omega

/-- `diffAction` preserves multilinearity. -/
theorem isMultilinear_diffAction {σ R : Type*} [CommSemiring R]
    (g : MvPolynomial σ R) {f : MvPolynomial σ R} (hf : IsMultilinear f) :
    IsMultilinear (diffAction g f) := by
  intro γ hγ i
  rw [MvPolynomial.mem_support_iff, coeff_diffAction] at hγ
  obtain ⟨α, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  have hfαγ : f.coeff (α + γ) ≠ 0 := by
    intro h0; exact hterm (by simp [h0])
  have hle := hf (α + γ) (MvPolynomial.mem_support_iff.mpr hfαγ) i
  simp only [Finsupp.add_apply] at hle
  omega

/-- On every multilinear polynomial `f`, `diffAction g f = contract g f` identically over every
commutative semiring `R`. -/
theorem diffAction_eq_contract_of_isMultilinear {σ R : Type*} [CommSemiring R]
    (g : MvPolynomial σ R) {f : MvPolynomial σ R} (hf : IsMultilinear f) :
    diffAction g f = contract g f := by
  have h1 := factScale_diffAction g f
  rw [factScale_eq_self_of_isMultilinear (isMultilinear_diffAction g hf),
    factScale_eq_self_of_isMultilinear hf] at h1
  exact h1

/-- Variable renaming along an equivalence `e : σ ≃ τ` commutes with `diffAction`. -/
theorem diffAction_rename {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) (g f : MvPolynomial σ R) :
    diffAction (MvPolynomial.rename e g) (MvPolynomial.rename e f) =
      MvPolynomial.rename e (diffAction g f) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial α c =>
      ext γ
      let γ' : σ →₀ ℕ := Finsupp.mapDomain e.symm γ
      have hmapγ : Finsupp.mapDomain e γ' = γ := by
        change Finsupp.mapDomain e (Finsupp.mapDomain e.symm γ) = γ
        rw [← Finsupp.mapDomain_comp, show (e ∘ e.symm : τ → τ) = id from funext e.apply_symm_apply,
          Finsupp.mapDomain_id]
      have hdesc : descFactProd (Finsupp.mapDomain e α) γ = descFactProd α γ' := by
        unfold descFactProd
        rw [support_mapDomain_of_injective e.injective α, Finset.prod_image (fun _ _ _ _ h => e.injective h)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : (Finsupp.mapDomain e α) (e i) = α i :=
          Finsupp.mapDomain_apply_of_injective e.injective α i
        have h2 : γ (e i) = γ' i := by
          conv_lhs => rw [← hmapγ]
          exact Finsupp.mapDomain_apply_of_injective e.injective γ' i
        rw [h1, h2]
      rw [MvPolynomial.rename_monomial, coeff_diffAction_monomial, ← hmapγ,
        ← Finsupp.mapDomain_add, MvPolynomial.coeff_rename_mapDomain _ e.injective,
        MvPolynomial.coeff_rename_mapDomain _ e.injective, coeff_diffAction_monomial, hmapγ, hdesc]
  | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, diffAction_add_left, diffAction_add_left, map_add, ih₁, ih₂]

/-- Linear form `∑ i, a i • X i` determined by a coefficient vector `a : σ → R`. -/
noncomputable def linForm {σ R : Type*} [Fintype σ] [CommSemiring R] (a : σ → R) :
    MvPolynomial σ R :=
  ∑ i : σ, a i • X i

/-- `linForm a` is homogeneous of degree `1`. -/
theorem linForm_isHomogeneous {σ R : Type*} [Fintype σ] [CommSemiring R] (a : σ → R) :
    (linForm a).IsHomogeneous 1 := by
  unfold linForm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [← MvPolynomial.C_mul']
  simpa using (MvPolynomial.isHomogeneous_C σ (a i)).mul (MvPolynomial.isHomogeneous_X R i)

/-- Partial derivative `∂_i (linForm a) = C (a i)`. -/
@[simp] theorem pderiv_linForm {σ R : Type*} [Fintype σ] [CommSemiring R]
    (a : σ → R) (i : σ) :
    MvPolynomial.pderiv i (linForm a) = C (a i) := by
  classical
  unfold linForm
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Derivation.map_smul, MvPolynomial.pderiv_X_self, Algebra.smul_def, mul_one,
      MvPolynomial.algebraMap_eq]
  · intro j _ hj
    rw [Derivation.map_smul, MvPolynomial.pderiv_X_of_ne hj, smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Partial derivative of a power of a linear form:
`∂_i ((linForm a)^d) = (d : R) • a i • (linForm a)^(d - 1)`. -/
theorem pderiv_linForm_pow {σ R : Type*} [Fintype σ] [CommSemiring R]
    (a : σ → R) (d : ℕ) (i : σ) :
    MvPolynomial.pderiv i (linForm a ^ d) = ((d : R) * a i) • (linForm a ^ (d - 1)) := by
  rw [MvPolynomial.pderiv_pow, pderiv_linForm, ← MvPolynomial.C_mul',
    MvPolynomial.C_mul, map_natCast]
  ring

/-- Differentiating `(linForm a)^d` by a single monomial `X^α` of degree `k ≤ d`. -/
theorem diffAction_monomial_linForm_pow {σ R : Type*} [Fintype σ] [CommSemiring R]
    (a : σ → R) (d : ℕ) (α : σ →₀ ℕ) (c : R) (hle : α.degree ≤ d) :
    diffAction (MvPolynomial.monomial α c) (linForm a ^ d) =
      ((d.descFactorial α.degree : R) * MvPolynomial.eval a (MvPolynomial.monomial α c)) •
        (linForm a ^ (d - α.degree)) := by
  classical
  have hgen : ∀ k : ℕ, ∀ α : σ →₀ ℕ, α.degree = k → ∀ d : ℕ, k ≤ d →
      diffAction (MvPolynomial.monomial α (1 : R)) (linForm a ^ d) =
        ((d.descFactorial k : R) * MvPolynomial.eval a (MvPolynomial.monomial α (1 : R))) •
          (linForm a ^ (d - k)) := by
    intro k
    induction k with
    | zero =>
        intro α hα d _
        have hα0 : α = 0 := by
          ext i
          by_contra hi
          have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr hi
          have hpos : 0 < α i := Nat.pos_of_ne_zero hi
          have hle1 : α i ≤ ∑ j ∈ α.support, α j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          change ∑ j ∈ α.support, α j = 0 at hα
          omega
        subst hα0
        rw [show MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : R) = 1 from rfl, diffAction_one_left,
          map_one, Nat.descFactorial_zero, Nat.cast_one, mul_one, one_smul, Nat.sub_zero]
    | succ k ih =>
        intro α hα d hkd
        have hne : α.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : α.degree = 0 := by change ∑ j ∈ α.support, α j = 0; simp [hemp]
          omega
        obtain ⟨i, hi⟩ := hne
        have hpos : 1 ≤ α i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        let α' : σ →₀ ℕ := α - Finsupp.single i 1
        have hsplit : α = Finsupp.single i 1 + α' := by
          ext j
          simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : i = j
          · subst hj; simp; omega
          · simp [hj]
        have hdeg' : α'.degree = k := by
          have := congrArg Finsupp.degree hsplit
          rw [finsupp_degree_add, finsupp_degree_single] at this
          omega
        have hmono : MvPolynomial.monomial α (1 : R) =
            X i * MvPolynomial.monomial α' (1 : R) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hsplit]
        rw [hmono, diffAction_mul, ih α' hdeg' d (by omega), diffAction_smul_right,
          diffAction_X_eq_pderiv, pderiv_linForm_pow, smul_smul, map_mul, MvPolynomial.eval_X,
          show d - k - 1 = d - (k + 1) by omega]
        congr 1
        have hdesc : (d.descFactorial (k + 1) : R) =
            ((d - k : ℕ) : R) * (d.descFactorial k : R) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul]
        rw [hdesc]; ring
  have h1 : MvPolynomial.monomial α c = c • MvPolynomial.monomial α (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hev : MvPolynomial.eval a (MvPolynomial.monomial α c) =
      c * MvPolynomial.eval a (MvPolynomial.monomial α (1 : R)) := by
    rw [h1, ← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C]
  rw [hev, h1, diffAction_smul_left, hgen α.degree α rfl d hle, smul_smul]
  congr 1; ring

/-- **Linear-Power Differentiation Formula (`diffAction_homog_linForm_pow`):**
For every homogeneous operator `Θ ∈ S_k` (`k ≤ d`),
`diffAction Θ ((linForm a)^d) = (d.descFactorial k * eval a Θ) • (linForm a)^(d - k)`. -/
theorem diffAction_homog_linForm_pow {σ R : Type*} [Fintype σ] [CommSemiring R]
    (a : σ → R) {k d : ℕ} {Θ : MvPolynomial σ R}
    (hΘ : Θ.IsHomogeneous k) (hle : k ≤ d) :
    diffAction Θ (linForm a ^ d) =
      ((d.descFactorial k : R) * MvPolynomial.eval a Θ) • (linForm a ^ (d - k)) := by
  classical
  conv_lhs => rw [Θ.as_sum]
  rw [diffAction_sum_left]
  have hsum : ∀ α ∈ Θ.support,
      diffAction (MvPolynomial.monomial α (Θ.coeff α)) (linForm a ^ d) =
        ((d.descFactorial k : R) * MvPolynomial.eval a (MvPolynomial.monomial α (Θ.coeff α))) •
          (linForm a ^ (d - k)) := by
    intro α hα
    have hdeg : α.degree = k :=
      (weight_one_eq_degree α).symm.trans (hΘ (MvPolynomial.mem_support_iff.mp hα))
    have h := diffAction_monomial_linForm_pow a d α (Θ.coeff α) (by omega)
    rwa [hdeg] at h
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_smul, ← Finset.mul_sum, ← map_sum, ← Θ.as_sum]

/-- Differential operator `diffAction g` packaged as a `K`-linear endomorphism of `MvPolynomial σ K`. -/
noncomputable def diffActionLinear {σ R : Type*} [CommSemiring R] (g : MvPolynomial σ R) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun f := diffAction g f
  map_add' := diffAction_add_right g
  map_smul' c f := diffAction_smul_right c g f

/-! ## Section 2: Linear-Series Apolar Ideals, Differential Spaces, and Exact Duality -/

/-- Predicate asserting that an ideal `I` of `MvPolynomial σ R` is homogeneous (closed under
taking homogeneous components of every degree). -/
def IsHomogIdeal {σ R : Type*} [CommRing R] (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∀ f ∈ I, ∀ k : ℕ, MvPolynomial.homogeneousComponent k f ∈ I

/-- The **apolar (annihilating) ideal `W^⊥`** of a subspace `W ⊆ MvPolynomial σ K`:
all differential operators `Θ` satisfying `diffAction Θ f = 0` for every `f ∈ W`. -/
noncomputable def diffApolarIdeal {σ K : Type*} [Field K]
    (W : Submodule K (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) where
  carrier := { Θ | ∀ f ∈ W, diffAction Θ f = 0 }
  add_mem' h₁ h₂ f hf := by rw [diffAction_add_left, h₁ f hf, h₂ f hf, add_zero]
  zero_mem' f _ := diffAction_zero_left f
  smul_mem' c Θ hΘ f hf := by
    change diffAction (c * Θ) f = 0
    rw [diffAction_mul, hΘ f hf, diffAction_zero_right]

/-- Membership characterization for `diffApolarIdeal W`. -/
@[simp] theorem mem_diffApolarIdeal {σ K : Type*} [Field K]
    {W : Submodule K (MvPolynomial σ K)} {Θ : MvPolynomial σ K} :
    Θ ∈ diffApolarIdeal W ↔ ∀ f ∈ W, diffAction Θ f = 0 := Iff.rfl

/-- Apolar ideal `F^⊥` of a single polynomial `F`. -/
noncomputable def diffApolarIdealForm {σ K : Type*} [Field K]
    (F : MvPolynomial σ K) : Ideal (MvPolynomial σ K) :=
  diffApolarIdeal (Submodule.span K {F})

/-- Membership characterization for `diffApolarIdealForm F`. -/
@[simp] theorem mem_diffApolarIdealForm {σ K : Type*} [Field K]
    {F Θ : MvPolynomial σ K} :
    Θ ∈ diffApolarIdealForm F ↔ diffAction Θ F = 0 := by
  constructor
  · intro h; exact h F (Submodule.subset_span rfl)
  · intro h f hf
    rw [Submodule.mem_span_singleton] at hf
    rcases hf with ⟨c, rfl⟩
    rw [diffAction_smul_right, h, smul_zero]

/-- Monotonicity: if `W₁ ≤ W₂`, then `W₂^⊥ ≤ W₁^⊥`. -/
theorem diffApolarIdeal_anti {σ K : Type*} [Field K]
    {W₁ W₂ : Submodule K (MvPolynomial σ K)} (h : W₁ ≤ W₂) :
    diffApolarIdeal W₂ ≤ diffApolarIdeal W₁ :=
  fun _ hΘ f hf => hΘ f (h hf)

/-- Bridge to `Shafiei12.apolarIdeal`: over `[Field K] [CharZero K]`,
`diffApolarIdealForm F = Shafiei12ApolarIdealCore.apolarIdeal (factScale F)`. -/
theorem diffApolarIdealForm_eq_shafiei12 {σ K : Type*} [Field K] [CharZero K]
    (F : MvPolynomial σ K) :
    diffApolarIdealForm F = Shafiei12ApolarIdealCore.apolarIdeal (factScale F) := by
  ext Θ
  rw [mem_diffApolarIdealForm, Shafiei12ApolarIdealCore.mem_apolarIdeal, ← factScale_diffAction]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    have hinj := (factScaleEquiv σ K).injective
    exact hinj (by simpa [factScaleEquiv] using h)

/-- For every multilinear polynomial `F`, `diffApolarIdealForm F = apolarIdeal F` over every field. -/
theorem diffApolarIdealForm_eq_shafiei12_of_isMultilinear {σ K : Type*} [Field K]
    {F : MvPolynomial σ K} (hF : IsMultilinear F) :
    diffApolarIdealForm F = Shafiei12ApolarIdealCore.apolarIdeal F := by
  ext Θ
  rw [mem_diffApolarIdealForm, Shafiei12ApolarIdealCore.mem_apolarIdeal,
    diffAction_eq_contract_of_isMultilinear Θ hF]

/-- Every homogeneous component of `diffAction g f` equals `diffAction (homogComp k g) f` when `f`
is homogeneous of degree `d`. -/
theorem coeff_diffAction_homogeneousComponent {σ R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (g : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (diffAction g f).coeff γ =
      if γ.degree ≤ d then
        (diffAction (MvPolynomial.homogeneousComponent (d - γ.degree) g) f).coeff γ
      else 0 := by
  classical
  split_ifs with hγd
  · rw [coeff_diffAction_eq_sum_of_subset
      (MvPolynomial.homogeneousComponent (d - γ.degree) g) f γ (s := g.support)]
    · rw [coeff_diffAction]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hfαγ : f.coeff (α + γ) = 0
      · simp [hfαγ]
      · have hdeg : (α + γ).degree = d := (weight_one_eq_degree _).symm.trans (hf hfαγ)
        have hα : α.degree = d - γ.degree := by
          have := finsupp_degree_add α γ; omega
        rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hα]
    · intro α hα
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
      split_ifs at hα with h
      · exact MvPolynomial.mem_support_iff.mpr hα
      · exact absurd rfl hα
  · rw [coeff_diffAction]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hfαγ : f.coeff (α + γ) = 0
    · simp [hfαγ]
    · exfalso
      have hdeg : (α + γ).degree = d := (weight_one_eq_degree _).symm.trans (hf hfαγ)
      have := finsupp_degree_add α γ
      omega

/-- The apolar ideal `W^⊥` of any homogeneous linear series `W ≤ S_d` is a homogeneous ideal. -/
theorem diffApolarIdeal_isHomogIdeal {σ K : Type*} [Field K] {d : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    IsHomogIdeal (diffApolarIdeal W) := by
  intro Θ hΘ k f hf
  have hfhom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).mp (hW hf)
  by_cases hkd : k ≤ d
  · ext γ
    rw [coeff_zero']
    by_cases hγ : γ.degree = d - k
    · have h0 := congrArg (fun p => p.coeff γ) (hΘ f hf)
      rw [coeff_zero', coeff_diffAction_homogeneousComponent hfhom Θ γ,
        ite_pos' (by omega), show d - γ.degree = k by omega] at h0
      exact h0
    · by_contra hne
      have hhom := diffAction_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k Θ)
        hfhom hkd hne
      exact hγ ((weight_one_eq_degree γ).symm.trans hhom)
  · exact diffAction_eq_zero_of_lt (MvPolynomial.homogeneousComponent_isHomogeneous k Θ)
      hfhom (by omega)

/-- Every homogeneous polynomial of degree `k > d` lies in `W^⊥` for `W ≤ S_d`. -/
theorem mem_diffApolarIdeal_of_lt {σ K : Type*} [Field K] {d k : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous k) (hdk : d < k) :
    Θ ∈ diffApolarIdeal W := fun f hf =>
  diffAction_eq_zero_of_lt hΘ ((MvPolynomial.mem_homogeneousSubmodule d f).mp (hW hf)) hdk

/-- The **total differential space `Diff(W)`**: the `K`-subspace of `MvPolynomial σ K` spanned by
all partial derivatives `diffAction g f` of all orders `g ∈ S` and all `f ∈ W`. -/
noncomputable def diffSpaceTotal {σ : Type*} (K : Type*) [Field K]
    (W : Submodule K (MvPolynomial σ K)) : Submodule K (MvPolynomial σ K) :=
  ⨆ g : MvPolynomial σ K, W.map (diffActionLinear g)

/-- The **degree-`k` differential space `Diff(W)_k`**: the intersection of `Diff(W)` with
`homogeneousSubmodule σ K k`. -/
noncomputable def diffDegSpace {σ : Type*} (K : Type*) [Field K]
    (W : Submodule K (MvPolynomial σ K)) (k : ℕ) : Submodule K (MvPolynomial σ K) :=
  diffSpaceTotal K W ⊓ MvPolynomial.homogeneousSubmodule σ K k

/-- `diffAction g f ∈ diffSpaceTotal K W` whenever `f ∈ W`. -/
theorem diffAction_mem_diffSpaceTotal {σ : Type*} (K : Type*) [Field K]
    {W : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K} (hf : f ∈ W)
    (g : MvPolynomial σ K) : diffAction g f ∈ diffSpaceTotal K W :=
  Submodule.mem_iSup_of_mem g ⟨f, hf, rfl⟩

/-- `W ≤ diffSpaceTotal K W`. -/
theorem le_diffSpaceTotal {σ : Type*} (K : Type*) [Field K]
    (W : Submodule K (MvPolynomial σ K)) : W ≤ diffSpaceTotal K W := fun f hf => by
  have := diffAction_mem_diffSpaceTotal K hf 1
  rwa [diffAction_one_left] at this

/-- `diffSpaceTotal K W` is closed under `diffAction h`. -/
theorem diffAction_mem_diffSpaceTotal_of_mem {σ : Type*} (K : Type*) [Field K]
    {W : Submodule K (MvPolynomial σ K)} (h : MvPolynomial σ K)
    {p : MvPolynomial σ K} (hp : p ∈ diffSpaceTotal K W) :
    diffAction h p ∈ diffSpaceTotal K W := by
  have hle : diffSpaceTotal K W ≤ (diffSpaceTotal K W).comap (diffActionLinear h) := by
    refine iSup_le fun g => ?_
    rintro _ ⟨f, hf, rfl⟩
    change diffAction h (diffAction g f) ∈ diffSpaceTotal K W
    rw [← diffAction_mul]
    exact diffAction_mem_diffSpaceTotal K hf (h * g)
  exact hle hp

/-- Monotonicity of `diffSpaceTotal`. -/
theorem diffSpaceTotal_mono {σ : Type*} (K : Type*) [Field K]
    {W₁ W₂ : Submodule K (MvPolynomial σ K)} (h : W₁ ≤ W₂) :
    diffSpaceTotal K W₁ ≤ diffSpaceTotal K W₂ :=
  iSup_mono fun _ => Submodule.map_mono h

/-- Every element of `diffSpaceTotal K W` for `W ≤ S_d` is a sum of homogeneous components of
degrees `0 .. d` lying in `diffDegSpace K W k`. -/
theorem homogeneousComponent_mem_diffDegSpace {σ : Type*} (K : Type*) [Field K] {d : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {p : MvPolynomial σ K} (hp : p ∈ diffSpaceTotal K W) (k : ℕ) :
    MvPolynomial.homogeneousComponent k p ∈ diffDegSpace K W k := by
  refine ⟨?_, MvPolynomial.homogeneousComponent_isHomogeneous k p⟩
  have hle : diffSpaceTotal K W ≤
      (diffSpaceTotal K W).comap (MvPolynomial.homogeneousComponent k) := by
    refine iSup_le fun g => ?_
    rintro _ ⟨f, hf, rfl⟩
    have hfhom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).mp (hW hf)
    change MvPolynomial.homogeneousComponent k (diffAction g f) ∈ diffSpaceTotal K W
    by_cases hkd : k ≤ d
    · have heq : MvPolynomial.homogeneousComponent k (diffAction g f) =
          diffAction (MvPolynomial.homogeneousComponent (d - k) g) f := by
        ext γ
        rw [MvPolynomial.coeff_homogeneousComponent]
        by_cases hγ : γ.degree = k
        · rw [ite_pos' hγ, coeff_diffAction_homogeneousComponent hfhom g γ,
            ite_pos' (by omega), hγ]
        · rw [ite_neg' hγ]
          symm
          by_contra hne
          have hhom := diffAction_isHomogeneous
            (MvPolynomial.homogeneousComponent_isHomogeneous (d - k) g) hfhom (by omega) hne
          have hdeg : γ.degree = d - (d - k) := (weight_one_eq_degree γ).symm.trans hhom
          omega
      rw [heq]
      exact diffAction_mem_diffSpaceTotal K hf _
    · have heq : MvPolynomial.homogeneousComponent k (diffAction g f) = 0 := by
        ext γ
        rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero']
        split_ifs with hγ
        · rw [coeff_diffAction_homogeneousComponent hfhom g γ, ite_neg' (by omega)]
        · rfl
      rw [heq]
      exact Submodule.zero_mem _
  exact hle hp

/-- For `k > d` and `W ≤ S_d`, `diffDegSpace K W k = ⊥`. -/
theorem diffDegSpace_eq_bot_of_gt {σ : Type*} (K : Type*) [Field K] {d k : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    (hdk : d < k) : diffDegSpace K W k = ⊥ := by
  rw [eq_bot_iff]
  intro p ⟨hp1, hp2⟩
  rw [Submodule.mem_bot]
  have hle : diffSpaceTotal K W ≤
      { carrier := { q | ∀ γ, q.coeff γ ≠ 0 → γ.degree ≤ d }
        add_mem' := fun {a b} ha hb γ hγ => by
          rw [coeff_add'] at hγ
          by_cases h1 : a.coeff γ = 0
          · exact hb γ (by intro h2; exact hγ (by simp [h1, h2]))
          · exact ha γ h1
        zero_mem' := fun _ h => absurd rfl h
        smul_mem' := fun c {a} ha γ hγ => by
          rw [MvPolynomial.coeff_smul, smul_eq_mul] at hγ
          exact ha γ (right_ne_zero_of_mul hγ) : Submodule K (MvPolynomial σ K) } := by
    refine iSup_le fun g => ?_
    rintro _ ⟨f, hf, rfl⟩ γ hγ
    have hfhom := (MvPolynomial.mem_homogeneousSubmodule d f).mp (hW hf)
    change (diffAction g f).coeff γ ≠ 0 at hγ
    rw [coeff_diffAction_homogeneousComponent hfhom g γ] at hγ
    by_contra hgt
    rw [ite_neg' hgt] at hγ
    exact hγ rfl
  ext γ
  rw [coeff_zero']
  by_contra hne
  have h1 := hle hp1 γ hne
  have h2 : γ.degree = k := (weight_one_eq_degree γ).symm.trans
    ((MvPolynomial.mem_homogeneousSubmodule k p).mp hp2 hne)
  omega

/-- `diffSpaceTotal K W = ⨆ k ∈ Finset.range (d + 1), diffDegSpace K W k` for `W ≤ S_d`. -/
theorem diffSpaceTotal_eq_biSup_diffDegSpace {σ : Type*} (K : Type*) [Field K] {d : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    diffSpaceTotal K W = ⨆ k ∈ Finset.range (d + 1), diffDegSpace K W k := by
  refine le_antisymm ?_ (iSup₂_le fun k _ => inf_le_left)
  intro p hp
  rw [← MvPolynomial.sum_homogeneousComponent p]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hkd : k ≤ d
  · exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem
      (Finset.mem_range.mpr (by omega)) (homogeneousComponent_mem_diffDegSpace K hW hp k))
  · have hmem := homogeneousComponent_mem_diffDegSpace K hW hp k
    rw [diffDegSpace_eq_bot_of_gt K hW (by omega), Submodule.mem_bot] at hmem
    rw [hmem]
    exact Submodule.zero_mem _

/-- Every `diffDegSpace K W k` is finite-dimensional over `K`. -/
theorem finite_diffDegSpace {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    (W : Submodule K (MvPolynomial σ K)) (k : ℕ) :
    Module.Finite K (diffDegSpace K W k) := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K k) :=
    finite_homogeneousSubmodule σ K k
  let ι : diffDegSpace K W k →ₗ[K] MvPolynomial.homogeneousSubmodule σ K k :=
    { toFun := fun x => ⟨x.1, x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ι := fun _ _ h =>
    Subtype.ext (congrArg (fun z : MvPolynomial.homogeneousSubmodule σ K k => (z : MvPolynomial σ K)) h)
  exact Module.Finite.of_injective ι hinj

/-- Total dimension of `Diff(W)` is the sum of its graded piece dimensions over `k = 0 .. d`. -/
theorem finrank_diffSpaceTotal {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    {d : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    Module.Finite K (diffSpaceTotal K W) ∧
      Module.finrank K (diffSpaceTotal K W) =
        ∑ k ∈ Finset.range (d + 1), Module.finrank K (diffDegSpace K W k) := by
  classical
  have hgen : ∀ s : Finset ℕ,
      Module.Finite K (↥(⨆ k ∈ s, diffDegSpace K W k)) ∧
        Module.finrank K (↥(⨆ k ∈ s, diffDegSpace K W k)) =
          ∑ k ∈ s, Module.finrank K (diffDegSpace K W k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hbot : (⨆ k ∈ (∅ : Finset ℕ), diffDegSpace K W k) = ⊥ := by simp
        rw [hbot, Finset.sum_empty]
        exact ⟨inferInstance, finrank_bot K (MvPolynomial σ K)⟩
    | insert a s ha ih =>
        rcases ih with ⟨hfin_s, hdim_s⟩
        have hsup : (⨆ k ∈ insert a s, diffDegSpace K W k) =
            diffDegSpace K W a ⊔ (⨆ k ∈ s, diffDegSpace K W k) := by
          refine le_antisymm ?_ ?_
          · refine iSup₂_le fun k hk => ?_
            rcases Finset.mem_insert.mp hk with rfl | hks
            · exact le_sup_left
            · exact le_trans (le_biSup (fun j => diffDegSpace K W j) hks) le_sup_right
          · refine sup_le (le_biSup (fun j => diffDegSpace K W j) (Finset.mem_insert_self a s)) ?_
            exact iSup₂_le fun k hk =>
              le_biSup (fun j => diffDegSpace K W j) (Finset.mem_insert_of_mem hk)
        have : Module.Finite K (diffDegSpace K W a) := finite_diffDegSpace K W a
        have : Module.Finite K (↥(⨆ k ∈ s, diffDegSpace K W k)) := hfin_s
        have hinf : diffDegSpace K W a ⊓ (⨆ k ∈ s, diffDegSpace K W k) = ⊥ := by
          rw [eq_bot_iff]
          intro p ⟨hp1, hp2⟩
          rw [Submodule.mem_bot]
          have hsub : (⨆ k ∈ s, diffDegSpace K W k) ≤
              { carrier := { q | ∀ γ, q.coeff γ ≠ 0 → γ.degree ∈ s }
                add_mem' := fun {a' b'} ha' hb' γ hγ => by
                  rw [coeff_add'] at hγ
                  by_cases h1 : a'.coeff γ = 0
                  · exact hb' γ (by intro h2; exact hγ (by simp [h1, h2]))
                  · exact ha' γ h1
                zero_mem' := fun _ h => absurd rfl h
                smul_mem' := fun _ {a'} ha' γ hγ => by
                  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hγ
                  exact ha' γ (right_ne_zero_of_mul hγ) : Submodule K (MvPolynomial σ K) } := by
            refine iSup₂_le fun k hk q hq γ hγ => ?_
            have hdeg : γ.degree = k := (weight_one_eq_degree γ).symm.trans
              ((MvPolynomial.mem_homogeneousSubmodule k q).mp hq.2 hγ)
            rwa [hdeg]
          ext γ
          rw [coeff_zero']
          by_contra hne
          have h1 : γ.degree = a := (weight_one_eq_degree γ).symm.trans
            ((MvPolynomial.mem_homogeneousSubmodule a p).mp hp1.2 hne)
          have h2 : γ.degree ∈ s := hsub hp2 γ hne
          exact ha (h1 ▸ h2)
        rw [hsup]
        refine ⟨inferInstance, ?_⟩
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq
          (diffDegSpace K W a) (⨆ k ∈ s, diffDegSpace K W k)
        rw [hinf, finrank_bot, add_zero, hdim_s] at hadd
        rw [hadd, Finset.sum_insert ha]
  rw [diffSpaceTotal_eq_biSup_diffDegSpace K hW]
  exact hgen (Finset.range (d + 1))

/-- Degree-`k` part of an ideal `I` inside `homogeneousSubmodule σ K k`. -/
noncomputable def homogIdealPart {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) (k : ℕ) :
    Submodule K (MvPolynomial.homogeneousSubmodule σ K k) :=
  (I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule σ K k).subtype

/-- Degree-`k` graded piece `(S / I)_k = S_k / (I ∩ S_k)` of a quotient ring `S / I`. -/
abbrev homogQuot {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) (k : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule σ K k ⧸ homogIdealPart K I k

/-- `homogQuot K I k` is finite-dimensional over `K`. -/
instance finite_homogQuot {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) (k : ℕ) : Module.Finite K (homogQuot K I k) := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K k) :=
    finite_homogeneousSubmodule σ K k
  exact Module.Finite.of_surjective (homogIdealPart K I k).mkQ (Submodule.mkQ_surjective _)

/-- If `I₁ ≤ I₂`, then `finrank K (homogQuot K I₂ k) ≤ finrank K (homogQuot K I₁ k)`. -/
theorem finrank_homogQuot_anti {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    {I₁ I₂ : Ideal (MvPolynomial σ K)} (hle : I₁ ≤ I₂) (k : ℕ) :
    Module.finrank K (homogQuot K I₂ k) ≤ Module.finrank K (homogQuot K I₁ k) := by
  have hsub : homogIdealPart K I₁ k ≤ homogIdealPart K I₂ k :=
    fun _ hx => hle hx
  let f : homogQuot K I₁ k →ₗ[K] homogQuot K I₂ k :=
    Submodule.mapQ (homogIdealPart K I₁ k) (homogIdealPart K I₂ k) LinearMap.id hsub
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- Degree-`k` apolar bilinear pairing `S_k →ₗ[K] Module.Dual K S_k` given by
`(Θ, h) ↦ (diffAction Θ h).coeff 0`. -/
noncomputable def apolarPairingHom {σ : Type*} (K : Type*) [Field K] (k : ℕ) :
    MvPolynomial.homogeneousSubmodule σ K k →ₗ[K]
      Module.Dual K (MvPolynomial.homogeneousSubmodule σ K k) where
  toFun Θ :=
    { toFun := fun h => (diffAction Θ.1 h.1).coeff 0
      map_add' := fun h₁ h₂ => by rw [Submodule.coe_add, diffAction_add_right, coeff_add']
      map_smul' := fun c h => by
        rw [SetLike.val_smul, diffAction_smul_right, MvPolynomial.coeff_smul, smul_eq_mul,
          RingHom.id_apply, smul_eq_mul] }
  map_add' Θ₁ Θ₂ := by
    ext h
    change (diffAction (Θ₁.1 + Θ₂.1) h.1).coeff 0 =
      (diffAction Θ₁.1 h.1).coeff 0 + (diffAction Θ₂.1 h.1).coeff 0
    rw [diffAction_add_left, coeff_add']
  map_smul' c Θ := by
    ext h
    change (diffAction (c • Θ.1) h.1).coeff 0 = c * (diffAction Θ.1 h.1).coeff 0
    rw [diffAction_smul_left, MvPolynomial.coeff_smul, smul_eq_mul]

/-- Value of `apolarPairingHom` on monomials of degree `k`: diagonal with entries `monoFact α`. -/
theorem apolarPairingHom_monomial {σ : Type*} [DecidableEq σ] (K : Type*) [Field K] {k : ℕ}
    {α β : σ →₀ ℕ} (hα : α.degree = k) (hβ : β.degree = k) :
    apolarPairingHom (σ := σ) K k
      ⟨MvPolynomial.monomial α 1, by rw [← hα]; exact isHomogeneous_monomial_degree α (1 : K)⟩
      ⟨MvPolynomial.monomial β 1, by rw [← hβ]; exact isHomogeneous_monomial_degree β (1 : K)⟩ =
      if α = β then (monoFact α : K) else 0 := by
  change (diffAction (MvPolynomial.monomial α 1) (MvPolynomial.monomial β 1)).coeff 0 = _
  rw [coeff_diffAction_monomial, add_zero, one_mul, MvPolynomial.coeff_monomial]
  rcases eq_or_ne α β with rfl | hne
  · have hm := descFactProd_mul_monoFact α 0
    rw [monoFact_zero, mul_one, add_zero] at hm
    rw [ite_pos' rfl, ite_pos' rfl, one_mul, hm]
  · rw [ite_neg' hne.symm, ite_neg' hne, zero_mul]

/-- Over `[Field K] [CharZero K]`, `apolarPairingHom K k` is bijective (perfect pairing on `S_k`). -/
theorem apolarPairingHom_bijective {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    Function.Bijective (apolarPairingHom (σ := σ) K k) := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K k) :=
    finite_homogeneousSubmodule σ K k
  have hinj : Function.Injective (apolarPairingHom (σ := σ) K k) := by
    rw [injective_iff_map_eq_zero]
    intro Θ hΘ
    apply Subtype.ext
    change Θ.1 = 0
    ext α
    rw [coeff_zero']
    by_cases hα : α.degree = k
    · have h0 := LinearMap.congr_fun hΘ
        ⟨MvPolynomial.monomial α 1, by rw [← hα]; exact isHomogeneous_monomial_degree α (1 : K)⟩
      change (diffAction Θ.1 (MvPolynomial.monomial α 1)).coeff 0 = 0 at h0
      rw [coeff_diffAction] at h0
      have hterm : ∑ γ ∈ Θ.1.support,
            Θ.1.coeff γ * (MvPolynomial.monomial α (1 : K)).coeff (γ + 0) *
              (descFactProd γ 0 : K) =
          Θ.1.coeff α * (monoFact α : K) := by
        by_cases hmem : α ∈ Θ.1.support
        · rw [Finset.sum_eq_single α]
          · have hm := descFactProd_mul_monoFact α 0
            rw [monoFact_zero, mul_one, add_zero] at hm
            rw [add_zero, MvPolynomial.coeff_monomial, ite_pos' rfl, mul_one, hm]
          · intro γ _ hne
            rw [add_zero, MvPolynomial.coeff_monomial, ite_neg' hne.symm, mul_zero, zero_mul]
          · intro h'; exact absurd hmem h'
        · rw [Finset.sum_eq_zero]
          · simp [MvPolynomial.notMem_support_iff.mp hmem]
          · intro γ hγ
            rw [add_zero, MvPolynomial.coeff_monomial,
              ite_neg' (show α ≠ γ from fun heq => hmem (heq ▸ hγ)), mul_zero, zero_mul]
      rw [hterm] at h0
      have hne : (monoFact α : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (monoFact_pos α))
      exact (mul_eq_zero.mp h0).resolve_right hne
    · by_contra hne
      have hhom := (MvPolynomial.mem_homogeneousSubmodule k Θ.1).mp Θ.2 hne
      exact hα ((weight_one_eq_degree α).symm.trans hhom)
  have hdim : Module.finrank K (MvPolynomial.homogeneousSubmodule σ K k) =
      Module.finrank K (Module.Dual K (MvPolynomial.homogeneousSubmodule σ K k)) :=
    (Subspace.dual_finrank_eq (K := K)).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Nondegeneracy on the right: in characteristic zero, a degree-`k` form `p` satisfying
`(diffAction Ψ p).coeff 0 = 0` for all `Ψ ∈ S_k` must be `0`. -/
theorem eq_zero_of_forall_apolarPairing_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {k : ℕ} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous k)
    (hzero : ∀ Ψ : MvPolynomial σ K, Ψ.IsHomogeneous k → (diffAction Ψ p).coeff 0 = 0) :
    p = 0 := by
  ext α
  rw [coeff_zero']
  by_cases hα : α.degree = k
  · have h0 := hzero (MvPolynomial.monomial α 1)
      (by rw [← hα]; exact isHomogeneous_monomial_degree α (1 : K))
    rw [coeff_diffAction_monomial, add_zero, one_mul] at h0
    have hm := descFactProd_mul_monoFact α 0
    rw [monoFact_zero, mul_one, add_zero] at hm
    rw [hm] at h0
    have hne : (monoFact α : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (monoFact_pos α))
    exact (mul_eq_zero.mp h0).resolve_right hne
  · by_contra hne
    exact hα ((weight_one_eq_degree α).symm.trans (hp hne))

/-- **Exact Degree-`k` Apolar Duality Theorem (`homogQuot_diffApolarIdeal_equiv_dual`):**
Over `[Field K] [CharZero K]`, for any homogeneous linear series `W ≤ S_d` and any `k : ℕ`,
`(S / W^⊥)_k ≃ₗ[K] Module.Dual K (Diff(W)_k)`. -/
noncomputable def homogQuot_diffApolarIdeal_equiv_dual {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {d : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) (k : ℕ) :
    homogQuot K (diffApolarIdeal W) k ≃ₗ[K] Module.Dual K (diffDegSpace K W k) := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K k) :=
    finite_homogeneousSubmodule σ K k
  let ι : diffDegSpace K W k →ₗ[K] MvPolynomial.homogeneousSubmodule σ K k :=
    { toFun := fun x => ⟨x.1, x.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := fun _ _ h =>
    Subtype.ext (congrArg (fun z : MvPolynomial.homogeneousSubmodule σ K k => (z : MvPolynomial σ K)) h)
  let res : Module.Dual K (MvPolynomial.homogeneousSubmodule σ K k) →ₗ[K]
      Module.Dual K (diffDegSpace K W k) := ι.dualMap
  have hres_surj : Function.Surjective res := LinearMap.dualMap_surjective_iff.mpr hι_inj
  let Φ : MvPolynomial.homogeneousSubmodule σ K k →ₗ[K] Module.Dual K (diffDegSpace K W k) :=
    res.comp (apolarPairingHom (σ := σ) K k)
  have hΦ_surj : Function.Surjective Φ :=
    hres_surj.comp (apolarPairingHom_bijective (σ := σ) K k).2
  have hker : LinearMap.ker Φ = homogIdealPart K (diffApolarIdeal W) k := by
    ext Θ
    simp only [LinearMap.mem_ker, homogIdealPart, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem, mem_diffApolarIdeal]
    constructor
    · intro hΘ f hf
      have hfhom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).mp (hW hf)
      have hΘhom : Θ.1.IsHomogeneous k := (MvPolynomial.mem_homogeneousSubmodule k Θ.1).mp Θ.2
      by_cases hkd : k ≤ d
      · refine eq_zero_of_forall_apolarPairing_eq_zero K
          (diffAction_isHomogeneous hΘhom hfhom hkd) fun Ψ hΨ => ?_
        have hmem : diffAction Ψ f ∈ diffDegSpace K W k :=
          ⟨diffAction_mem_diffSpaceTotal K hf Ψ,
            by
              have hhom := diffAction_isHomogeneous hΨ hfhom (by omega)
              rwa [show d - (d - k) = k by omega] at hhom⟩
        have h0 := LinearMap.congr_fun hΘ ⟨diffAction Ψ f, hmem⟩
        change (diffAction Θ.1 (diffAction Ψ f)).coeff 0 = 0 at h0
        rw [← diffAction_mul, mul_comm, diffAction_mul] at h0
        exact h0
      · exact diffAction_eq_zero_of_lt hΘhom hfhom (by omega)
    · intro hΘ
      ext ⟨p, hp1, hp2⟩
      change (diffAction Θ.1 p).coeff 0 = 0
      have hle : diffSpaceTotal K W ≤
          { carrier := { q | diffAction Θ.1 q = 0 }
            add_mem' := fun {a b} ha hb => by
              change diffAction Θ.1 (a + b) = 0
              rw [diffAction_add_right, ha, hb, add_zero]
            zero_mem' := diffAction_zero_right Θ.1
            smul_mem' := fun c {a} ha => by
              change diffAction Θ.1 (c • a) = 0
              rw [diffAction_smul_right, ha, smul_zero] :
              Submodule K (MvPolynomial σ K) } := by
        refine iSup_le fun g => ?_
        rintro _ ⟨f, hf, rfl⟩
        change diffAction Θ.1 (diffAction g f) = 0
        rw [← diffAction_mul, mul_comm, diffAction_mul, hΘ f hf, diffAction_zero_right]
      rw [hle hp1, coeff_zero']
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)

/-- **Degree-`k` Apolar Dimension Identity:**
Over `[Field K] [CharZero K]`, for any `W ≤ S_d`, `dim (S / W^⊥)_k = dim Diff(W)_k`. -/
theorem finrank_homogQuot_diffApolarIdeal {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {d : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) (k : ℕ) :
    Module.finrank K (homogQuot K (diffApolarIdeal W) k) =
      Module.finrank K (diffDegSpace K W k) := by
  have : Module.Finite K (diffDegSpace K W k) := finite_diffDegSpace K W k
  rw [(homogQuot_diffApolarIdeal_equiv_dual K hW k).finrank_eq, Subspace.dual_finrank_eq]

/-- Total dimension of a homogeneous quotient `S / I` containing all degrees `> d` equals the sum
of its graded dimensions `∑ k ≤ d, dim (S / I)_k`. -/
theorem finrank_quotient_of_homogIdeal {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] {d : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hI : IsHomogIdeal I)
    (hvanish : ∀ k, d < k → MvPolynomial.homogeneousSubmodule σ K k ≤ I.restrictScalars K) :
    Module.Finite K (MvPolynomial σ K ⧸ I) ∧
      Module.finrank K (MvPolynomial σ K ⧸ I) =
        ∑ k ∈ Finset.range (d + 1), Module.finrank K (homogQuot K I k) := by
  classical
  let raw : MvPolynomial σ K →ₗ[K] (k : Fin (d + 1)) → homogQuot K I k.1 :=
    LinearMap.pi fun k : Fin (d + 1) =>
      (homogIdealPart K I k.1).mkQ.comp
        ({ toFun := fun f => ⟨MvPolynomial.homogeneousComponent k.1 f,
            MvPolynomial.homogeneousComponent_isHomogeneous k.1 f⟩
           map_add' := fun f g => Subtype.ext (map_add _ f g)
           map_smul' := fun c f => Subtype.ext (map_smul _ c f) } :
          MvPolynomial σ K →ₗ[K] MvPolynomial.homogeneousSubmodule σ K k.1)
  have hraw_ker : ∀ f ∈ I, raw f = 0 := by
    intro f hf
    funext k
    change Submodule.Quotient.mk (p := homogIdealPart K I k.1) _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hI f hf k.1
  let Ψ : (MvPolynomial σ K ⧸ I) →ₗ[K] (k : Fin (d + 1)) → homogQuot K I k.1 :=
    { toFun := Quotient.lift raw (fun a b hab => by
        have hsub : a - b ∈ I := (Submodule.quotientRel_def I).mp hab
        have h0 : raw a - raw b = 0 := by rw [← map_sub raw a b]; exact hraw_ker (a - b) hsub
        exact sub_eq_zero.mp h0)
      map_add' := fun x y => Quotient.inductionOn₂' x y (fun a b => map_add raw a b)
      map_smul' := fun c x => Quotient.inductionOn' x (fun a => by
        change raw (c • a) = c • raw a
        exact map_smul raw c a) }
  have hΨ_bij : Function.Bijective Ψ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [← MvPolynomial.sum_homogeneousComponent f]
      refine Ideal.sum_mem I fun k _ => ?_
      by_cases hkd : k ≤ d
      · have hk := congrFun hx ⟨k, by omega⟩
        change Submodule.Quotient.mk (p := homogIdealPart K I k) _ = 0 at hk
        rw [Submodule.Quotient.mk_eq_zero] at hk
        exact hk
      · exact hvanish k (by omega) (MvPolynomial.homogeneousComponent_isHomogeneous k f)
    · intro y
      choose reps hreps using fun k : Fin (d + 1) => Submodule.mkQ_surjective _ (y k)
      let f : MvPolynomial σ K := ∑ k : Fin (d + 1), (reps k).1
      refine ⟨Ideal.Quotient.mk I f, ?_⟩
      funext k
      have hcomp : MvPolynomial.homogeneousComponent k.1 f = (reps k).1 := by
        rw [map_sum, Finset.sum_eq_single k]
        · rw [MvPolynomial.homogeneousComponent_of_mem
            ((MvPolynomial.mem_homogeneousSubmodule k.1 (reps k).1).mp (reps k).2), ite_pos' rfl]
        · intro j _ hj
          have hne : j.1 ≠ k.1 := fun h => hj (Fin.ext h)
          ext γ
          rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero']
          split_ifs with hγ
          · by_contra h0
            have hdeg : γ.degree = j.1 := (weight_one_eq_degree γ).symm.trans
              ((MvPolynomial.mem_homogeneousSubmodule j.1 (reps j).1).mp (reps j).2 h0)
            exact hne (hdeg.symm.trans hγ)
          · rfl
        · intro h; exact absurd (Finset.mem_univ k) h
      change Submodule.Quotient.mk (p := homogIdealPart K I k.1)
        ⟨MvPolynomial.homogeneousComponent k.1 f, _⟩ = y k
      have hsub : (⟨MvPolynomial.homogeneousComponent k.1 f,
          MvPolynomial.homogeneousComponent_isHomogeneous k.1 f⟩ :
            MvPolynomial.homogeneousSubmodule σ K k.1) = reps k := Subtype.ext hcomp
      rw [hsub]
      exact hreps k
  let e : (MvPolynomial σ K ⧸ I) ≃ₗ[K] (k : Fin (d + 1)) → homogQuot K I k.1 :=
    LinearEquiv.ofBijective Ψ hΨ_bij
  have : ∀ k : Fin (d + 1), Module.Free K (homogQuot K I k.1) := fun _ =>
    Module.Free.of_divisionRing K _
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  exact Fin.sum_univ_eq_sum_range (fun k => Module.finrank K (homogQuot K I k)) (d + 1)

/-- **Apolar Algebra Total Length Identity (`finrank_quotient_diffApolarIdeal`):**
Over `[Field K] [CharZero K]`, for every linear series `W ≤ S_d`,
`dim_K (S / W^⊥) = dim_K Diff(W) = ∑ k ≤ d, dim_K Diff(W)_k`. -/
theorem finrank_quotient_diffApolarIdeal {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {d : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    Module.Finite K (MvPolynomial σ K ⧸ diffApolarIdeal W) ∧
      Module.finrank K (MvPolynomial σ K ⧸ diffApolarIdeal W) =
        Module.finrank K (diffSpaceTotal K W) := by
  have h1 := finrank_quotient_of_homogIdeal K (diffApolarIdeal_isHomogIdeal hW)
    (fun k hk f hf => mem_diffApolarIdeal_of_lt hW
      ((MvPolynomial.mem_homogeneousSubmodule k f).mp hf) hk)
  refine ⟨h1.1, ?_⟩
  rw [h1.2, (finrank_diffSpaceTotal K hW).2]
  refine Finset.sum_congr rfl fun k _ => finrank_homogQuot_diffApolarIdeal K hW k

/-! ## Section 3: Graded Colon-Ideal Exact Sequence (`Lemmas 2.3–2.5`) and Telescoping -/

/-- Colon ideal `(I : Θ) = {f | f * Θ ∈ I}` for an ideal `I` and element `Θ`. -/
noncomputable def colonIdeal {σ R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial σ R)) (Θ : MvPolynomial σ R) : Ideal (MvPolynomial σ R) :=
  I.colon (Ideal.span {Θ})

/-- Membership characterization for `colonIdeal I Θ`. -/
@[simp] theorem mem_colonIdeal {σ R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial σ R)} {Θ f : MvPolynomial σ R} :
    f ∈ colonIdeal I Θ ↔ f * Θ ∈ I :=
  Ideal.mem_colon_span_singleton

/-- `colonIdeal I Θ` is homogeneous whenever `I` is homogeneous and `Θ` is homogeneous of degree `e`. -/
theorem colonIdeal_isHomogIdeal {σ K : Type*} [Field K] {e : ℕ}
    {I : Ideal (MvPolynomial σ K)} (hI : IsHomogIdeal I)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e) :
    IsHomogIdeal (colonIdeal I Θ) := by
  classical
  intro f hf k
  rw [mem_colonIdeal] at hf ⊢
  have hmul : MvPolynomial.homogeneousComponent (k + e) (f * Θ) =
      MvPolynomial.homogeneousComponent k f * Θ := by
    ext γ
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hγ : γ.degree = k + e
    · rw [ite_pos' hγ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hΘ2 : Θ.coeff p.2 = 0
      · simp [hΘ2]
      · have hp2 : p.2.degree = e := (weight_one_eq_degree p.2).symm.trans (hΘ hΘ2)
        have hp1 : p.1.degree = k := by
          have := finsupp_degree_add p.1 p.2; rw [hp] at this; omega
        rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hp1]
    · rw [ite_neg' hγ]
      symm
      by_contra hne
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k f).mul hΘ hne
      exact hγ ((weight_one_eq_degree γ).symm.trans hhom)
  rw [← hmul]
  exact hI (f * Θ) hf (k + e)

/-- `I ⊔ Ideal.span {Θ}` is homogeneous whenever `I` is homogeneous and `Θ` is homogeneous of degree `e`. -/
theorem sup_span_isHomogIdeal {σ K : Type*} [Field K] {e : ℕ}
    {I : Ideal (MvPolynomial σ K)} (hI : IsHomogIdeal I)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e) :
    IsHomogIdeal (I ⊔ Ideal.span {Θ}) := by
  classical
  intro f hf k
  rw [Submodule.mem_sup] at hf
  rcases hf with ⟨a, ha, b, hb, rfl⟩
  rw [Ideal.mem_span_singleton] at hb
  rcases hb with ⟨q, rfl⟩
  rw [map_add]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (hI a ha k)) (Ideal.mem_sup_right ?_)
  by_cases hke : e ≤ k
  · have hmul : MvPolynomial.homogeneousComponent k (Θ * q) =
        Θ * MvPolynomial.homogeneousComponent (k - e) q := by
      ext γ
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hγ : γ.degree = k
      · rw [ite_pos' hγ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hΘ1 : Θ.coeff p.1 = 0
        · simp [hΘ1]
        · have hp1 : p.1.degree = e := (weight_one_eq_degree p.1).symm.trans (hΘ hΘ1)
          have hp2 : p.2.degree = k - e := by
            have := finsupp_degree_add p.1 p.2; rw [hp] at this; omega
          rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hp2]
      · rw [ite_neg' hγ]
        symm
        by_contra hne
        have hhom := hΘ.mul (MvPolynomial.homogeneousComponent_isHomogeneous (k - e) q) hne
        have hdeg : γ.degree = e + (k - e) := (weight_one_eq_degree γ).symm.trans hhom
        omega
    rw [hmul]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  · have h0 : MvPolynomial.homogeneousComponent k (Θ * q) = 0 := by
      ext γ
      rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero']
      split_ifs with hγ
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_cases hΘ1 : Θ.coeff p.1 = 0
        · simp [hΘ1]
        · exfalso
          have hp1 : p.1.degree = e := (weight_one_eq_degree p.1).symm.trans (hΘ hΘ1)
          have := finsupp_degree_add p.1 p.2
          rw [hp] at this
          omega
      · rfl
    rw [h0]
    exact Ideal.zero_mem _

/-- Degree-`t` multiplication map `(S / (I : Θ))_{t - e} →ₗ[K] (S / I)_t` induced by `f ↦ f * Θ`. -/
noncomputable def colonMulMap {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) {e t : ℕ} (het : e ≤ t)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e) :
    homogQuot K (colonIdeal I Θ) (t - e) →ₗ[K] homogQuot K I t :=
  Submodule.liftQ (homogIdealPart K (colonIdeal I Θ) (t - e))
    ((homogIdealPart K I t).mkQ.comp
      ({ toFun := fun f => ⟨f.1 * Θ, by
          have hhom := ((MvPolynomial.mem_homogeneousSubmodule (t - e) f.1).mp f.2).mul hΘ
          rwa [Nat.sub_add_cancel het] at hhom⟩
         map_add' := fun f g => Subtype.ext (add_mul f.1 g.1 Θ)
         map_smul' := fun c f => Subtype.ext (by
          change (c • f.1) * Θ = c • (f.1 * Θ)
          exact smul_mul_assoc c f.1 Θ) } :
        MvPolynomial.homogeneousSubmodule σ K (t - e) →ₗ[K]
          MvPolynomial.homogeneousSubmodule σ K t))
    (by
      intro f hf
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p := homogIdealPart K I t) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact mem_colonIdeal.mp hf)

/-- Canonical degree-`t` quotient projection `(S / I)_t →ₗ[K] (S / (I + (Θ)))_t`. -/
noncomputable def addSpanProjMap {σ : Type*} (K : Type*) [Field K]
    (I : Ideal (MvPolynomial σ K)) (Θ : MvPolynomial σ K) (t : ℕ) :
    homogQuot K I t →ₗ[K] homogQuot K (I ⊔ Ideal.span {Θ}) t :=
  Submodule.mapQ (homogIdealPart K I t) (homogIdealPart K (I ⊔ Ideal.span {Θ}) t)
    LinearMap.id (fun _ hf => Ideal.mem_sup_left hf)

/-- **Lemma 2.3 (Graded Colon-Ideal Short Exact Sequence, `lemma2_3_graded_colon_ses`):**
For every homogeneous ideal `I` and homogeneous `Θ ∈ S_e`:
1. If `e ≤ t`, `0 → (S / (I : Θ))_{t - e} --Θ--> (S / I)_t → (S / (I + (Θ)))_t → 0` is exact,
   giving `finrank (S / (I + (Θ)))_t + finrank (S / (I : Θ))_{t - e} = finrank (S / I)_t`.
2. If `t < e`, `(S / I)_t → (S / (I + (Θ)))_t` is bijective,
   giving `finrank (S / (I + (Θ)))_t = finrank (S / I)_t`. -/
theorem lemma2_3_graded_colon_ses {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsHomogIdeal I)
    {e : ℕ} {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e) (t : ℕ) :
    (∀ het : e ≤ t,
      Function.Injective (colonMulMap K I het hΘ) ∧
      Function.Surjective (addSpanProjMap K I Θ t) ∧
      LinearMap.range (colonMulMap K I het hΘ) = LinearMap.ker (addSpanProjMap K I Θ t) ∧
      Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) +
        Module.finrank K (homogQuot K (colonIdeal I Θ) (t - e)) =
          Module.finrank K (homogQuot K I t)) ∧
    (t < e →
      Function.Bijective (addSpanProjMap K I Θ t) ∧
      Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) =
        Module.finrank K (homogQuot K I t)) := by
  have hsurj : Function.Surjective (addSpanProjMap K I Θ t) := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  constructor
  · intro het
    have hinj : Function.Injective (colonMulMap K I het hΘ) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [colonMulMap, Submodule.mkQ_apply, Submodule.liftQ_apply] at hx
      have hx' : Submodule.Quotient.mk (p := homogIdealPart K I t)
          ⟨f.1 * Θ, by
            have hhom := ((MvPolynomial.mem_homogeneousSubmodule (t - e) f.1).mp f.2).mul hΘ
            rwa [Nat.sub_add_cancel het] at hhom⟩ = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero] at hx'
      change Submodule.Quotient.mk (p := homogIdealPart K (colonIdeal I Θ) (t - e)) f = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact mem_colonIdeal.mpr hx'
    have hexact : LinearMap.range (colonMulMap K I het hΘ) =
        LinearMap.ker (addSpanProjMap K I Θ t) := by
      ext y
      obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
        rw [colonMulMap, Submodule.mkQ_apply, Submodule.liftQ_apply] at hx
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (p := homogIdealPart K (I ⊔ Ideal.span {Θ}) t) g = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hx' : Submodule.Quotient.mk (p := homogIdealPart K I t)
            ⟨f.1 * Θ, by
              have hhom := ((MvPolynomial.mem_homogeneousSubmodule (t - e) f.1).mp f.2).mul hΘ
              rwa [Nat.sub_add_cancel het] at hhom⟩ =
            Submodule.Quotient.mk (p := homogIdealPart K I t) g := hx
        rw [Submodule.Quotient.eq] at hx'
        have hsub : f.1 * Θ - g.1 ∈ I := hx'
        have hg : g.1 = f.1 * Θ - (f.1 * Θ - g.1) := by ring
        change g.1 ∈ I ⊔ Ideal.span {Θ}
        rw [hg]
        exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨f.1, mul_comm f.1 Θ⟩))
          (Ideal.mem_sup_left hsub)
      · intro hmem
        rw [LinearMap.mem_ker] at hmem
        change Submodule.Quotient.mk (p := homogIdealPart K (I ⊔ Ideal.span {Θ}) t) g = 0 at hmem
        rw [Submodule.Quotient.mk_eq_zero] at hmem
        have hmem' : g.1 ∈ I ⊔ Ideal.span {Θ} := hmem
        rw [Submodule.mem_sup] at hmem'
        rcases hmem' with ⟨a, ha, b, hb, hab⟩
        rw [Ideal.mem_span_singleton] at hb
        rcases hb with ⟨q, rfl⟩
        have hcomp : MvPolynomial.homogeneousComponent t g.1 = g.1 := by
          rw [MvPolynomial.homogeneousComponent_of_mem
            ((MvPolynomial.mem_homogeneousSubmodule t g.1).mp g.2), ite_pos' rfl]
        have hmul : MvPolynomial.homogeneousComponent t (Θ * q) =
            MvPolynomial.homogeneousComponent (t - e) q * Θ := by
          ext γ
          rw [MvPolynomial.coeff_homogeneousComponent]
          by_cases hγ : γ.degree = t
          · rw [ite_pos' hγ, mul_comm, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_antidiagonal] at hp
            by_cases hΘ2 : Θ.coeff p.2 = 0
            · simp [hΘ2]
            · have hp2 : p.2.degree = e := (weight_one_eq_degree p.2).symm.trans (hΘ hΘ2)
              have hp1 : p.1.degree = t - e := by
                have := finsupp_degree_add p.1 p.2; rw [hp] at this; omega
              rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hp1]
          · rw [ite_neg' hγ]
            symm
            by_contra hne
            have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous (t - e) q).mul hΘ hne
            have hdeg : γ.degree = t - e + e := (weight_one_eq_degree γ).symm.trans hhom
            omega
        let q' : MvPolynomial.homogeneousSubmodule σ K (t - e) :=
          ⟨MvPolynomial.homogeneousComponent (t - e) q,
            MvPolynomial.homogeneousComponent_isHomogeneous (t - e) q⟩
        refine ⟨Submodule.Quotient.mk q', ?_⟩
        change Submodule.Quotient.mk (p := homogIdealPart K I t) _ =
          Submodule.Quotient.mk (p := homogIdealPart K I t) g
        rw [Submodule.Quotient.eq]
        change q'.1 * Θ - g.1 ∈ I
        have heq : q'.1 * Θ - g.1 = -MvPolynomial.homogeneousComponent t a := by
          have h1 := congrArg (MvPolynomial.homogeneousComponent t) hab
          rw [map_add, hcomp, hmul] at h1
          have : q'.1 * Θ - g.1 = -(MvPolynomial.homogeneousComponent t a) := by
            rw [← h1]; ring
          exact this
        rw [heq]
        exact I.neg_mem (hI a ha t)
    have hdim : Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) +
        Module.finrank K (homogQuot K (colonIdeal I Θ) (t - e)) =
          Module.finrank K (homogQuot K I t) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (addSpanProjMap K I Θ t)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hexact,
        LinearMap.finrank_range_of_inj hinj] at hrn
      exact hrn
    exact ⟨hinj, hsurj, hexact, hdim⟩
  · intro hte
    have hinj : Function.Injective (addSpanProjMap K I Θ t) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
      change Submodule.Quotient.mk (p := homogIdealPart K (I ⊔ Ideal.span {Θ}) t) g = 0 at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy
      change Submodule.Quotient.mk (p := homogIdealPart K I t) g = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hy' : g.1 ∈ I ⊔ Ideal.span {Θ} := hy
      rw [Submodule.mem_sup] at hy'
      rcases hy' with ⟨a, ha, b, hb, hab⟩
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨q, rfl⟩
      have hcomp : MvPolynomial.homogeneousComponent t g.1 = g.1 := by
        rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule t g.1).mp g.2), ite_pos' rfl]
      have h0 : MvPolynomial.homogeneousComponent t (Θ * q) = 0 := by
        ext γ
        rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero']
        split_ifs with hγ
        · rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          by_cases hΘ1 : Θ.coeff p.1 = 0
          · simp [hΘ1]
          · exfalso
            have hp1 : p.1.degree = e := (weight_one_eq_degree p.1).symm.trans (hΘ hΘ1)
            have := finsupp_degree_add p.1 p.2; rw [hp] at this; omega
        · rfl
      have h1 := congrArg (MvPolynomial.homogeneousComponent t) hab
      rw [map_add, hcomp, h0, add_zero] at h1
      change g.1 ∈ I
      rw [← h1]
      exact hI a ha t
    exact ⟨⟨hinj, hsurj⟩, (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq.symm⟩

/-- Differentiated linear series `Θ W = { diffAction Θ f | f ∈ W }`. -/
noncomputable def diffImage {σ : Type*} (K : Type*) [Field K]
    (Θ : MvPolynomial σ K) (W : Submodule K (MvPolynomial σ K)) :
    Submodule K (MvPolynomial σ K) :=
  W.map (diffActionLinear Θ)

/-- If `W ≤ S_d` and `Θ ∈ S_e` with `e ≤ d`, then `diffImage K Θ W ≤ S_{d - e}`. -/
theorem diffImage_le_homogeneousSubmodule {σ : Type*} (K : Type*) [Field K] {d e : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e) (hed : e ≤ d) :
    diffImage K Θ W ≤ MvPolynomial.homogeneousSubmodule σ K (d - e) := by
  rintro _ ⟨f, hf, rfl⟩
  exact diffAction_isHomogeneous hΘ ((MvPolynomial.mem_homogeneousSubmodule d f).mp (hW hf)) hed

/-- **Lemma 2.4 (`lemma2_4_apolarIdeal_diffImage`):**
For any linear series `W` and operator `Θ`, `(Θ W)^⊥ = (W^⊥ : Θ)`. -/
theorem lemma2_4_apolarIdeal_diffImage {σ : Type*} (K : Type*) [Field K]
    (W : Submodule K (MvPolynomial σ K)) (Θ : MvPolynomial σ K) :
    diffApolarIdeal (diffImage K Θ W) = colonIdeal (diffApolarIdeal W) Θ := by
  ext Ψ
  simp only [mem_diffApolarIdeal, mem_colonIdeal, diffImage, Submodule.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h f hf
    rw [diffAction_mul]
    exact h f hf
  · intro h f hf
    change diffAction Ψ (diffAction Θ f) = 0
    rw [← diffAction_mul]
    exact h f hf

/-- **Lemma 2.5 (`lemma2_5_apolar_length_sub`):**
Over `[Field K] [CharZero K]`, for any `W ≤ S_d` and homogeneous `Θ ∈ S_e` (`e ≤ d`),
`dim_K (S / (W^⊥ + (Θ))) + dim_K Diff(Θ W) = dim_K Diff(W)`. -/
theorem lemma2_5_apolar_length_sub {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {d e : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e) (hed : e ≤ d) :
    Module.Finite K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {Θ})) ∧
      Module.finrank K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {Θ})) +
        Module.finrank K (diffSpaceTotal K (diffImage K Θ W)) =
          Module.finrank K (diffSpaceTotal K W) := by
  have hI : IsHomogIdeal (diffApolarIdeal W) := diffApolarIdeal_isHomogIdeal hW
  have hsup : IsHomogIdeal (diffApolarIdeal W ⊔ Ideal.span {Θ}) := sup_span_isHomogIdeal hI hΘ
  have hvan : ∀ k, d < k →
      MvPolynomial.homogeneousSubmodule σ K k ≤
        (diffApolarIdeal W ⊔ Ideal.span {Θ}).restrictScalars K := fun k hk f hf =>
    Ideal.mem_sup_left (mem_diffApolarIdeal_of_lt hW
      ((MvPolynomial.mem_homogeneousSubmodule k f).mp hf) hk)
  have hquot := finrank_quotient_of_homogIdeal K hsup hvan
  refine ⟨hquot.1, ?_⟩
  rw [hquot.2, (finrank_diffSpaceTotal K hW).2,
    (finrank_diffSpaceTotal K (diffImage_le_homogeneousSubmodule K hW hΘ hed)).2]
  have hsplit : ∑ k ∈ Finset.range (d + 1), Module.finrank K (diffDegSpace K W k) =
      ∑ k ∈ Finset.range e, Module.finrank K (diffDegSpace K W k) +
        ∑ j ∈ Finset.range (d - e + 1), Module.finrank K (diffDegSpace K W (e + j)) := by
    have hd1 : d + 1 = e + (d - e + 1) := by omega
    rw [hd1, Finset.sum_range_add]
  have hsplitQ : ∑ k ∈ Finset.range (d + 1),
        Module.finrank K (homogQuot K (diffApolarIdeal W ⊔ Ideal.span {Θ}) k) =
      ∑ k ∈ Finset.range e,
        Module.finrank K (homogQuot K (diffApolarIdeal W ⊔ Ideal.span {Θ}) k) +
        ∑ j ∈ Finset.range (d - e + 1),
          Module.finrank K (homogQuot K (diffApolarIdeal W ⊔ Ideal.span {Θ}) (e + j)) := by
    have hd1 : d + 1 = e + (d - e + 1) := by omega
    rw [hd1, Finset.sum_range_add]
  rw [hsplit, hsplitQ, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hke : k < e := Finset.mem_range.mp hk
    rw [((lemma2_3_graded_colon_ses K hI hΘ k).2 hke).2,
      finrank_homogQuot_diffApolarIdeal K hW k]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have het : e ≤ e + j := Nat.le_add_right e j
    have hdim := ((lemma2_3_graded_colon_ses K hI hΘ (e + j)).1 het).2.2.2
    rw [Nat.add_sub_cancel_left, ← lemma2_4_apolarIdeal_diffImage K W Θ,
      finrank_homogQuot_diffApolarIdeal K (diffImage_le_homogeneousSubmodule K hW hΘ hed) j,
      finrank_homogQuot_diffApolarIdeal K hW (e + j)] at hdim
    exact hdim

/-- Subtraction form of Lemma 2.5 (`finrank (S/(W^⊥ + (Θ))) = dim Diff(W) - dim Diff(Θ W)`). -/
theorem lemma2_5_apolar_length_eq_sub {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {d e : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e) (hed : e ≤ d) :
    Module.finrank K (MvPolynomial σ K ⧸ (diffApolarIdeal W ⊔ Ideal.span {Θ})) =
      Module.finrank K (diffSpaceTotal K W) -
        Module.finrank K (diffSpaceTotal K (diffImage K Θ W)) := by
  have h := (lemma2_5_apolar_length_sub K hW hΘ hed).2
  omega

/-- Predicate asserting that `η` is a non-zerodivisor on the quotient ring `S / I`, equivalently
`(I : η) = I`. -/
def IsNonZeroDivisorOnQuot {σ R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial σ R)) (η : MvPolynomial σ R) : Prop :=
  ∀ f : MvPolynomial σ R, f * η ∈ I → f ∈ I

/-- `IsNonZeroDivisorOnQuot I η` is equivalent to `colonIdeal I η = I`. -/
theorem isNonZeroDivisorOnQuot_iff_colonIdeal {σ R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial σ R)} {η : MvPolynomial σ R} :
    IsNonZeroDivisorOnQuot I η ↔ colonIdeal I η = I := by
  constructor
  · intro h
    refine le_antisymm (fun f hf => h f (mem_colonIdeal.mp hf))
      (fun f hf => mem_colonIdeal.mpr (I.mul_mem_right η hf))
  · intro h f hf
    rw [← h]
    exact mem_colonIdeal.mpr hf

/-- **Telescoping Degree-`e` Quotient-Length Lemma (`telescoping_deg_e_sum_eq`):**
If `I` is homogeneous and `Θ ∈ S_e` (`1 ≤ e`) is a non-zerodivisor on `S / I`, then for every `N`,
`∑ t ≤ N, dim (S / (I + (Θ)))_t = ∑ j ∈ [N + 1 - e, N], dim (S / I)_j`. -/
theorem telescoping_deg_e_le {σ : Type*} [Fintype σ] [DecidableEq σ] (K : Type*) [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsHomogIdeal I)
    {e : ℕ} {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous e)
    (hnzd : IsNonZeroDivisorOnQuot I Θ) {r : ℕ}
    (hbound : ∀ t : ℕ, Module.finrank K (homogQuot K I t) ≤ r) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) ≤
      e * r := by
  have hcol : colonIdeal I Θ = I := isNonZeroDivisorOnQuot_iff_colonIdeal.mp hnzd
  have hstep : ∀ t : ℕ,
      Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) +
        (if e ≤ t then Module.finrank K (homogQuot K I (t - e)) else 0) =
          Module.finrank K (homogQuot K I t) := by
    intro t
    split_ifs with het
    · have hdim := ((lemma2_3_graded_colon_ses K hI hΘ t).1 het).2.2.2
      rwa [hcol] at hdim
    · rw [add_zero]
      exact ((lemma2_3_graded_colon_ses K hI hΘ t).2 (by omega)).2
  by_cases hNe : N + 1 ≤ e
  · have hsum : ∑ t ∈ Finset.range (N + 1),
        Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) =
        ∑ t ∈ Finset.range (N + 1), Module.finrank K (homogQuot K I t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < e := lt_of_lt_of_le (Finset.mem_range.mp ht) hNe
      have hs := hstep t
      rw [ite_neg' (by omega), add_zero] at hs
      exact hs
    rw [hsum]
    calc
      ∑ t ∈ Finset.range (N + 1), Module.finrank K (homogQuot K I t)
          ≤ ∑ _t ∈ Finset.range (N + 1), r := Finset.sum_le_sum fun t _ => hbound t
      _ = (N + 1) * r := by simp
      _ ≤ e * r := Nat.mul_le_mul_right r hNe
  · have hNe' : e < N + 1 := by omega
    have hsplit_all :
        ∑ t ∈ Finset.range (N + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) +
          ∑ t ∈ Finset.range (N + 1 - e), Module.finrank K (homogQuot K I t) =
        ∑ t ∈ Finset.range (N + 1), Module.finrank K (homogQuot K I t) := by
      have h1 : N + 1 = e + (N + 1 - e) := by omega
      conv_lhs => arg 1; rw [h1, Finset.sum_range_add]
      conv_rhs => rw [h1, Finset.sum_range_add]
      rw [add_assoc]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hs := hstep t
        rw [ite_neg' (by have := Finset.mem_range.mp ht; omega), add_zero] at hs
        exact hs
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs := hstep (e + j)
        rw [ite_pos' (Nat.le_add_right e j), Nat.add_sub_cancel_left] at hs
        exact hs
    have hsplit_rhs :
        ∑ t ∈ Finset.range (N + 1), Module.finrank K (homogQuot K I t) =
          ∑ t ∈ Finset.range (N + 1 - e), Module.finrank K (homogQuot K I t) +
            ∑ j ∈ Finset.range e, Module.finrank K (homogQuot K I (N + 1 - e + j)) := by
      have h2 : N + 1 = (N + 1 - e) + e := by omega
      conv_lhs => rw [h2, Finset.sum_range_add]
    have htop :
        ∑ t ∈ Finset.range (N + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) =
          ∑ j ∈ Finset.range e, Module.finrank K (homogQuot K I (N + 1 - e + j)) := by
      omega
    rw [htop]
    calc
      ∑ j ∈ Finset.range e, Module.finrank K (homogQuot K I (N + 1 - e + j))
          ≤ ∑ _j ∈ Finset.range e, r := Finset.sum_le_sum fun j _ => hbound _
      _ = e * r := by simp

/-- **3-Line Degree-1 Telescoping Quotient-Length Theorem (`telescoping_linear_quotient_length`):**
If `I` is homogeneous, `∂ ∈ S_1` is a non-zerodivisor on `S / I`, then for every `d`:
`∑ t ≤ d, dim (S / (I + (∂)))_t = dim (S / I)_d`. -/
theorem telescoping_linear_quotient_length {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] {I : Ideal (MvPolynomial σ K)} (hI : IsHomogIdeal I)
    {L : MvPolynomial σ K} (hL : L.IsHomogeneous 1) (hnzd : IsNonZeroDivisorOnQuot I L) (d : ℕ) :
    ∑ t ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {L}) t) =
      Module.finrank K (homogQuot K I d) := by
  have hcol : colonIdeal I L = I := isNonZeroDivisorOnQuot_iff_colonIdeal.mp hnzd
  induction d with
  | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      exact ((lemma2_3_graded_colon_ses K hI hL 0).2 (by omega)).2
  | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have hdim := ((lemma2_3_graded_colon_ses K hI hL (d + 1)).1 (by omega)).2.2.2
      rw [hcol, Nat.add_sub_cancel] at hdim
      omega

/-- **Core Rank Inequality from a Linear Non-Zerodivisor (`apolar_diff_sub_le_of_nzd`):**
Over `[Field K] [CharZero K]`, if `I ≤ W^⊥` is homogeneous with `dim (S / I)_d ≤ r` and `L ∈ S_1`
is a non-zerodivisor on `S / I`, then `dim Diff(W) - dim Diff(L W) ≤ r`. -/
theorem apolar_diff_sub_le_of_nzd {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {I : Ideal (MvPolynomial σ K)} (hI : IsHomogIdeal I) (hIW : I ≤ diffApolarIdeal W)
    {L : MvPolynomial σ K} (hL : L.IsHomogeneous 1) (hnzd : IsNonZeroDivisorOnQuot I L)
    {r : ℕ} (hr : Module.finrank K (homogQuot K I d) ≤ r) :
    Module.finrank K (diffSpaceTotal K W) -
      Module.finrank K (diffSpaceTotal K (diffImage K L W)) ≤ r := by
  rw [← lemma2_5_apolar_length_eq_sub K hW hL hd]
  have hsup : IsHomogIdeal (diffApolarIdeal W ⊔ Ideal.span {L}) :=
    sup_span_isHomogIdeal (diffApolarIdeal_isHomogIdeal hW) hL
  have hvan : ∀ k, d < k →
      MvPolynomial.homogeneousSubmodule σ K k ≤
        (diffApolarIdeal W ⊔ Ideal.span {L}).restrictScalars K := fun k hk f hf =>
    Ideal.mem_sup_left (mem_diffApolarIdeal_of_lt hW
      ((MvPolynomial.mem_homogeneousSubmodule k f).mp hf) hk)
  rw [(finrank_quotient_of_homogIdeal K hsup hvan).2]
  have hmono : I ⊔ Ideal.span {L} ≤ diffApolarIdeal W ⊔ Ideal.span {L} :=
    sup_le_sup_right hIW _
  calc
    ∑ t ∈ Finset.range (d + 1),
        Module.finrank K (homogQuot K (diffApolarIdeal W ⊔ Ideal.span {L}) t)
        ≤ ∑ t ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {L}) t) :=
          Finset.sum_le_sum fun t _ => finrank_homogQuot_anti K hmono t
    _ = Module.finrank K (homogQuot K I d) := telescoping_linear_quotient_length K hI hL hnzd d
    _ ≤ r := hr

/-- **Algebraic Ranestad–Schreyer Bound (`ranestad_schreyer_of_apolar_nzd`, Remark 3.2):**
If `I ≤ W^⊥` is homogeneous with `dim (S / I)_t ≤ r` for all `t`, and `Θ ∈ (W^⊥)_δ` is a
homogeneous apolar non-zerodivisor of degree `δ` on `S / I`, then `dim Diff(W) ≤ δ * r`. -/
theorem ranestad_schreyer_of_apolar_nzd {σ : Type*} [Fintype σ] [DecidableEq σ]
    (K : Type*) [Field K] [CharZero K] {d δ : ℕ}
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    {I : Ideal (MvPolynomial σ K)} (hI : IsHomogIdeal I) (hIW : I ≤ diffApolarIdeal W)
    {Θ : MvPolynomial σ K} (hΘ : Θ.IsHomogeneous δ) (hΘW : Θ ∈ diffApolarIdeal W)
    (hnzd : IsNonZeroDivisorOnQuot I Θ) {r : ℕ}
    (hbound : ∀ t : ℕ, Module.finrank K (homogQuot K I t) ≤ r) :
    Module.finrank K (diffSpaceTotal K W) ≤ δ * r := by
  have hmono : I ⊔ Ideal.span {Θ} ≤ diffApolarIdeal W :=
    sup_le hIW (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hΘW))
  rw [(finrank_diffSpaceTotal K hW).2]
  calc
    ∑ t ∈ Finset.range (d + 1), Module.finrank K (diffDegSpace K W t)
        = ∑ t ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (diffApolarIdeal W) t) := by
          refine Finset.sum_congr rfl fun t _ => (finrank_homogQuot_diffApolarIdeal K hW t).symm
    _ ≤ ∑ t ∈ Finset.range (d + 1), Module.finrank K (homogQuot K (I ⊔ Ideal.span {Θ}) t) :=
          Finset.sum_le_sum fun t _ => finrank_homogQuot_anti K hmono t
    _ ≤ δ * r := telescoping_deg_e_le K hI hΘ hnzd hbound d

/-! ## Section 4: Apolarity Lemma, Simultaneous Ranks `r(W) ≥ sr(W) ≥ cr(W)`, & Sylvester Bound -/

/-- Homogeneous vanishing ideal `I_{[a]}` of a projective point `[a] ∈ ℙ V` (`a : σ → K`):
all polynomials `f` whose homogeneous components vanish at `a`. -/
noncomputable def projPointIdeal {σ K : Type*} [Field K] (a : σ → K) :
    Ideal (MvPolynomial σ K) where
  carrier := { f | ∀ k : ℕ, MvPolynomial.eval a (MvPolynomial.homogeneousComponent k f) = 0 }
  add_mem' hf hg k := by rw [map_add, map_add, hf k, hg k, add_zero]
  zero_mem' k := by simp
  smul_mem' g f hf k := by
    classical
    change MvPolynomial.eval a (MvPolynomial.homogeneousComponent k (g * f)) = 0
    have hcomp : MvPolynomial.homogeneousComponent k (g * f) =
        ∑ p ∈ Finset.antidiagonal k,
          MvPolynomial.homogeneousComponent p.1 g * MvPolynomial.homogeneousComponent p.2 f := by
      ext γ
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
      by_cases hγ : γ.degree = k
      · rw [ite_pos' hγ, MvPolynomial.coeff_mul]
        have hsum : ∀ p ∈ Finset.antidiagonal k,
            (MvPolynomial.homogeneousComponent p.1 g * MvPolynomial.homogeneousComponent p.2 f).coeff γ =
              ∑ q ∈ Finset.antidiagonal γ,
                (MvPolynomial.homogeneousComponent p.1 g).coeff q.1 *
                  (MvPolynomial.homogeneousComponent p.2 f).coeff q.2 := fun _ _ =>
          MvPolynomial.coeff_mul _ _ _
        rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_antidiagonal] at hq
        have hqdeg : q.1.degree + q.2.degree = k := by
          rw [← finsupp_degree_add, hq, hγ]
        rw [Finset.sum_eq_single (q.1.degree, q.2.degree)]
        · rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' rfl,
            MvPolynomial.coeff_homogeneousComponent, ite_pos' rfl]
        · intro p _ hne
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
          split_ifs with h1 h2
          · exfalso
            apply hne
            exact Prod.ext h1.symm h2.symm
          · simp
          · simp
          · simp
        · intro h'; exact absurd (Finset.mem_antidiagonal.mpr hqdeg) h'
      · rw [ite_neg' hγ]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        by_contra hne
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous p.1 g).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous p.2 f) hne
        have hdeg : γ.degree = p.1 + p.2 := (weight_one_eq_degree γ).symm.trans hhom
        omega
    rw [hcomp, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_mul, hf p.2, mul_zero]

/-- `projPointIdeal a` is homogeneous. -/
theorem projPointIdeal_isHomogIdeal {σ K : Type*} [Field K] (a : σ → K) :
    IsHomogIdeal (projPointIdeal a) := by
  intro f hf k j
  by_cases hjk : j = k
  · subst hjk
    have hcomp : MvPolynomial.homogeneousComponent j (MvPolynomial.homogeneousComponent j f) =
        MvPolynomial.homogeneousComponent j f := by
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous j f),
        ite_pos' rfl]
    rw [hcomp]
    exact hf j
  · have h0 : MvPolynomial.homogeneousComponent j (MvPolynomial.homogeneousComponent k f) = 0 := by
      ext γ
      rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero']
      split_ifs with hγ
      · rw [MvPolynomial.coeff_homogeneousComponent, ite_neg']
        intro hk
        exact hjk (hγ.symm.trans hk)
      · rfl
    rw [h0, map_zero]

/-- On a homogeneous polynomial `f ∈ S_k`, `f ∈ projPointIdeal a ↔ eval a f = 0`. -/
theorem mem_projPointIdeal_of_isHomogeneous {σ K : Type*} [Field K] {k : ℕ}
    {a : σ → K} {f : MvPolynomial σ K} (hf : f.IsHomogeneous k) :
    f ∈ projPointIdeal a ↔ MvPolynomial.eval a f = 0 := by
  constructor
  · intro h
    have hk := h k
    have hc : MvPolynomial.homogeneousComponent k f = f := by
      rw [MvPolynomial.homogeneousComponent_of_mem hf, ite_pos' rfl]
    rwa [hc] at hk
  · intro h j
    by_cases hjk : j = k
    · subst hjk
      have hc : MvPolynomial.homogeneousComponent j f = f := by
        rw [MvPolynomial.homogeneousComponent_of_mem hf, ite_pos' rfl]
      rwa [hc]
    · have h0 : MvPolynomial.homogeneousComponent j f = 0 := by
        ext γ
        rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero']
        split_ifs with hγ
        · by_contra hne
          exact hjk (hγ.symm.trans ((weight_one_eq_degree γ).symm.trans (hf hne)))
        · rfl
      rw [h0, map_zero]

/-- `projPointIdeal a ≤ (linForm a ^ d)^⊥` over every field `K`. -/
theorem projPointIdeal_le_diffApolarIdealForm_pow {σ K : Type*} [Fintype σ] [Field K]
    (a : σ → K) (d : ℕ) :
    projPointIdeal a ≤ diffApolarIdealForm (linForm a ^ d) := by
  intro Θ hΘ
  rw [mem_diffApolarIdealForm]
  rw [← MvPolynomial.sum_homogeneousComponent Θ, diffAction_sum_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hhom := MvPolynomial.homogeneousComponent_isHomogeneous k Θ
  have hpow : (linForm a ^ d).IsHomogeneous d := by
    simpa using (linForm_isHomogeneous a).pow d
  by_cases hkd : k ≤ d
  · rw [diffAction_homog_linForm_pow a hhom hkd, hΘ k, mul_zero, zero_smul]
  · exact diffAction_eq_zero_of_lt hhom hpow (by omega)

/-- Reduced vanishing ideal `⋂ j, I_{[a_j]}` of a finite configuration `a : Fin r → (σ → K)`. -/
noncomputable def reducedPointsIdeal {σ K : Type*} [Field K] {r : ℕ}
    (a : Fin r → (σ → K)) : Ideal (MvPolynomial σ K) :=
  ⨅ j : Fin r, projPointIdeal (a j)

/-- `reducedPointsIdeal a` is homogeneous. -/
theorem reducedPointsIdeal_isHomogIdeal {σ K : Type*} [Field K] {r : ℕ}
    (a : Fin r → (σ → K)) : IsHomogIdeal (reducedPointsIdeal a) := by
  intro f hf k
  rw [reducedPointsIdeal, Ideal.mem_iInf] at hf ⊢
  intro j
  exact projPointIdeal_isHomogIdeal (a j) f (hf j) k

/-- For every `t`, `finrank K (homogQuot K (reducedPointsIdeal a) t) ≤ r`. -/
theorem finrank_homogQuot_reducedPointsIdeal_le {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] {r : ℕ} (a : Fin r → (σ → K)) (t : ℕ) :
    Module.finrank K (homogQuot K (reducedPointsIdeal a) t) ≤ r := by
  let ev : MvPolynomial.homogeneousSubmodule σ K t →ₗ[K] (Fin r → K) :=
    { toFun := fun f j => MvPolynomial.eval (a j) f.1
      map_add' := fun f g => by funext j; exact map_add _ f.1 g.1
      map_smul' := fun c f => by
        funext j
        change MvPolynomial.eval (a j) (c • f.1) = c * MvPolynomial.eval (a j) f.1
        rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C] }
  have hker : homogIdealPart K (reducedPointsIdeal a) t ≤ LinearMap.ker ev := by
    intro f hf
    rw [LinearMap.mem_ker]
    funext j
    have hmem : f.1 ∈ projPointIdeal (a j) :=
      Ideal.mem_iInf.mp hf j
    exact (mem_projPointIdeal_of_isHomogeneous
      ((MvPolynomial.mem_homogeneousSubmodule t f.1).mp f.2)).mp hmem
  let liftEv : homogQuot K (reducedPointsIdeal a) t →ₗ[K] (Fin r → K) :=
    Submodule.liftQ _ ev hker
  have hinj : Function.Injective liftEv := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change f.1 ∈ reducedPointsIdeal a
    rw [reducedPointsIdeal, Ideal.mem_iInf]
    intro j
    refine (mem_projPointIdeal_of_isHomogeneous
      ((MvPolynomial.mem_homogeneousSubmodule t f.1).mp f.2)).mpr ?_
    exact congrFun hx j
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fin_fun] at hle

/-- **Reduced Apolarity Lemma for Linear Series (`reduced_apolarity_lemma`):**
Over `[Field K] [CharZero K]`, for any homogeneous linear series `W ≤ S_d` and finite point tuple
`a : Fin r → (σ → K)`,
`W ≤ span {(linForm (a j))^d}` if and only if `reducedPointsIdeal a ≤ diffApolarIdeal W`. -/
theorem reduced_apolarity_lemma {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d r : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) (a : Fin r → (σ → K)) :
    W ≤ Submodule.span K (Set.range fun j : Fin r => linForm (a j) ^ d) ↔
      reducedPointsIdeal a ≤ diffApolarIdeal W := by
  constructor
  · intro hspan Θ hΘ f hf
    have hmem : ∀ p ∈ Submodule.span K (Set.range fun j : Fin r => linForm (a j) ^ d),
        diffAction Θ p = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨j, rfl⟩
          have hj : Θ ∈ projPointIdeal (a j) := Ideal.mem_iInf.mp hΘ j
          exact (mem_diffApolarIdealForm).mp (projPointIdeal_le_diffApolarIdealForm_pow (a j) d hj)
      | zero => exact diffAction_zero_right Θ
      | add x y _ _ ihx ihy => rw [diffAction_add_right, ihx, ihy, add_zero]
      | smul c x _ ihx => rw [diffAction_smul_right, ihx, smul_zero]
    exact hmem f (hspan hf)
  · intro hap f hf
    have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K d) :=
      finite_homogeneousSubmodule σ K d
    have hfhom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).mp (hW hf)
    let ev : MvPolynomial.homogeneousSubmodule σ K d →ₗ[K] (Fin r → K) :=
      { toFun := fun Θ j => MvPolynomial.eval (a j) Θ.1
        map_add' := fun Θ₁ Θ₂ => by funext j; exact map_add _ Θ₁.1 Θ₂.1
        map_smul' := fun c Θ => by
          funext j
          change MvPolynomial.eval (a j) (c • Θ.1) = c * MvPolynomial.eval (a j) Θ.1
          rw [← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C] }
    let φ : MvPolynomial.homogeneousSubmodule σ K d →ₗ[K] K :=
      { toFun := fun Θ => (diffAction Θ.1 f).coeff 0
        map_add' := fun Θ₁ Θ₂ => by rw [Submodule.coe_add, diffAction_add_left, coeff_add']
        map_smul' := fun c Θ => by
          rw [SetLike.val_smul, diffAction_smul_left, MvPolynomial.coeff_smul, smul_eq_mul,
            RingHom.id_apply, smul_eq_mul] }
    have hker : LinearMap.ker ev ≤ LinearMap.ker φ := by
      intro Θ hΘ
      rw [LinearMap.mem_ker] at hΘ ⊢
      have hmem : Θ.1 ∈ reducedPointsIdeal a := by
        rw [reducedPointsIdeal, Ideal.mem_iInf]
        intro j
        exact (mem_projPointIdeal_of_isHomogeneous
          ((MvPolynomial.mem_homogeneousSubmodule d Θ.1).mp Θ.2)).mpr (congrFun hΘ j)
      have h0 : diffAction Θ.1 f = 0 := hap hmem f hf
      change (diffAction Θ.1 f).coeff 0 = 0
      rw [h0, coeff_zero']
    let ψ : LinearMap.range ev →ₗ[K] K :=
      (Submodule.liftQ (LinearMap.ker ev) φ hker).comp (ev.quotKerEquivRange.symm.toLinearMap)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range ev)
    let g : (Fin r → K) →ₗ[K] K := ψ.comp (Submodule.projectionOnto (LinearMap.range ev) Q hQ)
    let c : Fin r → K := fun j => g (Pi.single j 1)
    have hφ_eq : ∀ Θ : MvPolynomial.homogeneousSubmodule σ K d,
        φ Θ = ∑ j : Fin r, c j * MvPolynomial.eval (a j) Θ.1 := by
      intro Θ
      have h1 : ψ ⟨ev Θ, ⟨Θ, rfl⟩⟩ = φ Θ := by
        dsimp only [ψ]
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hsym : ev.quotKerEquivRange.symm ⟨ev Θ, ⟨Θ, rfl⟩⟩ =
            Submodule.Quotient.mk (p := LinearMap.ker ev) Θ := by
          apply ev.quotKerEquivRange.injective
          rw [LinearEquiv.apply_symm_apply]
          rfl
        rw [hsym, Submodule.liftQ_apply]
      have h2 : g (ev Θ) = ψ ⟨ev Θ, LinearMap.mem_range_self ev Θ⟩ := by
        dsimp only [g]
        rw [LinearMap.comp_apply]
        exact congrArg ψ (Submodule.projectionOnto_apply_left hQ
          ⟨ev Θ, LinearMap.mem_range_self ev Θ⟩)
      rw [← h1, ← h2]
      have hdecomp : ev Θ = ∑ j : Fin r, (ev Θ j) • Pi.single j (1 : K) := by
        funext i
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hfact_ne : (d.factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.factorial_pos d))
    let f' : MvPolynomial σ K :=
      ∑ j : Fin r, (c j * ((d.factorial : K))⁻¹) • (linForm (a j) ^ d)
    have hf'hom : f'.IsHomogeneous d := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      rw [← MvPolynomial.C_mul']
      have hpow : (linForm (a j) ^ d).IsHomogeneous d := by
        simpa using (linForm_isHomogeneous (a j)).pow d
      have hmul := (MvPolynomial.isHomogeneous_C σ (c j * ((d.factorial : K))⁻¹)).mul hpow
      rwa [zero_add] at hmul
    have heq : f = f' := by
      refine sub_eq_zero.mp (eq_zero_of_forall_apolarPairing_eq_zero K (hfhom.sub hf'hom) fun Θ hΘ => ?_)
      rw [diffAction_sub_right, coeff_sub', sub_eq_zero]
      have hL : (diffAction Θ f).coeff 0 = ∑ j : Fin r, c j * MvPolynomial.eval (a j) Θ :=
        hφ_eq ⟨Θ, hΘ⟩
      have hR : (diffAction Θ f').coeff 0 = ∑ j : Fin r, c j * MvPolynomial.eval (a j) Θ := by
        dsimp only [f']
        rw [diffAction_sum_right, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [diffAction_smul_right, diffAction_homog_linForm_pow (a j) hΘ le_rfl,
          Nat.sub_self, pow_zero, Nat.descFactorial_self, smul_smul,
          MvPolynomial.coeff_smul, MvPolynomial.coeff_one, ite_pos' rfl, smul_eq_mul, mul_one]
        calc
          c j * (d.factorial : K)⁻¹ * ((d.factorial : K) * MvPolynomial.eval (a j) Θ)
              = c j * (((d.factorial : K)⁻¹ * (d.factorial : K)) * MvPolynomial.eval (a j) Θ) := by ring
          _ = c j * MvPolynomial.eval (a j) Θ := by rw [inv_mul_cancel₀ hfact_ne, one_mul]
      rw [hL, hR]
    rw [heq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Simultaneous Waring Rank Predicate (`HasWaringRankLe W d r`):**
`W` is contained in the span of at most `r` `d`-th powers of linear forms. -/
def HasWaringRankLe {σ K : Type*} [Fintype σ] [Field K]
    (W : Submodule K (MvPolynomial σ K)) (d r : ℕ) : Prop :=
  ∃ a : Fin r → (σ → K),
    W ≤ Submodule.span K (Set.range fun j : Fin r => linForm (a j) ^ d)

/-- **Zero-Dimensional Apolar Scheme Ideal (`IsApolarZeroDimIdeal W I r`):**
An algebraic zero-dimensional apolar scheme of length at most `r`: a homogeneous ideal `I ≤ W^⊥`
with `dim (S / I)_t ≤ r` for every degree `t`, admitting a linear non-zerodivisor `η ∈ S_1` on `S / I`. -/
def IsApolarZeroDimIdeal {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (W : Submodule K (MvPolynomial σ K)) (I : Ideal (MvPolynomial σ K)) (r : ℕ) : Prop :=
  IsHomogIdeal I ∧
    I ≤ diffApolarIdeal W ∧
    (∀ t : ℕ, Module.finrank K (homogQuot K I t) ≤ r) ∧
    (∃ η ∈ MvPolynomial.homogeneousSubmodule σ K 1, IsNonZeroDivisorOnQuot I η)

/-- **Simultaneous Algebraic Cactus Rank Predicate (`HasCactusRankLe W r`):**
There exists a zero-dimensional apolar scheme ideal `I ≤ W^⊥` of length at most `r`. -/
def HasCactusRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (W : Submodule K (MvPolynomial σ K)) (r : ℕ) : Prop :=
  ∃ I : Ideal (MvPolynomial σ K), IsApolarZeroDimIdeal W I r

/-- Evaluation of a polynomial over `Polynomial K` at a parameter scalar `c : K`. -/
noncomputable def evalFiber {σ K : Type*} [Field K] (c : K) :
    MvPolynomial σ (Polynomial K) →+* MvPolynomial σ K :=
  MvPolynomial.map (Polynomial.evalRingHom c)

/-- **Algebraic Smoothable Apolar Ideal (`IsSmoothableApolarIdeal W I r`):**
`I` is a zero-dimensional apolar scheme ideal of length `≤ r` realized as the special fiber at
`t = 0` of a `K[t]`-flat family `J ⊆ MvPolynomial σ (Polynomial K)` whose general fiber (`Q(c) ≠ 0`)
is a reduced vanishing ideal of at most `r` projective points. -/
def IsSmoothableApolarIdeal {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (W : Submodule K (MvPolynomial σ K)) (I : Ideal (MvPolynomial σ K)) (r : ℕ) : Prop :=
  IsApolarZeroDimIdeal W I r ∧
    ∃ (J : Ideal (MvPolynomial σ (Polynomial K))) (Q : Polynomial K),
      Q ≠ 0 ∧
      (∀ F : MvPolynomial σ (Polynomial K),
        MvPolynomial.C Polynomial.X * F ∈ J → F ∈ J) ∧
      (J.map (evalFiber (0 : K)) = I) ∧
      (∀ c : K, Q.eval c ≠ 0 →
        ∃ r' : ℕ, r' ≤ r ∧ ∃ a : Fin r' → (σ → K),
          J.map (evalFiber c) = reducedPointsIdeal a)

/-- **Simultaneous Smoothable Rank Predicate (`HasSmoothableRankLe W r`).** -/
def HasSmoothableRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (W : Submodule K (MvPolynomial σ K)) (r : ℕ) : Prop :=
  ∃ I : Ideal (MvPolynomial σ K), IsSmoothableApolarIdeal W I r

/-- Coefficient-`n` extraction in the deformation variable `t` from `MvPolynomial σ (Polynomial K)`. -/
noncomputable def coeffT {σ K : Type*} [Field K] (n : ℕ)
    (F : MvPolynomial σ (Polynomial K)) : MvPolynomial σ K :=
  ∑ μ ∈ F.support, MvPolynomial.monomial μ ((F.coeff μ).coeff n)

/-- Coefficient formula for `coeffT n F`. -/
@[simp] theorem coeff_coeffT {σ K : Type*} [Field K] (n : ℕ)
    (F : MvPolynomial σ (Polynomial K)) (μ : σ →₀ ℕ) :
    (coeffT n F).coeff μ = (F.coeff μ).coeff n := by
  classical
  unfold coeffT
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : μ ∈ F.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd h h'
  · rw [Finset.sum_eq_zero]
    · simp [MvPolynomial.notMem_support_iff.mp h]
    · intro b hb; simp [show b ≠ μ from fun heq => h (heq ▸ hb)]

/-- `coeffT n` is additive. -/
theorem coeffT_add {σ K : Type*} [Field K] (n : ℕ) (F G : MvPolynomial σ (Polynomial K)) :
    coeffT n (F + G) = coeffT n F + coeffT n G := by
  ext μ
  rw [coeff_coeffT, coeff_add', coeff_add', Polynomial.coeff_add, coeff_coeffT, coeff_coeffT]

/-- `coeffT n` shifts downward under multiplication by `C Polynomial.X`. -/
theorem coeffT_mul_X {σ K : Type*} [Field K] (n : ℕ) (F : MvPolynomial σ (Polynomial K)) :
    coeffT (n + 1) (MvPolynomial.C Polynomial.X * F) = coeffT n F := by
  ext μ
  rw [coeff_coeffT, coeff_coeffT, MvPolynomial.coeff_C_mul, Polynomial.coeff_X_mul]

/-- Constant `K[t]`-extension of an ideal `I` of `MvPolynomial σ K`:
`{ F | ∀ n, coeffT n F ∈ I }`. -/
noncomputable def constFamilyIdeal {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ (Polynomial K)) where
  carrier := { F | ∀ n : ℕ, coeffT n F ∈ I }
  add_mem' hF hG n := by rw [coeffT_add]; exact I.add_mem (hF n) (hG n)
  zero_mem' n := by
    have h0 : coeffT n (0 : MvPolynomial σ (Polynomial K)) = 0 := by ext μ; simp
    rw [h0]; exact I.zero_mem
  smul_mem' G F hF n := by
    classical
    change coeffT n (G * F) ∈ I
    have hprod : coeffT n (G * F) =
        ∑ p ∈ Finset.antidiagonal n, coeffT p.1 G * coeffT p.2 F := by
      ext μ
      rw [coeff_coeffT, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
      change Polynomial.lcoeff K n (∑ q ∈ Finset.antidiagonal μ, G.coeff q.1 * F.coeff q.2) = _
      rw [map_sum]
      have h1 : ∀ q ∈ Finset.antidiagonal μ,
          Polynomial.lcoeff K n (G.coeff q.1 * F.coeff q.2) =
            ∑ p ∈ Finset.antidiagonal n, (G.coeff q.1).coeff p.1 * (F.coeff q.2).coeff p.2 :=
        fun q _ => Polynomial.coeff_mul (G.coeff q.1) (F.coeff q.2) n
      have h2 : ∀ p ∈ Finset.antidiagonal n,
          (coeffT p.1 G * coeffT p.2 F).coeff μ =
            ∑ q ∈ Finset.antidiagonal μ, (G.coeff q.1).coeff p.1 * (F.coeff q.2).coeff p.2 := by
        intro p _
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [coeff_coeffT, coeff_coeffT]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    rw [hprod]
    exact Ideal.sum_mem I fun p _ => I.mul_mem_left _ (hF p.2)

/-- Every `F ∈ constFamilyIdeal I` evaluates at `c : K` into `I`, and conversely `I` embeds via
`MvPolynomial.map Polynomial.C`, so `(constFamilyIdeal I).map (evalFiber c) = I`. -/
theorem constFamilyIdeal_map_evalFiber {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (c : K) :
    (constFamilyIdeal I).map (evalFiber c) = I := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    change evalFiber c F ∈ I
    let N : ℕ := F.support.sup (fun μ => (F.coeff μ).natDegree)
    have hdecomp : evalFiber c F = ∑ n ∈ Finset.range (N + 1), MvPolynomial.C (c ^ n) * coeffT n F := by
      ext μ
      rw [evalFiber, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom, MvPolynomial.coeff_sum]
      have hterm : ∀ n ∈ Finset.range (N + 1),
          (MvPolynomial.C (c ^ n) * coeffT n F).coeff μ = (F.coeff μ).coeff n * c ^ n := by
        intro n _
        rw [MvPolynomial.coeff_C_mul, coeff_coeffT, mul_comm]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : μ ∈ F.support
      · have hdeg : (F.coeff μ).natDegree ≤ N :=
          Finset.le_sup (f := fun ν => (F.coeff ν).natDegree) hmem
        exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) c
      · have h0 : F.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hmem
        simp [h0]
    rw [hdecomp]
    exact Ideal.sum_mem I fun n _ => I.mul_mem_left (MvPolynomial.C (c ^ n)) (hF n)
  · intro f hf
    have hmem : MvPolynomial.map Polynomial.C f ∈ constFamilyIdeal I := by
      intro n
      by_cases hn : n = 0
      · subst hn
        have heq : coeffT 0 (MvPolynomial.map Polynomial.C f) = f := by
          ext μ; rw [coeff_coeffT, MvPolynomial.coeff_map, Polynomial.coeff_C_zero]
        rwa [heq]
      · have heq : coeffT n (MvPolynomial.map Polynomial.C f) = 0 := by
          ext μ
          rw [coeff_coeffT, MvPolynomial.coeff_map, Polynomial.coeff_C, ite_neg' hn, coeff_zero']
        rw [heq]; exact I.zero_mem
    have hev : evalFiber c (MvPolynomial.map Polynomial.C f) = f := by
      rw [evalFiber, MvPolynomial.map_map]
      have hid : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id K := by
        ext x; simp
      rw [hid, MvPolynomial.map_id]
    rw [← hev]
    exact Ideal.mem_map_of_mem _ hmem

/-- Any reduced apolar ideal is smoothable via its constant `K[t]`-extension. -/
theorem constant_family_smoothable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    {W : Submodule K (MvPolynomial σ K)} {r' r : ℕ} (hr' : r' ≤ r) (a : Fin r' → (σ → K))
    (hI : IsApolarZeroDimIdeal W (reducedPointsIdeal a) r) :
    IsSmoothableApolarIdeal W (reducedPointsIdeal a) r :=
  ⟨hI, constFamilyIdeal (reducedPointsIdeal a), 1, one_ne_zero,
    fun F hF n => by
      have h := hF (n + 1)
      rwa [coeffT_mul_X] at h,
    constFamilyIdeal_map_evalFiber _ 0,
    fun c _ => ⟨r', hr', a, constFamilyIdeal_map_evalFiber _ c⟩⟩

/-- **Waring-to-Smoothable Implication (`hasWaringRankLe_implies_hasSmoothableRankLe`):**
Over any infinite field `K` and `1 ≤ d`, `HasWaringRankLe W d r → HasSmoothableRankLe W r`. -/
theorem hasWaringRankLe_implies_hasSmoothableRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [Infinite K] {W : Submodule K (MvPolynomial σ K)} {d r : ℕ}
    (hd : 1 ≤ d) (hW : HasWaringRankLe W d r) :
    HasSmoothableRankLe W r := by
  classical
  rcases hW with ⟨a, ha⟩
  by_cases hσ : Nonempty σ
  · obtain ⟨i₀⟩ := hσ
    let e₀ : σ → K := fun i => if i = i₀ then 1 else 0
    let b : Fin r → (σ → K) := fun j => if a j = 0 then e₀ else a j
    have hb_ne : ∀ j : Fin r, b j ≠ 0 := by
      intro j
      simp only [b]
      split_ifs with h0
      · intro h; have := congrFun h i₀; simp [e₀] at this
      · exact h0
    have hspan_b : W ≤ Submodule.span K (Set.range fun j : Fin r => linForm (b j) ^ d) := by
      refine ha.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      change linForm (a j) ^ d ∈ Submodule.span K (Set.range fun k : Fin r => linForm (b k) ^ d)
      by_cases h0 : a j = 0
      · have hzero : linForm (a j) = 0 := by simp [linForm, h0]
        rw [hzero, zero_pow (by omega)]
        exact Submodule.zero_mem _
      · have heq : b j = a j := ite_neg' h0
        rw [← heq]
        exact Submodule.subset_span ⟨j, rfl⟩
    have hap : reducedPointsIdeal b ≤ diffApolarIdeal W := by
      intro Θ hΘ f hf
      have hmem : ∀ p ∈ Submodule.span K (Set.range fun j : Fin r => linForm (b j) ^ d),
          diffAction Θ p = 0 := by
        intro p hp
        induction hp using Submodule.span_induction with
        | mem x hx =>
            rcases hx with ⟨j, rfl⟩
            have hj : Θ ∈ projPointIdeal (b j) := Ideal.mem_iInf.mp hΘ j
            exact (mem_diffApolarIdealForm).mp
              (projPointIdeal_le_diffApolarIdealForm_pow (b j) d hj)
        | zero => exact diffAction_zero_right Θ
        | add x y _ _ ihx ihy => rw [diffAction_add_right, ihx, ihy, add_zero]
        | smul c x _ ihx => rw [diffAction_smul_right, ihx, smul_zero]
      exact hmem f (hspan_b hf)
    let P : MvPolynomial σ K := ∏ j : Fin r, linForm (b j)
    have hP_ne : P ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      intro h0
      apply hb_ne j
      funext i
      have hc := congrArg (fun p => p.coeff (Finsupp.single i 1)) h0
      rw [coeff_zero'] at hc
      unfold linForm at hc
      rw [MvPolynomial.coeff_sum] at hc
      rw [Finset.sum_eq_single i] at hc
      · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, ite_pos' rfl, smul_eq_mul, mul_one] at hc
        exact hc
      · intro k _ hk
        have hne : Finsupp.single k 1 ≠ Finsupp.single i 1 := by
          intro heq
          exact hk ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, ite_neg' hne, smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    obtain ⟨v, hv⟩ := mvPoly_exists_eval_ne_zero_of_ne_zero hP_ne
    let η : MvPolynomial σ K := linForm v
    have hη_eval : ∀ j : Fin r, MvPolynomial.eval (b j) η ≠ 0 := by
      intro j
      have hvj : MvPolynomial.eval v (linForm (b j)) ≠ 0 := by
        rw [map_prod] at hv
        exact (Finset.prod_ne_zero_iff.mp hv) j (Finset.mem_univ j)
      have hcomm : MvPolynomial.eval (b j) (linForm v) = MvPolynomial.eval v (linForm (b j)) := by
        unfold linForm
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul', map_mul, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X,
          mul_comm]
      rwa [hcomm]
    have hnzd : IsNonZeroDivisorOnQuot (reducedPointsIdeal b) η := by
      intro f hf
      rw [reducedPointsIdeal, Ideal.mem_iInf] at hf ⊢
      intro j k
      have hk1 := hf j (k + 1)
      have hcomp : MvPolynomial.homogeneousComponent (k + 1) (f * η) =
          MvPolynomial.homogeneousComponent k f * η := by
        ext γ
        rw [MvPolynomial.coeff_homogeneousComponent]
        by_cases hγ : γ.degree = k + 1
        · rw [ite_pos' hγ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          by_cases hη2 : η.coeff p.2 = 0
          · simp [hη2]
          · have hp2 : p.2.degree = 1 :=
              (weight_one_eq_degree p.2).symm.trans (linForm_isHomogeneous v hη2)
            have hp1 : p.1.degree = k := by
              have := finsupp_degree_add p.1 p.2; rw [hp] at this; omega
            rw [MvPolynomial.coeff_homogeneousComponent, ite_pos' hp1]
        · rw [ite_neg' hγ]
          symm
          by_contra hne
          have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous k f).mul
            (linForm_isHomogeneous v) hne
          exact hγ ((weight_one_eq_degree γ).symm.trans hhom)
      rw [hcomp, map_mul] at hk1
      exact (mul_eq_zero.mp hk1).resolve_right (hη_eval j)
    exact ⟨reducedPointsIdeal b, constant_family_smoothable le_rfl b
      ⟨reducedPointsIdeal_isHomogIdeal b, hap, finrank_homogQuot_reducedPointsIdeal_le b,
        ⟨η, linForm_isHomogeneous v, hnzd⟩⟩⟩
  · have : IsEmpty σ := not_nonempty_iff.mp hσ
    have hWbot : W = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      have hmem : ∀ p ∈ Submodule.span K (Set.range fun j : Fin r => linForm (a j) ^ d),
          p ∈ (⊥ : Submodule K (MvPolynomial σ K)) := by
        intro p hp
        induction hp using Submodule.span_induction with
        | mem x hx =>
            rcases hx with ⟨j, rfl⟩
            change linForm (a j) ^ d ∈ (⊥ : Submodule K (MvPolynomial σ K))
            have h0 : linForm (a j) = 0 := by simp [linForm]
            rw [h0, zero_pow (by omega)]; exact Submodule.zero_mem _
        | zero => exact Submodule.zero_mem _
        | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
        | smul c x _ ihx => exact Submodule.smul_mem _ c ihx
      exact hmem f (ha hf)
    have htop : reducedPointsIdeal (Fin.elim0 : Fin 0 → (σ → K)) = ⊤ := by
      ext f; simp [reducedPointsIdeal]
    have hI : IsApolarZeroDimIdeal W (reducedPointsIdeal (Fin.elim0 : Fin 0 → (σ → K))) r := by
      refine ⟨reducedPointsIdeal_isHomogIdeal _, ?_,
        fun t => (finrank_homogQuot_reducedPointsIdeal_le Fin.elim0 t).trans (Nat.zero_le r),
        ⟨0, MvPolynomial.isHomogeneous_zero σ K 1, fun f _ => by rw [htop]; trivial⟩⟩
      intro Θ _ f hf; rw [hWbot, Submodule.mem_bot] at hf; rw [hf, diffAction_zero_right]
    exact ⟨reducedPointsIdeal Fin.elim0, constant_family_smoothable (Nat.zero_le r) Fin.elim0 hI⟩

/-- **Smoothable-to-Cactus Implication (`hasSmoothableRankLe_implies_hasCactusRankLe`).** -/
theorem hasSmoothableRankLe_implies_hasCactusRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] {W : Submodule K (MvPolynomial σ K)} {r : ℕ}
    (h : HasSmoothableRankLe W r) : HasCactusRankLe W r :=
  let ⟨I, hI, _⟩ := h
  ⟨I, hI⟩

/-- **Waring-to-Cactus Implication (`hasWaringRankLe_implies_hasCactusRankLe`).** -/
theorem hasWaringRankLe_implies_hasCactusRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [Infinite K] {W : Submodule K (MvPolynomial σ K)} {d r : ℕ}
    (hd : 1 ≤ d) (h : HasWaringRankLe W d r) : HasCactusRankLe W r :=
  hasSmoothableRankLe_implies_hasCactusRankLe (hasWaringRankLe_implies_hasSmoothableRankLe hd h)

private theorem infinite_of_charZero (K : Type*) [Field K] [CharZero K] : Infinite K :=
  Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

/-- Over `[Field K] [CharZero K]`, `d`-th powers of linear forms span the entire homogeneous
subspace `S_d`. -/
theorem span_linForm_pow_eq_homogeneousSubmodule {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] (d : ℕ) :
    Submodule.span K (Set.range fun a : σ → K => linForm a ^ d) =
      MvPolynomial.homogeneousSubmodule σ K d := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K d) :=
    finite_homogeneousSubmodule σ K d
  let U : Submodule K (MvPolynomial.homogeneousSubmodule σ K d) :=
    Submodule.span K (Set.range fun a : σ → K =>
      (⟨linForm a ^ d, by simpa using (linForm_isHomogeneous a).pow d⟩ :
        MvPolynomial.homogeneousSubmodule σ K d))
  have hU_top : U = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_zero⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    obtain ⟨Θ, hΘ⟩ := (apolarPairingHom_bijective (σ := σ) K d).2 φ
    have hΘ_ne : Θ.1 ≠ 0 := by
      intro h0
      apply hφ_ne
      rw [← hΘ]
      ext x
      change (diffAction Θ.1 x.1).coeff 0 = 0
      rw [h0, diffAction_zero_left, coeff_zero']
    have : Infinite K := infinite_of_charZero K
    obtain ⟨a, ha⟩ := mvPoly_exists_eval_ne_zero_of_ne_zero hΘ_ne
    have hmem : (⟨linForm a ^ d, by simpa using (linForm_isHomogeneous a).pow d⟩ :
        MvPolynomial.homogeneousSubmodule σ K d) ∈ U := Submodule.subset_span ⟨a, rfl⟩
    have h0 : φ ⟨linForm a ^ d, by simpa using (linForm_isHomogeneous a).pow d⟩ = 0 := by
      have hm : φ ⟨linForm a ^ d, by simpa using (linForm_isHomogeneous a).pow d⟩ ∈
          U.map φ := Submodule.mem_map_of_mem hmem
      rwa [hφ_zero, Submodule.mem_bot] at hm
    rw [← hΘ] at h0
    change (diffAction Θ.1 (linForm a ^ d)).coeff 0 = 0 at h0
    rw [diffAction_homog_linForm_pow a ((MvPolynomial.mem_homogeneousSubmodule d Θ.1).mp Θ.2) le_rfl,
      Nat.sub_self, pow_zero, Nat.descFactorial_self, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_one, ite_pos' rfl, smul_eq_mul, mul_one] at h0
    have hfact_ne : (d.factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.factorial_pos d))
    exact ha ((mul_eq_zero.mp h0).resolve_left hfact_ne)
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    simpa using (linForm_isHomogeneous a).pow d
  · intro f hf
    have hmem : (⟨f, hf⟩ : MvPolynomial.homogeneousSubmodule σ K d) ∈ U := by
      rw [hU_top]; trivial
    have hmap := Submodule.mem_map_of_mem (f := (MvPolynomial.homogeneousSubmodule σ K d).subtype) hmem
    have hmap_eq : U.map (MvPolynomial.homogeneousSubmodule σ K d).subtype =
        Submodule.span K (Set.range fun a : σ → K => linForm a ^ d) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨⟨linForm a ^ d, by simpa using (linForm_isHomogeneous a).pow d⟩,
          ⟨a, rfl⟩, rfl⟩
    rwa [hmap_eq] at hmap

/-- **Existence of Finite Simultaneous Waring Rank (`exists_hasWaringRankLe`):**
Over `[Field K] [CharZero K]`, every homogeneous linear series `W ≤ S_d` admits a finite
simultaneous Waring decomposition. -/
theorem exists_hasWaringRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    ∃ r : ℕ, HasWaringRankLe W d r := by
  classical
  -- Each generator of `S_d` lies in the span of `{linForm a ^ d}`, hence in a finite subset's span
  have hgen : ∀ f : MvPolynomial σ K, f ∈ MvPolynomial.homogeneousSubmodule σ K d →
      ∃ T : Finset (σ → K), f ∈ Submodule.span K ((fun a => linForm a ^ d) '' (T : Set (σ → K))) := by
    intro f hf
    rw [← span_linForm_pow_eq_homogeneousSubmodule d] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨a, rfl⟩
        exact ⟨{a}, Submodule.subset_span ⟨a, Finset.mem_singleton_self a, rfl⟩⟩
    | zero => exact ⟨∅, Submodule.zero_mem _⟩
    | add x y _ _ ihx ihy =>
        rcases ihx with ⟨Tx, hTx⟩
        rcases ihy with ⟨Ty, hTy⟩
        refine ⟨Tx ∪ Ty, Submodule.add_mem _ ?_ ?_⟩
        · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hTx
        · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hTy
    | smul c x _ ihx =>
        rcases ihx with ⟨Tx, hTx⟩
        exact ⟨Tx, Submodule.smul_mem _ c hTx⟩
  -- Apply `hgen` to the finite spanning family `degreeMonomials σ d`
  have hdom : ∀ μ ∈ degreeMonomials σ d,
      ∃ T : Finset (σ → K),
        MvPolynomial.monomial μ (1 : K) ∈
          Submodule.span K ((fun a => linForm a ^ d) '' (T : Set (σ → K))) := by
    intro μ hμ
    refine hgen _ ?_
    rw [MvPolynomial.mem_homogeneousSubmodule, ← (mem_degreeMonomials.mp hμ)]
    exact isHomogeneous_monomial_degree μ (1 : K)
  choose Tf hTf using hdom
  let T : Finset (σ → K) := (degreeMonomials σ d).attach.biUnion fun ⟨μ, hμ⟩ => Tf μ hμ
  let e : Fin T.card ≃ T := T.equivFin.symm
  refine ⟨T.card, fun j => (e j).1, hW.trans ?_⟩
  rw [homogeneousSubmodule_eq_span_degreeMonomials σ K d, Submodule.span_le]
  rintro _ ⟨⟨μ, hμ⟩, rfl⟩
  have hsub : ((fun a => linForm a ^ d) '' (Tf μ hμ : Set (σ → K))) ⊆
      Set.range fun j : Fin T.card => linForm (e j).1 ^ d := by
    rintro _ ⟨a, ha, rfl⟩
    have haT : a ∈ T := Finset.mem_biUnion.mpr ⟨⟨μ, hμ⟩, Finset.mem_attach _ _, ha⟩
    exact ⟨e.symm ⟨a, haT⟩, by simp⟩
  exact Submodule.span_mono hsub (hTf μ hμ)

/-- Existence of finite algebraic cactus rank over `[Field K] [CharZero K]` for `1 ≤ d`. -/
theorem exists_hasCactusRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    ∃ r : ℕ, HasCactusRankLe W r := by
  have : Infinite K := infinite_of_charZero K
  obtain ⟨r, hr⟩ := exists_hasWaringRankLe hW
  exact ⟨r, hasWaringRankLe_implies_hasCactusRankLe hd hr⟩

/-- Existence of finite smoothable rank over `[Field K] [CharZero K]` for `1 ≤ d`. -/
theorem exists_hasSmoothableRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    ∃ r : ℕ, HasSmoothableRankLe W r := by
  have : Infinite K := infinite_of_charZero K
  obtain ⟨r, hr⟩ := exists_hasWaringRankLe hW
  exact ⟨r, hasWaringRankLe_implies_hasSmoothableRankLe hd hr⟩

/-- **Simultaneous Waring Rank `r(W)`** for a homogeneous linear series `W ≤ S_d` over
`[Field K] [CharZero K]`. -/
noncomputable def waringRank {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) : ℕ := by
  classical
  exact Nat.find (exists_hasWaringRankLe hW)

/-- **Simultaneous Smoothable Rank `sr(W)`** for `W ≤ S_d` (`1 ≤ d`). -/
noncomputable def smoothableRank {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) : ℕ := by
  classical
  exact Nat.find (exists_hasSmoothableRankLe hd hW)

/-- **Simultaneous Algebraic Cactus Rank `cr(W)`** for `W ≤ S_d` (`1 ≤ d`). -/
noncomputable def cactusRank {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) : ℕ := by
  classical
  exact Nat.find (exists_hasCactusRankLe hd hW)

/-- `waringRank` achieves `HasWaringRankLe`. -/
theorem hasWaringRankLe_waringRank {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    HasWaringRankLe W d (waringRank hW) := by
  classical
  exact Nat.find_spec (exists_hasWaringRankLe hW)

/-- `smoothableRank` achieves `HasSmoothableRankLe`. -/
theorem hasSmoothableRankLe_smoothableRank {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    HasSmoothableRankLe W (smoothableRank hd hW) := by
  classical
  exact Nat.find_spec (exists_hasSmoothableRankLe hd hW)

/-- `cactusRank` achieves `HasCactusRankLe`. -/
theorem hasCactusRankLe_cactusRank {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    HasCactusRankLe W (cactusRank hd hW) := by
  classical
  exact Nat.find_spec (exists_hasCactusRankLe hd hW)

/-- Upper-bound characterization of `waringRank`. -/
theorem waringRank_le_of_hasWaringRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d r : ℕ} {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) (hr : HasWaringRankLe W d r) :
    waringRank hW ≤ r := by
  classical
  exact Nat.find_min' (exists_hasWaringRankLe hW) hr

/-- Lower-bound characterization of `cactusRank`. -/
theorem le_cactusRank_of_forall_hasCactusRankLe {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d m : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d)
    (hm : ∀ r : ℕ, HasCactusRankLe W r → m ≤ r) :
    m ≤ cactusRank hd hW :=
  hm (cactusRank hd hW) (hasCactusRankLe_cactusRank hd hW)

/-- **Fundamental Rank Chain `cr(W) ≤ sr(W) ≤ r(W)`:**
Every homogeneous linear series `W ≤ S_d` (`1 ≤ d`) satisfies
`cactusRank hd hW ≤ smoothableRank hd hW` and `smoothableRank hd hW ≤ waringRank hW`. -/
theorem cactusRank_le_smoothableRank_le_waringRank {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) :
    cactusRank hd hW ≤ smoothableRank hd hW ∧ smoothableRank hd hW ≤ waringRank hW := by
  classical
  have : Infinite K := infinite_of_charZero K
  refine ⟨Nat.find_min' (exists_hasCactusRankLe hd hW)
      (hasSmoothableRankLe_implies_hasCactusRankLe (hasSmoothableRankLe_smoothableRank hd hW)),
    Nat.find_min' (exists_hasSmoothableRankLe hd hW)
      (hasWaringRankLe_implies_hasSmoothableRankLe hd (hasWaringRankLe_waringRank hW))⟩

/-- Single-form span `K ∙ F` satisfies `K ∙ F ≤ S_d` when `F` is homogeneous of degree `d`. -/
theorem span_singleton_le_homogeneousSubmodule {σ K : Type*} [Field K] {d : ℕ}
    {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) :
    Submodule.span K ({F} : Set (MvPolynomial σ K)) ≤ MvPolynomial.homogeneousSubmodule σ K d := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact hF

/-- Waring rank `r(F)` of a single homogeneous form `F ∈ S_d`. -/
noncomputable def waringRankForm {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) : ℕ :=
  waringRank (span_singleton_le_homogeneousSubmodule hF)

/-- Smoothable rank `sr(F)` of a single homogeneous form `F ∈ S_d` (`1 ≤ d`). -/
noncomputable def smoothableRankForm {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) : ℕ :=
  smoothableRank hd (span_singleton_le_homogeneousSubmodule hF)

/-- Algebraic cactus rank `cr(F)` of a single homogeneous form `F ∈ S_d` (`1 ≤ d`). -/
noncomputable def cactusRankForm {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) : ℕ :=
  cactusRank hd (span_singleton_le_homogeneousSubmodule hF)

/-- **Sylvester Lower Bound for Simultaneous Cactus Rank (`sylvester_cactusRank_lower_bound`):**
For every homogeneous linear series `W ≤ S_d` (`1 ≤ d`) and every degree `t`,
`dim Diff(W)_t ≤ cr(W) ≤ sr(W) ≤ r(W)`. -/
theorem sylvester_cactusRank_lower_bound {σ K : Type*} [Fintype σ] [DecidableEq σ]
    [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d) {W : Submodule K (MvPolynomial σ K)}
    (hW : W ≤ MvPolynomial.homogeneousSubmodule σ K d) (t : ℕ) :
    Module.finrank K (diffDegSpace K W t) ≤ cactusRank hd hW := by
  refine le_cactusRank_of_forall_hasCactusRankLe hd hW fun r hr => ?_
  rcases hr with ⟨I, _, hIW, hbound, _⟩
  rw [← finrank_homogQuot_diffApolarIdeal K hW t]
  exact (finrank_homogQuot_anti K hIW t).trans (hbound t)

end PNP.DT14ApolarColonExactCore
