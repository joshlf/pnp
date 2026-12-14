/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CaiChenLiCharNe2DetLowerBoundTheorem
import PNP.Depth3HomogeneousCircuitAndPDCore
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Sym.Card

/-!
# Shafiei (2015) Apolarity Core: Contraction, Minors, Permanents, Pfaffians & Hafnians

This module develops the characteristic-free Macaulay contraction and Hilbert-function foundations
for Masoumeh Shafiei's *"Apolarity for determinants and permanents of generic matrices"*
(*Journal of Commutative Algebra* **7**(1):89–117, 2015, `doi:10.1216/jca-2015-7-1-89`,
`arXiv:1212.0515v2`), strictly scoped to Sections 1–2, 4, and 5 without black-box commutative
algebra axioms:

1. **Macaulay Contraction Action & Apolar Ideals (`Section 1`, Def. 1.1, Rems. 1.2 & 1.4):**
   - Defines `contract g f` (`g ◦ f`) directly via `(contract g f).coeff γ = ∑ α, g.coeff α *
     f.coeff (α + γ)` over any commutative semiring `R`, proving exact bilinearity, the action law
     `contract (g * h) f = contract g (contract h f)`, homogeneity preservation, and that
     `apolarIdeal f` is a homogeneous ideal whenever `f` is homogeneous.
   - Defines the degree-`k` contraction space `contractSpace F k f`, annihilator subspace
     `annHomog F k f`, and Hilbert function `hilbertFunc F f k`, proving exact rank-nullity
     `hilbertFunc F f k = finrank F (contractSpace F k f)` and the Artinian quotient dimension
     identity `finrank F (MvPolynomial σ F ⧸ apolarIdeal f) = ∑ k ≤ d, hilbertFunc F f k`.
   - Proves Remark 1.4 (`mem_apolarIdeal_iff_contract_range`) and variable-equivalence invariance
     under `MvPolynomial.rename`.
2. **Multilinear Contraction-Equals-Partial-Derivative Bridge (`Section 2`):**
   - Proves that for every multilinear polynomial `f` over an arbitrary `[Field F]` (including
     characteristic `2`), single-variable contraction coincides identically with formal partial
     differentiation (`contract_X_eq_pderiv_of_multilinear`), iterated contraction coincides with
     `tuplePDeriv`, and `contractSpace F k f = pdSpaceEq F k f` (`hilbertFunc F f k = pdDimEq F k f`).
3. **Generic `n × n` Minors, Permanents, Lemma 1.3 & Exact Hilbert Functions (`Section 3`):**
   - Reuses `PNP.CaiChenLiCharNe2HessianCore.{detPoly, permPoly}` directly, proving homogeneity,
     multilinearity, contraction formulas by acceptable and unacceptable monomials, and
     **Lemma 1.3** (`contractSpace F k (detPoly F n) = minorSpace F n (n - k)` and its permanent
     dual).
   - Proves zero-black-box disjoint-support linear independence of all `k × k` minors and `k × k`
     permanents over every `[Field F]`, yielding Equations (5)–(6):
     `hilbertFunc F (detPoly F n) k = (n.choose k)^2` and
     `finrank F (MvPolynomial (Fin n × Fin n) F ⧸ apolarIdeal (detPoly F n)) = (2 * n).choose n`
     (and identically for `permPoly F n`).
4. **Skew-Symmetric Pfaffians & Symmetric Hafnians (`Section 4`):**
   - Defines strictly upper-triangular variables `UpperIdx (2 * n)`, full upper-triangular
     variables `UpperLeIdx (2 * n)`, canonical perfect matchings `canonicalMatchings n`, block-pair
     permutations `blockPerm` (with `sign_blockPerm = 1`), `pfaffianPoly F n`, `hafnianPoly F n`,
     `hafnianFullSymmPoly F n`, and `2t`-Pfaffian/Hafnian minors.
   - Proves zero-black-box disjoint-support linear independence of all `2t`-Pfaffians and
     `2t`-Hafnians over every `[Field F]`, giving `finrank = (2 * n).choose (2 * t)` and the
     even-binomial sum identity `∑ t ≤ n, (2 * n).choose (2 * t) = 2 ^ (2 * n - 1)` for `n ≥ 1`.
-/

set_option autoImplicit false

namespace PNP.Shafiei12ApolarIdealCore

open scoped BigOperators
open PNP.CaiChenLiCharNe2HessianCore
open PNP.Depth3HomogeneousCircuitAndPDCore

private theorem ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private theorem coeff_zero' {σ R : Type*} [CommSemiring R] (μ : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by simp

private theorem coeff_add' {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Helper: support of `Finsupp.mapDomain f μ` for injective `f` equals `μ.support.image f`. -/
theorem support_mapDomain_of_injective {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (μ : α →₀ ℕ) :
    (Finsupp.mapDomain f μ).support = μ.support.image f := by
  ext y
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hy
    by_cases hr : y ∈ Set.range f
    · rcases hr with ⟨x, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective hf] at hy
      exact ⟨x, hy, rfl⟩
    · exact absurd (Finsupp.mapDomain_of_notMem_range μ y hr) hy
  · rintro ⟨x, hx, rfl⟩
    rwa [Finsupp.mapDomain_apply_of_injective hf]

/-- Total degree via `Finsupp.weight 1` coincides with `Finsupp.degree`. -/
theorem weight_one_eq_degree {σ : Type*} (μ : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) μ = μ.degree := by
  change Finsupp.linearCombination ℕ (1 : σ → ℕ) μ = ∑ i ∈ μ.support, μ i
  rw [Finsupp.linearCombination_apply]
  simp [Finsupp.sum]

/-- `Finsupp.degree` is additive on `σ →₀ ℕ`. -/
theorem finsupp_degree_add {σ : Type*} (α β : σ →₀ ℕ) :
    (α + β).degree = α.degree + β.degree := by
  rw [← weight_one_eq_degree, ← weight_one_eq_degree, ← weight_one_eq_degree, map_add]

/-- `Finsupp.degree` of a single variable exponent `Finsupp.single i k` is `k`. -/
@[simp] theorem finsupp_degree_single {σ : Type*} (i : σ) (k : ℕ) :
    (Finsupp.single i k).degree = k := by
  rw [← weight_one_eq_degree, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

/-- `Finsupp.mapDomain f` preserves total degree on `σ →₀ ℕ`. -/
theorem finsupp_degree_mapDomain {σ τ : Type*} (f : σ → τ) (μ : σ →₀ ℕ) :
    (Finsupp.mapDomain f μ).degree = μ.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply]
  change (Finsupp.mapDomain f μ).sum (fun _ n => n) = μ.sum (fun _ n => n)
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

/-- A monomial `monomial α c` is homogeneous of degree `α.degree`. -/
theorem isHomogeneous_monomial_degree {σ R : Type*} [CommSemiring R]
    (α : σ →₀ ℕ) (c : R) :
    (MvPolynomial.monomial α c).IsHomogeneous α.degree := by
  classical
  intro μ hμ
  rw [MvPolynomial.coeff_monomial] at hμ
  split_ifs at hμ with hEq
  · subst hEq; exact weight_one_eq_degree α
  · exact absurd rfl hμ

/-- Variable renaming `MvPolynomial.rename f` preserves homogeneity of every degree `d`. -/
theorem isHomogeneous_rename {σ τ R : Type*} [CommSemiring R] (f : σ → τ) {d : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.rename f p).IsHomogeneous d := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  rw [MvPolynomial.rename_monomial]
  have hdeg : (Finsupp.mapDomain f μ).degree = d := by
    rw [finsupp_degree_mapDomain, ← weight_one_eq_degree]
    exact hp (MvPolynomial.mem_support_iff.mp hμ)
  simpa [hdeg] using isHomogeneous_monomial_degree (Finsupp.mapDomain f μ) (p.coeff μ)

/-! ## Section 1: Macaulay Contraction `◦`, Apolar Ideals & Hilbert Functions -/

/-- The Macaulay contraction pairing `g ◦ f` on `MvPolynomial σ R`: on monomials,
`X^α ◦ X^β = X^(β - α)` if `α ≤ β` pointwise and `0` otherwise, extended bilinearly. -/
noncomputable def contract {σ R : Type*} [CommSemiring R]
    (g f : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ α ∈ g.support, ∑ β ∈ f.support,
    if α ≤ β then MvPolynomial.monomial (β - α) (g.coeff α * f.coeff β) else 0

/-- Pointwise equivalence characterizing `Finsupp` subtraction on `σ →₀ ℕ`:
`α ≤ β ∧ β - α = γ ↔ β = α + γ`. -/
private theorem finsupp_le_and_tsub_eq_iff {σ : Type*} (α β γ : σ →₀ ℕ) :
    (α ≤ β ∧ β - α = γ) ↔ β = α + γ := by
  constructor
  · rintro ⟨hle, rfl⟩
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    have hi : α i ≤ β i := hle i
    omega
  · rintro rfl
    refine ⟨fun i => Nat.le_add_right (α i) (γ i), ?_⟩
    ext i
    simp only [Finsupp.tsub_apply, Finsupp.add_apply]
    omega

/-- Exact coefficient formula for Macaulay contraction:
`(contract g f).coeff γ = ∑ α ∈ g.support, g.coeff α * f.coeff (α + γ)`. -/
theorem coeff_contract {σ R : Type*} [CommSemiring R]
    (g f : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (contract g f).coeff γ = ∑ α ∈ g.support, g.coeff α * f.coeff (α + γ) := by
  classical
  unfold contract
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : α + γ ∈ f.support
  · rw [Finset.sum_eq_single (α + γ)]
    · have hle : α ≤ α + γ := fun i => Nat.le_add_right (α i) (γ i)
      have hsub : (α + γ) - α = γ := ((finsupp_le_and_tsub_eq_iff α (α + γ) γ).mpr rfl).2
      rw [ite_pos hle, hsub, MvPolynomial.coeff_monomial, ite_pos rfl]
    · intro β _ hne
      by_cases hle : α ≤ β
      · rw [ite_pos hle, MvPolynomial.coeff_monomial]
        have hsub : β - α ≠ γ := fun h => hne ((finsupp_le_and_tsub_eq_iff α β γ).mp ⟨hle, h⟩)
        rw [ite_neg hsub]
      · rw [ite_neg hle, coeff_zero']
    · intro habs; exact absurd hmem habs
  · have hf0 : f.coeff (α + γ) = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hf0, mul_zero]
    refine Finset.sum_eq_zero fun β hβ => ?_
    by_cases hle : α ≤ β
    · rw [ite_pos hle, MvPolynomial.coeff_monomial]
      have hsub : β - α ≠ γ := by
        intro h
        have hEq : β = α + γ := (finsupp_le_and_tsub_eq_iff α β γ).mp ⟨hle, h⟩
        exact hmem (hEq ▸ hβ)
      rw [ite_neg hsub]
    · rw [ite_neg hle, coeff_zero']

/-- Coefficient formula for `contract g f` summed over any finite superset `s ⊇ g.support`. -/
theorem coeff_contract_eq_sum_of_subset {σ R : Type*} [CommSemiring R]
    {g f : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)} (hs : g.support ⊆ s) (γ : σ →₀ ℕ) :
    (contract g f).coeff γ = ∑ α ∈ s, g.coeff α * f.coeff (α + γ) := by
  rw [coeff_contract]
  refine Finset.sum_subset hs fun α _ hnot => ?_
  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

/-- Contracting by `0` on the left yields `0`. -/
@[simp] theorem contract_zero_left {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    contract 0 f = 0 := by
  ext γ
  simp [coeff_contract]

/-- Contracting `0` on the right yields `0`. -/
@[simp] theorem contract_zero_right {σ R : Type*} [CommSemiring R] (g : MvPolynomial σ R) :
    contract g 0 = 0 := by
  ext γ
  simp [coeff_contract]

/-- Contracting by `1` acts as the identity. -/
@[simp] theorem contract_one_left {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    contract (1 : MvPolynomial σ R) f = f := by
  classical
  ext γ
  rw [coeff_contract_eq_sum_of_subset (s := {0})]
  · rw [Finset.sum_singleton, MvPolynomial.coeff_one, ite_pos rfl, one_mul, zero_add]
  · intro α hα
    rw [MvPolynomial.mem_support_iff] at hα
    rw [Finset.mem_singleton]
    by_contra hne
    rw [MvPolynomial.coeff_one, ite_neg (Ne.symm hne)] at hα
    exact hα rfl

/-- Contracting by a constant `C c` scales `f` by `c`. -/
@[simp] theorem contract_C_left {σ R : Type*} [CommSemiring R] (c : R) (f : MvPolynomial σ R) :
    contract (MvPolynomial.C c) f = c • f := by
  classical
  ext γ
  rw [coeff_contract_eq_sum_of_subset (s := {0})]
  · rw [Finset.sum_singleton, MvPolynomial.coeff_C, ite_pos rfl, zero_add,
      MvPolynomial.coeff_smul, smul_eq_mul]
  · intro α hα
    rw [MvPolynomial.mem_support_iff] at hα
    rw [Finset.mem_singleton]
    by_contra hne
    rw [MvPolynomial.coeff_C, ite_neg (Ne.symm hne)] at hα
    exact hα rfl

/-- Contracting by a monomial `monomial α c` shifts coefficients by `α` and scales by `c`. -/
theorem coeff_contract_monomial {σ R : Type*} [CommSemiring R]
    (α : σ →₀ ℕ) (c : R) (f : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (contract (MvPolynomial.monomial α c) f).coeff γ = c * f.coeff (α + γ) := by
  classical
  rw [coeff_contract_eq_sum_of_subset (s := {α})]
  · rw [Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_pos rfl]
  · exact MvPolynomial.support_monomial_subset

/-- Contracting by a single variable `X i` shifts coefficients by `Finsupp.single i 1`. -/
@[simp] theorem coeff_contract_X {σ R : Type*} [CommSemiring R]
    (i : σ) (f : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (contract (MvPolynomial.X i) f).coeff γ = f.coeff (Finsupp.single i 1 + γ) := by
  rw [MvPolynomial.X, coeff_contract_monomial, one_mul]

/-- Contraction is additive in the left argument. -/
theorem contract_add_left {σ R : Type*} [CommSemiring R]
    (g₁ g₂ f : MvPolynomial σ R) :
    contract (g₁ + g₂) f = contract g₁ f + contract g₂ f := by
  classical
  ext γ
  let s := g₁.support ∪ g₂.support
  have hs : (g₁ + g₂).support ⊆ s := MvPolynomial.support_add
  rw [coeff_add', coeff_contract_eq_sum_of_subset hs,
    coeff_contract_eq_sum_of_subset Finset.subset_union_left,
    coeff_contract_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_add', add_mul]

/-- Contraction is additive in the right argument. -/
theorem contract_add_right {σ R : Type*} [CommSemiring R]
    (g f₁ f₂ : MvPolynomial σ R) :
    contract g (f₁ + f₂) = contract g f₁ + contract g f₂ := by
  ext γ
  simp only [coeff_add', coeff_contract, ← Finset.sum_add_distrib, mul_add]

/-- Contraction is homogeneous in the left scalar argument. -/
theorem contract_smul_left {σ R : Type*} [CommSemiring R]
    (c : R) (g f : MvPolynomial σ R) :
    contract (c • g) f = c • contract g f := by
  ext γ
  rw [MvPolynomial.coeff_smul, coeff_contract_eq_sum_of_subset (s := g.support), coeff_contract,
    smul_eq_mul, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]
  · exact MvPolynomial.support_smul

/-- Contraction is homogeneous in the right scalar argument. -/
theorem contract_smul_right {σ R : Type*} [CommSemiring R]
    (c : R) (g f : MvPolynomial σ R) :
    contract g (c • f) = c • contract g f := by
  ext γ
  simp only [MvPolynomial.coeff_smul, coeff_contract, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

/-- Contraction respects negation on the left. -/
theorem contract_neg_left {σ R : Type*} [CommRing R] (g f : MvPolynomial σ R) :
    contract (-g) f = -contract g f := by
  rw [← neg_one_smul R g, contract_smul_left, neg_one_smul]

/-- Contraction respects subtraction on the left. -/
theorem contract_sub_left {σ R : Type*} [CommRing R] (g₁ g₂ f : MvPolynomial σ R) :
    contract (g₁ - g₂) f = contract g₁ f - contract g₂ f := by
  rw [sub_eq_add_neg, contract_add_left, contract_neg_left, ← sub_eq_add_neg]

/-- Contraction distributes over finite sums in the left argument. -/
theorem contract_sum_left {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → MvPolynomial σ R) (f : MvPolynomial σ R) :
    contract (∑ i ∈ s, g i) f = ∑ i ∈ s, contract (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, contract_add_left, ih]

/-- Contraction distributes over finite sums in the right argument. -/
theorem contract_sum_right {σ ι R : Type*} [CommSemiring R]
    (g : MvPolynomial σ R) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    contract g (∑ i ∈ s, f i) = ∑ i ∈ s, contract g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, contract_add_right, ih]

/-- **Ring-Action Law for Contraction (`contract_mul`):**
`(g * h) ◦ f = g ◦ (h ◦ f)` over every commutative semiring `R`. -/
theorem contract_mul {σ R : Type*} [CommSemiring R]
    (g h f : MvPolynomial σ R) :
    contract (g * h) f = contract g (contract h f) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial α c =>
      induction h using MvPolynomial.induction_on' with
      | monomial β d =>
          ext γ
          rw [MvPolynomial.monomial_mul_monomial, coeff_contract_monomial, coeff_contract_monomial,
            coeff_contract_monomial, mul_assoc]
          congr 2
          rw [← add_assoc, add_comm α β, add_assoc]
      | add h₁ h₂ ih₁ ih₂ =>
          rw [mul_add, contract_add_left, contract_add_left, contract_add_right, ih₁, ih₂]
  | add g₁ g₂ ih₁ ih₂ =>
      rw [add_mul, contract_add_left, contract_add_left, ih₁, ih₂]

/-- Contraction with `MvPolynomial.C c * g` factors out the scalar `c`. -/
theorem contract_C_mul_left {σ R : Type*} [CommSemiring R]
    (c : R) (g f : MvPolynomial σ R) :
    contract (MvPolynomial.C c * g) f = c • contract g f := by
  rw [← MvPolynomial.smul_eq_C_mul, contract_smul_left]

/-- Contraction of homogeneous forms: if `g` is homogeneous of degree `k` and `f` is homogeneous
of degree `d`, then `contract g f` is homogeneous of degree `d - k`. -/
theorem contract_isHomogeneous {σ R : Type*} [CommSemiring R] {k d : ℕ}
    {g f : MvPolynomial σ R} (hg : g.IsHomogeneous k) (hf : f.IsHomogeneous d) :
    (contract g f).IsHomogeneous (d - k) := by
  intro γ hγ
  rw [coeff_contract] at hγ
  have hex : ∃ α ∈ g.support, g.coeff α * f.coeff (α + γ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hγ (Finset.sum_eq_zero hall)
  rcases hex with ⟨α, hα, hne⟩
  have hgα : g.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hfαγ : f.coeff (α + γ) ≠ 0 := right_ne_zero_of_mul hne
  have hdegα : α.degree = k := (weight_one_eq_degree α).symm.trans (hg hgα)
  have hdegαγ : (α + γ).degree = d := (weight_one_eq_degree (α + γ)).symm.trans (hf hfαγ)
  rw [finsupp_degree_add, hdegα] at hdegαγ
  rw [weight_one_eq_degree]
  omega

/-- Contracting a homogeneous degree-`d` polynomial by a homogeneous degree-`k` operator with
`d < k` yields `0`. -/
theorem contract_eq_zero_of_lt {σ R : Type*} [CommSemiring R] {k d : ℕ}
    {g f : MvPolynomial σ R} (hg : g.IsHomogeneous k) (hf : f.IsHomogeneous d) (hlt : d < k) :
    contract g f = 0 := by
  ext γ
  rw [coeff_contract, coeff_zero']
  refine Finset.sum_eq_zero fun α hα => ?_
  have hdegα : α.degree = k :=
    (weight_one_eq_degree α).symm.trans (hg (MvPolynomial.mem_support_iff.mp hα))
  have hf0 : f.coeff (α + γ) = 0 := by
    by_contra hne
    have hdegαγ : (α + γ).degree = d := (weight_one_eq_degree (α + γ)).symm.trans (hf hne)
    rw [finsupp_degree_add, hdegα] at hdegαγ
    omega
  rw [hf0, mul_zero]

/-- **Definition 1.1 (`apolarIdeal`):** The apolar (Macaulay annihilator) ideal
`Ann(f) = { g ∈ S | g ◦ f = 0 }` of `f` in `MvPolynomial σ R`. -/
noncomputable def apolarIdeal {σ R : Type*} [CommRing R]
    (f : MvPolynomial σ R) : Ideal (MvPolynomial σ R) where
  carrier := { g | contract g f = 0 }
  add_mem' {a b} ha hb := by
    change contract (a + b) f = 0
    rw [contract_add_left, ha, hb, add_zero]
  zero_mem' := contract_zero_left f
  smul_mem' c {x} hx := by
    change contract (c * x) f = 0
    rw [contract_mul, hx, contract_zero_right]

/-- Membership characterization for `apolarIdeal f`. -/
@[simp] theorem mem_apolarIdeal {σ R : Type*} [CommRing R]
    {f g : MvPolynomial σ R} :
    g ∈ apolarIdeal f ↔ contract g f = 0 := Iff.rfl

/-- Contraction commutes with taking homogeneous components when `f` is homogeneous of degree `d`. -/
theorem coeff_contract_homogeneousComponent {σ R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (g : MvPolynomial σ R)
    (γ : σ →₀ ℕ) (hγ : γ.degree ≤ d) :
    (contract g f).coeff γ =
      (contract (MvPolynomial.homogeneousComponent (d - γ.degree) g) f).coeff γ := by
  classical
  rw [coeff_contract, coeff_contract_eq_sum_of_subset (s := g.support)]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hdeg : α.degree = d - γ.degree
    · rw [ite_pos hdeg]
    · rw [ite_neg hdeg, zero_mul]
      have hf0 : f.coeff (α + γ) = 0 := by
        by_contra hne
        have hsum : (α + γ).degree = d := (weight_one_eq_degree (α + γ)).symm.trans (hf hne)
        rw [finsupp_degree_add] at hsum
        exact hdeg (by omega)
      rw [hf0, mul_zero]
  · intro α hα
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
    split_ifs at hα
    · exact MvPolynomial.mem_support_iff.mpr hα
    · exact absurd rfl hα

/-- Homogeneity of `apolarIdeal f`: when `f` is homogeneous of degree `d`, a polynomial `g` lies
in `apolarIdeal f` iff every homogeneous component of `g` lies in `apolarIdeal f`. -/
theorem mem_apolarIdeal_iff_homogeneousComponent {σ R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (g : MvPolynomial σ R) :
    g ∈ apolarIdeal f ↔ ∀ k : ℕ, MvPolynomial.homogeneousComponent k g ∈ apolarIdeal f := by
  constructor
  · intro hg k
    rw [mem_apolarIdeal] at hg ⊢
    ext γ
    rw [coeff_zero']
    by_cases hdeg : γ.degree ≤ d
    · by_cases hk : k = d - γ.degree
      · subst hk
        rw [← coeff_contract_homogeneousComponent hf g γ hdeg, hg, coeff_zero']
      · have hhom := contract_isHomogeneous
          (MvPolynomial.homogeneousComponent_isHomogeneous k g) hf
        by_contra hne
        have hγd : γ.degree = d - k := (weight_one_eq_degree γ).symm.trans (hhom hne)
        have hkd : k ≤ d := by
          by_contra hgt
          have hz := contract_eq_zero_of_lt
            (MvPolynomial.homogeneousComponent_isHomogeneous k g) hf (by omega)
          rw [hz, coeff_zero'] at hne
          exact hne rfl
        exact hk (by omega)
    · have hhom := contract_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous k g) hf
      by_contra hne
      have hγd : γ.degree = d - k := (weight_one_eq_degree γ).symm.trans (hhom hne)
      omega
  · intro hall
    rw [← MvPolynomial.sum_homogeneousComponent g]
    exact Ideal.sum_mem _ fun k _ => hall k

/-- Criterion for equality `apolarIdeal f = I` when `f` is homogeneous: if `I ≤ apolarIdeal f`
and every homogeneous annihilator of `f` lies in `I`, then `apolarIdeal f = I`. -/
theorem apolarIdeal_eq_of_homogeneous {σ R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (I : Ideal (MvPolynomial σ R))
    (hle : I ≤ apolarIdeal f)
    (hge : ∀ (k : ℕ) (h : MvPolynomial σ R), h.IsHomogeneous k → h ∈ apolarIdeal f → h ∈ I) :
    apolarIdeal f = I := by
  apply le_antisymm _ hle
  intro g hg
  rw [← MvPolynomial.sum_homogeneousComponent g]
  refine Ideal.sum_mem I fun k _ => hge k _
    (MvPolynomial.homogeneousComponent_isHomogeneous k g)
    ((mem_apolarIdeal_iff_homogeneousComponent hf g).mp hg k)

/-- **Remark 1.4:** For homogeneous `f` of degree `d` and `k ≤ d`, a homogeneous operator `h` of
degree `k` annihilates `f` iff `h` annihilates every `(d - k)`-th contraction `g ◦ f` (`g`
homogeneous of degree `d - k`). -/
theorem mem_apolarIdeal_iff_contract_range {σ R : Type*} [CommRing R] {d k : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (_hk : k ≤ d)
    {h : MvPolynomial σ R} (hh : h.IsHomogeneous k) :
    h ∈ apolarIdeal f ↔
      ∀ g : MvPolynomial σ R, g.IsHomogeneous (d - k) → contract h (contract g f) = 0 := by
  constructor
  · intro hh0 g _
    rw [← contract_mul, mul_comm, contract_mul, mem_apolarIdeal.mp hh0, contract_zero_right]
  · intro hall
    rw [mem_apolarIdeal]
    ext γ
    rw [coeff_zero']
    by_cases hγ : γ.degree = d - k
    · have hmon : (MvPolynomial.monomial γ (1 : R)).IsHomogeneous (d - k) := by
        simpa [hγ] using isHomogeneous_monomial_degree γ (1 : R)
      have h0 := hall (MvPolynomial.monomial γ 1) hmon
      rw [← contract_mul, mul_comm, contract_mul] at h0
      have hc := congrArg (fun p : MvPolynomial σ R => p.coeff 0) h0
      rw [coeff_contract_monomial, one_mul, add_zero, coeff_zero'] at hc
      exact hc
    · by_contra hne
      have hhom := contract_isHomogeneous hh hf
      exact hγ ((weight_one_eq_degree γ).symm.trans (hhom hne))

/-- Explicit finite set of exponent vectors `μ : σ →₀ ℕ` of total degree `k`. -/
noncomputable def degreeMonomials (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) :
    Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset fun _ : σ => Finset.range (k + 1)).image
    (Finsupp.equivFunOnFinite.symm)).filter (fun μ => μ.degree = k)

/-- Membership in `degreeMonomials σ k` is equivalent to `μ.degree = k`. -/
@[simp] theorem mem_degreeMonomials {σ : Type*} [Fintype σ] [DecidableEq σ]
    {k : ℕ} {μ : σ →₀ ℕ} :
    μ ∈ degreeMonomials σ k ↔ μ.degree = k := by
  unfold degreeMonomials
  simp only [Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hdeg
    refine ⟨⟨(μ : σ → ℕ), ?_, by ext i; simp⟩, hdeg⟩
    intro i
    have hle : μ i ≤ μ.degree := by
      by_cases hi : i ∈ μ.support
      · exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    omega

/-- The family of degree-`k` monomials `{ monomial μ 1 | μ ∈ degreeMonomials σ k }` is
`F`-linearly independent over any field `F`. -/
theorem linearIndependent_degreeMonomials (σ F : Type*) [Fintype σ] [DecidableEq σ] [Field F]
    (k : ℕ) :
    LinearIndependent F
      (fun μ : degreeMonomials σ k => (MvPolynomial.monomial μ.1 (1 : F))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc μ
  have h0 := congrArg (fun p : MvPolynomial σ F => p.coeff μ.1) hc
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
    coeff_zero', smul_eq_mul, mul_ite, mul_one, mul_zero] at h0
  rw [Finset.sum_eq_single μ] at h0
  · simpa using h0
  · intro ν _ hne
    have hval : ν.1 ≠ μ.1 := fun h => hne (Subtype.ext h)
    rw [ite_neg hval]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- Every degree-`k` homogeneous polynomial lies in the `F`-span of
`{ monomial μ 1 | μ.degree = k }`. -/
theorem homogeneousSubmodule_eq_span_degreeMonomials (σ F : Type*)
    [Fintype σ] [DecidableEq σ] [Field F] (k : ℕ) :
    MvPolynomial.homogeneousSubmodule σ F k =
      Submodule.span F (Set.range fun μ : degreeMonomials σ k => MvPolynomial.monomial μ.1 (1 : F)) := by
  apply le_antisymm
  · intro p hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [MvPolynomial.as_sum p]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hdeg : μ.degree = k := (weight_one_eq_degree μ).symm.trans
      (hp (MvPolynomial.mem_support_iff.mp hμ))
    have hsmul : MvPolynomial.monomial μ (p.coeff μ) =
        p.coeff μ • MvPolynomial.monomial μ (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, mem_degreeMonomials.mpr hdeg⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨μ, hμ⟩, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule]
    simpa [mem_degreeMonomials.mp hμ] using isHomogeneous_monomial_degree μ (1 : F)

/-- Finite-dimensionality of `MvPolynomial.homogeneousSubmodule σ F k`. -/
theorem finite_homogeneousSubmodule (σ F : Type*) [Fintype σ] [DecidableEq σ] [Field F] (k : ℕ) :
    Module.Finite F (MvPolynomial.homogeneousSubmodule σ F k) := by
  rw [homogeneousSubmodule_eq_span_degreeMonomials]
  exact Module.Finite.span_of_finite F (Set.finite_range _)

/-- Dimension of `MvPolynomial.homogeneousSubmodule σ F k` equals `(degreeMonomials σ k).card`. -/
theorem finrank_homogeneousSubmodule (σ F : Type*) [Fintype σ] [DecidableEq σ] [Field F] (k : ℕ) :
    Module.finrank F (MvPolynomial.homogeneousSubmodule σ F k) = (degreeMonomials σ k).card := by
  rw [homogeneousSubmodule_eq_span_degreeMonomials,
    finrank_span_eq_card (linearIndependent_degreeMonomials σ F k), Fintype.card_coe]

/-- Canonical bijection map sending an unordered pair `s(x, y) : Sym2 σ` to the degree-2
exponent vector `Finsupp.single x 1 + Finsupp.single y 1`. -/
noncomputable def sym2ToMono {σ : Type*} : Sym2 σ → (σ →₀ ℕ) :=
  Sym2.lift ⟨fun x y => Finsupp.single x 1 + Finsupp.single y 1, fun _ _ => add_comm _ _⟩

/-- Every image of `sym2ToMono` has total degree `2`. -/
theorem sym2ToMono_degree {σ : Type*} (p : Sym2 σ) : (sym2ToMono p).degree = 2 := by
  induction p using Sym2.ind with
  | _ x y =>
      change (Finsupp.single x 1 + Finsupp.single y 1).degree = 2
      rw [finsupp_degree_add, finsupp_degree_single, finsupp_degree_single]

/-- `sym2ToMono` is injective on `Sym2 σ`. -/
theorem sym2ToMono_injective {σ : Type*} : Function.Injective (sym2ToMono (σ := σ)) := by
  classical
  intro p₁ p₂ hp
  induction p₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction p₂ using Sym2.ind with
    | _ x₂ y₂ =>
      change (Finsupp.single x₁ (1 : ℕ) + Finsupp.single y₁ 1 : σ →₀ ℕ) =
        Finsupp.single x₂ 1 + Finsupp.single y₂ 1 at hp
      have hx₁ : (Finsupp.single x₂ (1 : ℕ) + Finsupp.single y₂ 1 : σ →₀ ℕ) x₁ ≠ 0 := by
        rw [← hp, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      rw [Finsupp.add_apply] at hx₁
      by_cases h12 : x₁ = x₂
      · subst h12
        have hy : Finsupp.single y₁ (1 : ℕ) = Finsupp.single y₂ 1 := add_left_cancel hp
        have hy_eq : y₁ = y₂ := by
          have := congrArg (fun f : σ →₀ ℕ => f y₁) hy
          simp only [Finsupp.single_eq_same] at this
          by_contra hne
          rw [Finsupp.single_eq_of_ne hne] at this
          omega
        subst hy_eq
        rfl
      · have h1y : x₁ = y₂ := by
          by_contra hne
          rw [Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne hne] at hx₁
          exact hx₁ rfl
        subst h1y
        rw [add_comm (Finsupp.single x₂ (1 : ℕ))] at hp
        have hy : Finsupp.single y₁ (1 : ℕ) = Finsupp.single x₂ 1 := add_left_cancel hp
        have hy_eq : y₁ = x₂ := by
          have := congrArg (fun f : σ →₀ ℕ => f y₁) hy
          simp only [Finsupp.single_eq_same] at this
          by_contra hne
          rw [Finsupp.single_eq_of_ne hne] at this
          omega
        subst hy_eq
        exact Sym2.eq_swap

/-- Every degree-`2` exponent vector arises from `sym2ToMono`. -/
theorem exists_sym2ToMono_of_degree_two {σ : Type*} {μ : σ →₀ ℕ} (hμ : μ.degree = 2) :
    ∃ p : Sym2 σ, sym2ToMono p = μ := by
  classical
  have hne : μ.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : μ.degree = 0 := by simp [Finsupp.degree_apply, h]
    omega
  obtain ⟨x, hx⟩ := hne
  have hxpos : 1 ≤ μ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  let μ' : σ →₀ ℕ := μ - Finsupp.single x 1
  have hle : Finsupp.single x 1 ≤ μ := by
    intro z
    by_cases hz : z = x
    · subst hz; simpa using hxpos
    · simp [Finsupp.single_eq_of_ne hz]
  have hadd : Finsupp.single x 1 + μ' = μ := by
    ext z
    simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply]
    have := hle z
    omega
  have hdeg' : μ'.degree = 1 := by
    have := congrArg Finsupp.degree hadd
    rw [finsupp_degree_add, finsupp_degree_single, hμ] at this
    omega
  have hne' : μ'.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : μ'.degree = 0 := by simp [Finsupp.degree_apply, h]
    omega
  obtain ⟨y, hy⟩ := hne'
  have hypos : 1 ≤ μ' y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
  have hμ'_eq : μ' = Finsupp.single y 1 := by
    ext z
    by_cases hz : z = y
    · subst hz
      have hle1 : μ' z ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => μ' j) (fun _ _ => Nat.zero_le _) hy
        change μ' z ≤ μ'.degree at this
        omega
      simp only [Finsupp.single_eq_same]
      omega
    · simp only [Finsupp.single_eq_of_ne hz]
      by_contra hnz
      have hz_mem : z ∈ μ'.support := Finsupp.mem_support_iff.mpr hnz
      have hsub : ({y, z} : Finset σ) ⊆ μ'.support := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hsum : ∑ w ∈ ({y, z} : Finset σ), μ' w ≤ ∑ w ∈ μ'.support, μ' w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hz)] at hsum
      change μ' y + μ' z ≤ μ'.degree at hsum
      have : 1 ≤ μ' z := Nat.pos_of_ne_zero hnz
      omega
  refine ⟨s(x, y), ?_⟩
  change Finsupp.single x 1 + Finsupp.single y 1 = μ
  rw [← hμ'_eq, hadd]

/-- Exact cardinality of `degreeMonomials σ 2`: `(Fintype.card σ + 1).choose 2`. -/
theorem card_degreeMonomials_two (σ : Type*) [Fintype σ] [DecidableEq σ] :
    (degreeMonomials σ 2).card = (Fintype.card σ + 1).choose 2 := by
  have hbij : (Finset.univ : Finset (Sym2 σ)).card = (degreeMonomials σ 2).card := by
    refine Finset.card_bij (fun p _ => sym2ToMono p) ?_ ?_ ?_
    · intro p _; exact mem_degreeMonomials.mpr (sym2ToMono_degree p)
    · intro p₁ _ p₂ _ h; exact sym2ToMono_injective h
    · intro μ hμ
      obtain ⟨p, hp⟩ := exists_sym2ToMono_of_degree_two (mem_degreeMonomials.mp hμ)
      exact ⟨p, Finset.mem_univ p, hp⟩
  rw [← hbij, Finset.card_univ, Sym2.card]

/-- Linear map implementing degree-`k` contraction `g ↦ g ◦ f` on `homogeneousSubmodule σ F k`. -/
noncomputable def contractHom {σ : Type*} (F : Type*) [Field F] (k : ℕ)
    (f : MvPolynomial σ F) :
    MvPolynomial.homogeneousSubmodule σ F k →ₗ[F] MvPolynomial σ F where
  toFun g := contract g.1 f
  map_add' g₁ g₂ := contract_add_left g₁.1 g₂.1 f
  map_smul' c g := contract_smul_left c g.1 f

/-- The degree-`k` contraction image subspace `S_k ◦ f ⊆ MvPolynomial σ F`. -/
noncomputable def contractSpace {σ : Type*} (F : Type*) [Field F] (k : ℕ)
    (f : MvPolynomial σ F) : Submodule F (MvPolynomial σ F) :=
  LinearMap.range (contractHom F k f)

/-- The degree-`k` homogeneous annihilator subspace `(Ann f)_k ≤ homogeneousSubmodule σ F k`. -/
noncomputable def annHomog {σ : Type*} (F : Type*) [Field F] (k : ℕ)
    (f : MvPolynomial σ F) : Submodule F (MvPolynomial.homogeneousSubmodule σ F k) :=
  LinearMap.ker (contractHom F k f)

/-- The degree-`k` Hilbert function `H(S / Ann(f))_k = dim_F (S_k / (Ann f)_k)`. -/
noncomputable def hilbertFunc {σ : Type*} (F : Type*) [Field F]
    (f : MvPolynomial σ F) (k : ℕ) : ℕ :=
  Module.finrank F (MvPolynomial.homogeneousSubmodule σ F k ⧸ annHomog F k f)

/-- Membership characterization for `contractSpace F k f`. -/
theorem mem_contractSpace_iff {σ : Type*} {F : Type*} [Field F] {k : ℕ}
    {f p : MvPolynomial σ F} :
    p ∈ contractSpace F k f ↔ ∃ g : MvPolynomial σ F, g.IsHomogeneous k ∧ contract g f = p := by
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g, (MvPolynomial.mem_homogeneousSubmodule k g).mp hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, (MvPolynomial.mem_homogeneousSubmodule k g).mpr hg⟩, rfl⟩

/-- `contractSpace F k f` is finite-dimensional whenever `σ` is finite. -/
theorem finite_contractSpace {σ : Type*} [Fintype σ] [DecidableEq σ] (F : Type*) [Field F]
    (k : ℕ) (f : MvPolynomial σ F) :
    Module.Finite F (contractSpace F k f) := by
  have : Module.Finite F (MvPolynomial.homogeneousSubmodule σ F k) :=
    finite_homogeneousSubmodule σ F k
  exact Module.Finite.range (contractHom F k f)

/-- **First Isomorphism Identity for the Hilbert Function:**
`hilbertFunc F f k = Module.finrank F (contractSpace F k f)`. -/
theorem hilbertFunc_eq_finrank_contractSpace {σ : Type*} (F : Type*) [Field F]
    (f : MvPolynomial σ F) (k : ℕ) :
    hilbertFunc F f k = Module.finrank F (contractSpace F k f) := by
  unfold hilbertFunc annHomog contractSpace
  exact (LinearMap.quotKerEquivRange (contractHom F k f)).finrank_eq

/-- **Rank-Nullity for Apolarity (`Remark 1.2`):**
`dim_F (Ann f)_k + H(S / Ann f)_k = dim_F S_k = (degreeMonomials σ k).card`. -/
theorem finrank_annHomog_add_hilbertFunc {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Type*) [Field F] (f : MvPolynomial σ F) (k : ℕ) :
    Module.finrank F (annHomog F k f) + hilbertFunc F f k = (degreeMonomials σ k).card := by
  have : Module.Finite F (MvPolynomial.homogeneousSubmodule σ F k) :=
    finite_homogeneousSubmodule σ F k
  rw [hilbertFunc_eq_finrank_contractSpace, ← finrank_homogeneousSubmodule σ F k, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (contractHom F k f)

/-- Every element of `contractSpace F k f` is homogeneous of degree `d - k` when `f` has degree `d`. -/
private theorem isHomogeneous_of_mem_contractSpace {σ : Type*} {F : Type*} [Field F] {d k : ℕ}
    {f p : MvPolynomial σ F} (hf : f.IsHomogeneous d) (hp : p ∈ contractSpace F k f) :
    p.IsHomogeneous (d - k) := by
  rcases mem_contractSpace_iff.mp hp with ⟨g, hg, rfl⟩
  exact contract_isHomogeneous hg hf

/-- Any polynomial lying in `⨆ k ∈ s, contractSpace F k f` has zero coefficient at any degree
outside `{ d - k | k ∈ s }`. -/
private theorem coeff_eq_zero_of_mem_biSup_contractSpace {σ : Type*} {F : Type*} [Field F] {d : ℕ}
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) (s : Finset ℕ)
    {p : MvPolynomial σ F} (hp : p ∈ ⨆ k ∈ s, contractSpace F k f)
    {γ : σ →₀ ℕ} (hγ : ∀ k ∈ s, γ.degree ≠ d - k) :
    p.coeff γ = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
      have hbot : (⨆ k ∈ (∅ : Finset ℕ), contractSpace F k f) = ⊥ := by simp
      rw [hbot, Submodule.mem_bot] at hp
      simp [hp]
  | insert a s ha ih =>
      have hsup : (⨆ k ∈ insert a s, contractSpace F k f) =
          contractSpace F a f ⊔ ⨆ k ∈ s, contractSpace F k f := by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
      rw [hsup, Submodule.mem_sup] at hp
      rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      rw [coeff_add']
      have h1 : p₁.coeff γ = 0 := by
        by_contra hne
        have hhom := isHomogeneous_of_mem_contractSpace hf hp₁ hne
        exact hγ a (Finset.mem_insert_self a s) ((weight_one_eq_degree γ).symm.trans hhom)
      have h2 : p₂.coeff γ = 0 := ih hp₂ fun k hk => hγ k (Finset.mem_insert_of_mem hk)
      rw [h1, h2, add_zero]

/-- Direct-sum finrank additivity for finite suprema of contraction spaces of distinct degrees `≤ d`. -/
private theorem finrank_biSup_contractSpace {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Type*) [Field F] {d : ℕ} {f : MvPolynomial σ F} (hf : f.IsHomogeneous d)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ d) :
    Module.Finite F (↥(⨆ k ∈ s, contractSpace F k f)) ∧
      Module.finrank F (↥(⨆ k ∈ s, contractSpace F k f)) =
        ∑ k ∈ s, hilbertFunc F f k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hbot : (⨆ k ∈ (∅ : Finset ℕ), contractSpace F k f) = ⊥ := by simp
      rw [hbot]
      refine ⟨inferInstance, by simp⟩
  | insert a s ha ih =>
      have hsup : (⨆ k ∈ insert a s, contractSpace F k f) =
          contractSpace F a f ⊔ ⨆ k ∈ s, contractSpace F k f := by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
      have ha_le : a ≤ d := hs a (Finset.mem_insert_self a s)
      have hs_le : ∀ k ∈ s, k ≤ d := fun k hk => hs k (Finset.mem_insert_of_mem hk)
      obtain ⟨hfin_s, hdim_s⟩ := ih hs_le
      have : Module.Finite F (contractSpace F a f) := finite_contractSpace F a f
      have : Module.Finite F (↥(⨆ k ∈ s, contractSpace F k f)) := hfin_s
      have hinf : contractSpace F a f ⊓ (⨆ k ∈ s, contractSpace F k f) = ⊥ := by
        rw [eq_bot_iff]
        intro p ⟨hp1, hp2⟩
        rw [Submodule.mem_bot]
        ext γ
        rw [coeff_zero']
        by_cases hγ : γ.degree = d - a
        · refine coeff_eq_zero_of_mem_biSup_contractSpace hf s hp2 fun k hk => ?_
          have hk_le : k ≤ d := hs_le k hk
          have hne : k ≠ a := fun h => ha (h ▸ hk)
          omega
        · by_contra hne
          have hhom := isHomogeneous_of_mem_contractSpace hf hp1 hne
          exact hγ ((weight_one_eq_degree γ).symm.trans hhom)
      rw [hsup]
      refine ⟨inferInstance, ?_⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (contractSpace F a f) (⨆ k ∈ s, contractSpace F k f)
      rw [hinf, finrank_bot, add_zero] at hadd
      rw [hadd, Finset.sum_insert ha, ← hilbertFunc_eq_finrank_contractSpace, hdim_s]

/-- **Artinian Apolar Algebra Total Dimension Theorem (`finrank_quotient_apolarIdeal`):**
For every homogeneous polynomial `f` of degree `d` over `[Field F]`, the quotient algebra
`S / Ann(f)` is finite-dimensional over `F` of dimension equal to the sum of its Hilbert function
`∑ k ∈ Finset.range (d + 1), hilbertFunc F f k`. -/
theorem finrank_quotient_apolarIdeal {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : Type*) [Field F] {d : ℕ} {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) :
    Module.Finite F (MvPolynomial σ F ⧸ apolarIdeal f) ∧
      Module.finrank F (MvPolynomial σ F ⧸ apolarIdeal f) =
        ∑ k ∈ Finset.range (d + 1), hilbertFunc F f k := by
  let S_range : Submodule F (MvPolynomial σ F) :=
    ⨆ k ∈ Finset.range (d + 1), contractSpace F k f
  have hmem_range : ∀ g : MvPolynomial σ F, contract g f ∈ S_range := by
    intro g
    rw [← MvPolynomial.sum_homogeneousComponent g, contract_sum_left]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hkd : k ≤ d
    · refine Submodule.mem_iSup_of_mem k ?_
      refine Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega)) ?_
      exact mem_contractSpace_iff.mpr
        ⟨MvPolynomial.homogeneousComponent k g,
          MvPolynomial.homogeneousComponent_isHomogeneous k g, rfl⟩
    · rw [contract_eq_zero_of_lt (MvPolynomial.homogeneousComponent_isHomogeneous k g) hf
        (by omega)]
      exact Submodule.zero_mem _
  let Φ : MvPolynomial σ F →ₗ[F] S_range :=
    { toFun := fun g => ⟨contract g f, hmem_range g⟩
      map_add' := fun g₁ g₂ => Subtype.ext (contract_add_left g₁ g₂ f)
      map_smul' := fun c g => Subtype.ext (contract_smul_left c g f) }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨p, hp⟩
    have hle : S_range ≤ LinearMap.range
        ({ toFun := fun g => contract g f
           map_add' := fun g₁ g₂ => contract_add_left g₁ g₂ f
           map_smul' := fun c g => contract_smul_left c g f } :
          MvPolynomial σ F →ₗ[F] MvPolynomial σ F) := by
      refine iSup₂_le fun k _ => ?_
      rintro _ ⟨⟨g, _⟩, rfl⟩
      exact ⟨g, rfl⟩
    rcases hle hp with ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩
  have hker : ∀ g : MvPolynomial σ F, g ∈ apolarIdeal f → Φ g = 0 := by
    intro g hg; exact Subtype.ext hg
  let liftF : (MvPolynomial σ F ⧸ apolarIdeal f) →ₗ[F] S_range :=
    { toFun := Quotient.lift Φ (fun a b hab => by
        have hsub : a - b ∈ apolarIdeal f := (Submodule.quotientRel_def (apolarIdeal f)).mp hab
        have h0 : Φ a - Φ b = 0 := by
          rw [← map_sub]; exact hker (a - b) hsub
        exact sub_eq_zero.mp h0)
      map_add' := fun x y => Quotient.inductionOn₂' x y (fun a b => map_add Φ a b)
      map_smul' := fun c x => Quotient.inductionOn' x (fun a => by
        change Φ (c • a) = c • Φ a
        exact Subtype.ext (contract_smul_left c a f)) }
  have hbij : Function.Bijective liftF := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun a b h => ?_) hxy
      have hmem : a - b ∈ apolarIdeal f := by
        rw [mem_apolarIdeal, contract_sub_left]
        exact sub_eq_zero.mpr (congrArg Subtype.val h)
      exact Quotient.sound' ((Submodule.quotientRel_def (apolarIdeal f)).mpr hmem)
    · intro y
      rcases hΦ_surj y with ⟨g, rfl⟩
      exact ⟨Ideal.Quotient.mk (apolarIdeal f) g, rfl⟩
  let e : (MvPolynomial σ F ⧸ apolarIdeal f) ≃ₗ[F] S_range :=
    LinearEquiv.ofBijective liftF hbij
  obtain ⟨hfinR, hdimR⟩ := finrank_biSup_contractSpace F hf (Finset.range (d + 1))
    (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have : Module.Finite F S_range := hfinR
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans hdimR⟩

/-- Variable renaming along an equivalence `e : σ ≃ τ` commutes with Macaulay contraction. -/
theorem contract_rename {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) (g f : MvPolynomial σ R) :
    contract (MvPolynomial.rename e g) (MvPolynomial.rename e f) =
      MvPolynomial.rename e (contract g f) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial α c =>
      ext γ
      let γ' : σ →₀ ℕ := Finsupp.mapDomain e.symm γ
      have hmapγ : Finsupp.mapDomain e γ' = γ := by
        change Finsupp.mapDomain e (Finsupp.mapDomain e.symm γ) = γ
        rw [← Finsupp.mapDomain_comp, show (e ∘ e.symm : τ → τ) = id from funext e.apply_symm_apply,
          Finsupp.mapDomain_id]
      rw [MvPolynomial.rename_monomial, coeff_contract_monomial, ← hmapγ,
        ← Finsupp.mapDomain_add, MvPolynomial.coeff_rename_mapDomain _ e.injective,
        MvPolynomial.coeff_rename_mapDomain _ e.injective, coeff_contract_monomial]
  | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, contract_add_left, contract_add_left, map_add, ih₁, ih₂]

/-- Renaming variables by an equivalence preserves the Hilbert function identically. -/
theorem hilbertFunc_rename {σ τ : Type*} {F : Type*} [Field F]
    (e : σ ≃ τ) (f : MvPolynomial σ F) (k : ℕ) :
    hilbertFunc F (MvPolynomial.rename e f) k = hilbertFunc F f k := by
  rw [hilbertFunc_eq_finrank_contractSpace, hilbertFunc_eq_finrank_contractSpace]
  let φ : MvPolynomial σ F ≃ₗ[F] MvPolynomial τ F := (MvPolynomial.renameEquiv F e).toLinearEquiv
  have himg : (contractSpace F k f).map φ.toLinearMap =
      contractSpace F k (MvPolynomial.rename e f) := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rcases mem_contractSpace_iff.mp hp with ⟨g, hg, rfl⟩
      refine mem_contractSpace_iff.mpr ⟨MvPolynomial.rename e g, ?_, contract_rename e g f⟩
      exact isHomogeneous_rename e hg
    · intro p hp
      rcases mem_contractSpace_iff.mp hp with ⟨g, hg, rfl⟩
      refine ⟨contract (MvPolynomial.rename e.symm g) f, ?_, ?_⟩
      · exact mem_contractSpace_iff.mpr
          ⟨MvPolynomial.rename e.symm g, isHomogeneous_rename e.symm hg, rfl⟩
      · change MvPolynomial.rename e (contract (MvPolynomial.rename e.symm g) f) = _
        rw [← contract_rename e, MvPolynomial.rename_rename]
        have hcomp : (e ∘ e.symm : τ → τ) = id := funext fun x => e.apply_symm_apply x
        rw [hcomp, MvPolynomial.rename_id]
        rfl
  rw [← himg]
  exact (φ.submoduleMap (contractSpace F k f)).symm.finrank_eq

/-! ## Section 2: Multilinear Contraction-Equals-Partial-Derivative Bridge -/

/-- A polynomial `f` is **multilinear** when every variable appears with exponent at most `1`
in every monomial in its support. -/
def IsMultilinear {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) : Prop :=
  ∀ μ ∈ f.support, ∀ i : σ, μ i ≤ 1

/-- Single-variable contraction equals formal partial differentiation for every multilinear
polynomial over every commutative semiring `R` (including characteristic `2`). -/
theorem contract_X_eq_pderiv_of_multilinear {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hf : IsMultilinear f) (i : σ) :
    contract (MvPolynomial.X i) f = MvPolynomial.pderiv i f := by
  ext γ
  rw [coeff_contract_X, MvPolynomial.coeff_pderiv, add_comm (Finsupp.single i (1 : ℕ)) γ]
  by_cases h0 : f.coeff (γ + Finsupp.single i 1) = 0
  · simp [h0]
  · have hmem : γ + Finsupp.single i (1 : ℕ) ∈ f.support := MvPolynomial.mem_support_iff.mpr h0
    have hle : (γ + Finsupp.single i (1 : ℕ)) i ≤ 1 := hf _ hmem i
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    have hγi : γ i = 0 := by omega
    simp [hγi]

/-- Formal partial differentiation preserves multilinearity. -/
theorem isMultilinear_pderiv {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hf : IsMultilinear f) (i : σ) :
    IsMultilinear (MvPolynomial.pderiv i f) := by
  intro γ hγ j
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hγ
  have hne : f.coeff (γ + Finsupp.single i (1 : ℕ)) ≠ 0 := left_ne_zero_of_mul hγ
  have hle : (γ + Finsupp.single i (1 : ℕ)) j ≤ 1 := hf _ (MvPolynomial.mem_support_iff.mpr hne) j
  rw [Finsupp.add_apply] at hle
  omega

/-- `tuplePDeriv w` preserves multilinearity for every tuple `w : Fin k → Fin N`. -/
theorem isMultilinear_tuplePDeriv {N : ℕ} {R : Type} [CommSemiring R] :
    {k : ℕ} → (w : Fin k → Fin N) → {f : MvPolynomial (Fin N) R} →
      IsMultilinear f → IsMultilinear (tuplePDeriv w f)
  | 0, _, _, hf => by simpa [tuplePDeriv] using hf
  | _ + 1, w, _, hf => by
      rw [tuplePDeriv_succ]
      exact isMultilinear_pderiv (isMultilinear_tuplePDeriv (fun j => w j.succ) hf) (w 0)

/-- Iterated contraction by `∏ j : Fin k, X (w j)` coincides identically with `tuplePDeriv w f`
for every multilinear polynomial `f` over every commutative semiring `R`. -/
theorem contract_prod_X_eq_tuplePDeriv_of_multilinear {N : ℕ} {R : Type} [CommSemiring R] :
    {k : ℕ} → (w : Fin k → Fin N) → {f : MvPolynomial (Fin N) R} →
      IsMultilinear f →
      contract (∏ j : Fin k, MvPolynomial.X (w j)) f = tuplePDeriv w f
  | 0, _, _, _ => by simp [tuplePDeriv]
  | _ + 1, w, f, hf => by
      rw [Fin.prod_univ_succ, contract_mul, tuplePDeriv_succ]
      rw [contract_prod_X_eq_tuplePDeriv_of_multilinear (fun j => w j.succ) hf]
      exact contract_X_eq_pderiv_of_multilinear
        (isMultilinear_tuplePDeriv (fun j => w j.succ) hf) (w 0)

/-- Every exponent vector `μ : Fin N →₀ ℕ` of degree `k` is a sum of `k` single-variable vectors. -/
private theorem exists_tuple_of_degree_eq {N : ℕ} :
    ∀ {k : ℕ} (μ : Fin N →₀ ℕ), μ.degree = k →
      ∃ w : Fin k → Fin N, μ = ∑ j : Fin k, Finsupp.single (w j) 1
  | 0, μ, hμ => by
      refine ⟨Fin.elim0, ?_⟩
      ext i
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hi : i ∈ μ.support := Finsupp.mem_support_iff.mpr hne
      have hpos : 1 ≤ μ i := Nat.pos_of_ne_zero hne
      have hle := Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) hi
      change μ i ≤ μ.degree at hle
      omega
  | k + 1, μ, hμ => by
      classical
      have hne : μ.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have : μ.degree = 0 := by simp [Finsupp.degree_apply, h]
        omega
      obtain ⟨i, hi⟩ := hne
      have hipos : 1 ≤ μ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      let μ' : Fin N →₀ ℕ := μ - Finsupp.single i 1
      have hadd : Finsupp.single i 1 + μ' = μ := by
        ext z
        simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hz : z = i
        · subst hz; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hz]
      have hdeg' : μ'.degree = k := by
        have := congrArg Finsupp.degree hadd
        rw [finsupp_degree_add, finsupp_degree_single, hμ] at this
        omega
      obtain ⟨w', hw'⟩ := exists_tuple_of_degree_eq μ' hdeg'
      refine ⟨Fin.cons i w', ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← hw', hadd]

/-- **Multilinear Contraction-Space Identity (`contractSpace_eq_pdSpaceEq_of_multilinear`):**
For every multilinear polynomial `f : MvPolynomial (Fin N) F` over an arbitrary `[Field F]`,
the degree-`k` contraction space `S_k ◦ f` equals the exact-order partial derivative space
`pdSpaceEq F k f`. -/
theorem contractSpace_eq_pdSpaceEq_of_multilinear {N : ℕ} {F : Type} [Field F]
    (k : ℕ) {f : MvPolynomial (Fin N) F} (hf : IsMultilinear f) :
    contractSpace F k f = pdSpaceEq F k f := by
  apply le_antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    change contract g f ∈ pdSpaceEq F k f
    rw [MvPolynomial.mem_homogeneousSubmodule] at hg
    rw [MvPolynomial.as_sum g, contract_sum_left]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hdeg : μ.degree = k :=
      (weight_one_eq_degree μ).symm.trans (hg (MvPolynomial.mem_support_iff.mp hμ))
    obtain ⟨w, hw⟩ := exists_tuple_of_degree_eq μ hdeg
    have hmon : MvPolynomial.monomial μ (g.coeff μ) =
        g.coeff μ • ∏ j : Fin k, MvPolynomial.X (w j) := by
      have hprod : (∏ j : Fin k, (MvPolynomial.X (w j) : MvPolynomial (Fin N) F)) =
          MvPolynomial.monomial (∑ j : Fin k, Finsupp.single (w j) 1) 1 := by
        clear hw hdeg hμ hg g
        induction k with
        | zero => simp
        | succ m ih =>
            rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun j => w j.succ), MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hprod, ← hw, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, contract_smul_left, contract_prod_X_eq_tuplePDeriv_of_multilinear w hf]
    exact Submodule.smul_mem _ _ (tuplePDeriv_mem_pdSpaceEq w f)
  · rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, mem_contractSpace_iff]
    refine ⟨∏ j : Fin k, MvPolynomial.X (w j), ?_,
      contract_prod_X_eq_tuplePDeriv_of_multilinear w hf⟩
    have hhom : (∏ j : Fin k, (MvPolynomial.X (w j) : MvPolynomial (Fin N) F)).IsHomogeneous
        (∑ _j : Fin k, (1 : ℕ)) :=
      MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ => MvPolynomial.isHomogeneous_X F (w j)
    simpa using hhom

/-- **Multilinear Hilbert-Function / Partial-Derivative Dimension Identity:**
For every multilinear polynomial `f : MvPolynomial (Fin N) F` over any `[Field F]`,
`hilbertFunc F f k = pdDimEq F k f`. -/
theorem hilbertFunc_eq_pdDimEq_of_multilinear {N : ℕ} {F : Type} [Field F]
    (k : ℕ) {f : MvPolynomial (Fin N) F} (hf : IsMultilinear f) :
    hilbertFunc F f k = pdDimEq F k f := by
  rw [hilbertFunc_eq_finrank_contractSpace, contractSpace_eq_pdSpaceEq_of_multilinear k hf, pdDimEq]

/-- Renaming a multilinear polynomial along an equivalence preserves multilinearity. -/
theorem isMultilinear_rename {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) {f : MvPolynomial σ R} (hf : IsMultilinear f) :
    IsMultilinear (MvPolynomial.rename e f) := by
  intro μ hμ y
  let μ' : σ →₀ ℕ := Finsupp.mapDomain e.symm μ
  have hmap : Finsupp.mapDomain e μ' = μ := by
    change Finsupp.mapDomain e (Finsupp.mapDomain e.symm μ) = μ
    rw [← Finsupp.mapDomain_comp, show (e ∘ e.symm : τ → τ) = id from funext e.apply_symm_apply,
      Finsupp.mapDomain_id]
  rw [MvPolynomial.mem_support_iff, ← hmap,
    MvPolynomial.coeff_rename_mapDomain _ e.injective] at hμ
  have hle := hf μ' (MvPolynomial.mem_support_iff.mpr hμ) (e.symm y)
  have heq : μ' (e.symm y) = μ y :=
    Finsupp.mapDomain_apply_of_injective e.symm.injective μ y
  omega

/-! ## Section 3: Generic `n × n` Minors, Permanents, Lemma 1.3 & Equations (5)–(6) -/

/-- The exponent vector `∑ i : Fin n, single (i, σ i) 1` associated to a permutation `σ ∈ S_n`. -/
noncomputable def permFinsupp {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n × Fin n) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (i, σ i) 1

/-- The permutation monomial `∏ i : Fin n, X (i, σ i)` in `MvPolynomial (Fin n × Fin n) R`. -/
noncomputable def permMono (R : Type*) [CommSemiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n × Fin n) R :=
  ∏ i : Fin n, MvPolynomial.X (i, σ i)

/-- Entry evaluation of `permFinsupp σ`: `1` at `(i, σ i)` and `0` elsewhere. -/
theorem permFinsupp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    permFinsupp σ p = if p.2 = σ p.1 then 1 else 0 := by
  unfold permFinsupp
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p.1]
  · simp [Finsupp.single_apply, Prod.ext_iff, eq_comm]
  · intro i _ hi
    rw [Finsupp.single_eq_of_ne]
    intro h; exact hi (congrArg Prod.fst h).symm
  · intro h; exact absurd (Finset.mem_univ p.1) h

/-- Support of `permFinsupp σ` consists of all graph entries `(i, σ i)`. -/
theorem mem_support_permFinsupp {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ (permFinsupp σ).support ↔ p.2 = σ p.1 := by
  rw [Finsupp.mem_support_iff, permFinsupp_apply]
  by_cases h : p.2 = σ p.1 <;> simp [h]

/-- `permFinsupp` is injective on `Equiv.Perm (Fin n)`. -/
theorem permFinsupp_injective {n : ℕ} : Function.Injective (permFinsupp (n := n)) := by
  intro σ τ h
  ext i
  have hi : (i, σ i) ∈ (permFinsupp τ).support := by
    rw [← h, mem_support_permFinsupp]
  have hEq : σ i = τ i := (mem_support_permFinsupp τ (i, σ i)).mp hi
  exact congrArg Fin.val hEq

/-- Total degree of `permFinsupp σ` is `n`. -/
@[simp] theorem permFinsupp_degree {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permFinsupp σ).degree = n := by
  unfold permFinsupp
  rw [← weight_one_eq_degree, map_sum]
  simp [weight_one_eq_degree]

/-- `permMono R σ` equals `MvPolynomial.monomial (permFinsupp σ) 1`. -/
theorem permMono_eq_monomial (R : Type*) [CommSemiring R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMono R σ = MvPolynomial.monomial (permFinsupp σ) 1 := by
  unfold permMono permFinsupp
  have hgen : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X (i, σ i) : MvPolynomial (Fin n × Fin n) R)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (i, σ i) 1) 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  exact hgen Finset.univ

/-- Expansion of `detPoly R n` as `∑ σ, (σ.sign : R) • permMono R σ`. -/
theorem detPoly_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    detPoly R n = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) • permMono R σ := by
  simp only [detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply, permMono, Units.smul_def,
    zsmul_eq_mul, MvPolynomial.smul_eq_C_mul, map_intCast]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) _).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  refine (Equiv.prod_comp σ (fun i => MvPolynomial.X (σ⁻¹ i, i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => by simp

/-- Expansion of `permPoly R n` as `∑ σ, permMono R σ`. -/
theorem permPoly_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    permPoly R n = ∑ σ : Equiv.Perm (Fin n), permMono R σ := by
  simp only [permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply, permMono]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) _).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply]
  refine (Equiv.prod_comp σ (fun i => MvPolynomial.X (σ⁻¹ i, i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => by simp

/-- Coefficient of `detPoly R n` at `permFinsupp σ` is `(σ.sign : R)`. -/
theorem coeff_detPoly_permFinsupp (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (detPoly R n).coeff (permFinsupp σ) = (Equiv.Perm.sign σ : R) := by
  rw [detPoly_eq_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single σ]
  · rw [MvPolynomial.coeff_smul, permMono_eq_monomial, MvPolynomial.coeff_monomial, ite_pos rfl,
      smul_eq_mul, mul_one]
  · intro τ _ hne
    rw [MvPolynomial.coeff_smul, permMono_eq_monomial, MvPolynomial.coeff_monomial,
      ite_neg (fun h => hne (permFinsupp_injective h)), smul_zero]
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- Coefficient of `detPoly R n` at any non-permutation exponent vector is `0`. -/
theorem coeff_detPoly_eq_zero_of_not_perm (R : Type*) [CommRing R] {n : ℕ}
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : ∀ σ : Equiv.Perm (Fin n), permFinsupp σ ≠ μ) :
    (detPoly R n).coeff μ = 0 := by
  rw [detPoly_eq_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [MvPolynomial.coeff_smul, permMono_eq_monomial, MvPolynomial.coeff_monomial,
    ite_neg (hμ σ), smul_zero]

/-- Coefficient of `permPoly R n` at `permFinsupp σ` is `1`. -/
theorem coeff_permPoly_permFinsupp (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPoly R n).coeff (permFinsupp σ) = 1 := by
  rw [permPoly_eq_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single σ]
  · rw [permMono_eq_monomial, MvPolynomial.coeff_monomial, ite_pos rfl]
  · intro τ _ hne
    rw [permMono_eq_monomial, MvPolynomial.coeff_monomial,
      ite_neg (fun h => hne (permFinsupp_injective h))]
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- Coefficient of `permPoly R n` at any non-permutation exponent vector is `0`. -/
theorem coeff_permPoly_eq_zero_of_not_perm (R : Type*) [CommRing R] {n : ℕ}
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : ∀ σ : Equiv.Perm (Fin n), permFinsupp σ ≠ μ) :
    (permPoly R n).coeff μ = 0 := by
  rw [permPoly_eq_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [permMono_eq_monomial, MvPolynomial.coeff_monomial, ite_neg (hμ σ)]

/-- `detPoly R n` is homogeneous of degree `n`. -/
theorem detPoly_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (detPoly R n).IsHomogeneous n := by
  intro μ hμ
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = μ
  · rcases hex with ⟨σ, rfl⟩
    exact (weight_one_eq_degree _).trans (permFinsupp_degree σ)
  · push Not at hex
    exact absurd (coeff_detPoly_eq_zero_of_not_perm R hex) hμ

/-- `permPoly R n` is homogeneous of degree `n`. -/
theorem permPoly_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (permPoly R n).IsHomogeneous n := by
  intro μ hμ
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = μ
  · rcases hex with ⟨σ, rfl⟩
    exact (weight_one_eq_degree _).trans (permFinsupp_degree σ)
  · push Not at hex
    exact absurd (coeff_permPoly_eq_zero_of_not_perm R hex) hμ

/-- `detPoly R n` is multilinear. -/
theorem detPoly_isMultilinear (R : Type*) [CommRing R] (n : ℕ) :
    IsMultilinear (detPoly R n) := by
  intro μ hμ p
  rw [MvPolynomial.mem_support_iff] at hμ
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = μ
  · rcases hex with ⟨σ, rfl⟩
    rw [permFinsupp_apply]
    split_ifs <;> omega
  · push Not at hex
    exact absurd (coeff_detPoly_eq_zero_of_not_perm R hex) hμ

/-- `permPoly R n` is multilinear. -/
theorem permPoly_isMultilinear (R : Type*) [CommRing R] (n : ℕ) :
    IsMultilinear (permPoly R n) := by
  intro μ hμ p
  rw [MvPolynomial.mem_support_iff] at hμ
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = μ
  · rcases hex with ⟨σ, rfl⟩
    rw [permFinsupp_apply]
    split_ifs <;> omega
  · push Not at hex
    exact absurd (coeff_permPoly_eq_zero_of_not_perm R hex) hμ

/-- Pairs `(I, J)` of `k`-element subsets of `Fin n`, indexing all `k × k` submatrices. -/
abbrev SubsetPair (n k : ℕ) : Type :=
  { p : Finset (Fin n) × Finset (Fin n) // p.1.card = k ∧ p.2.card = k }

/-- Number of `k × k` submatrix index pairs of an `n × n` matrix is `(n.choose k)^2`. -/
theorem card_subsetPair (n k : ℕ) : Fintype.card (SubsetPair n k) = (n.choose k) ^ 2 := by
  let e : SubsetPair n k ≃ { I : Finset (Fin n) // I.card = k } ×
      { J : Finset (Fin n) // J.card = k } :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, ← sq]
  have hc : Fintype.card { I : Finset (Fin n) // I.card = k } = n.choose k := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun I : Finset (Fin n) => I.card = k) =
        Finset.powersetCard k Finset.univ := by
      ext I; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hc]

/-- The `k × k` determinant minor on row subset `I` and column subset `J` of `Fin n`. -/
noncomputable def detMinor (R : Type*) [CommRing R] {n k : ℕ}
    {I J : Finset (Fin n)} (hI : I.card = k) (hJ : J.card = k) :
    MvPolynomial (Fin n × Fin n) R :=
  MvPolynomial.rename (fun p : Fin k × Fin k => (I.orderEmbOfFin hI p.1, J.orderEmbOfFin hJ p.2))
    (detPoly R k)

/-- The `k × k` permanent minor on row subset `I` and column subset `J` of `Fin n`. -/
noncomputable def permMinor (R : Type*) [CommRing R] {n k : ℕ}
    {I J : Finset (Fin n)} (hI : I.card = k) (hJ : J.card = k) :
    MvPolynomial (Fin n × Fin n) R :=
  MvPolynomial.rename (fun p : Fin k × Fin k => (I.orderEmbOfFin hI p.1, J.orderEmbOfFin hJ p.2))
    (permPoly R k)

/-- Vector subspace `M_k(A)` spanned by all `k × k` determinant minors of the `n × n` matrix. -/
noncomputable def minorSpace (F : Type*) [Field F] (n k : ℕ) :
    Submodule F (MvPolynomial (Fin n × Fin n) F) :=
  Submodule.span F (Set.range fun p : SubsetPair n k => detMinor F p.2.1 p.2.2)

/-- Vector subspace `P_k(A)` spanned by all `k × k` permanent minors of the `n × n` matrix. -/
noncomputable def permMinorSpace (F : Type*) [Field F] (n k : ℕ) :
    Submodule F (MvPolynomial (Fin n × Fin n) F) :=
  Submodule.span F (Set.range fun p : SubsetPair n k => permMinor F p.2.1 p.2.2)

/-- Diagonal exponent vector on submatrix `(I, J)`: `∑ r : Fin k, single (I_r, J_r) 1`. -/
noncomputable def submatrixDiagFinsupp {n k : ℕ}
    {I J : Finset (Fin n)} (hI : I.card = k) (hJ : J.card = k) :
    (Fin n × Fin n) →₀ ℕ :=
  Finsupp.mapDomain (fun p : Fin k × Fin k => (I.orderEmbOfFin hI p.1, J.orderEmbOfFin hJ p.2))
    (permFinsupp (1 : Equiv.Perm (Fin k)))

/-- Helper: embedding `(I.orderEmbOfFin hI, J.orderEmbOfFin hJ)` is injective. -/
private theorem prod_orderEmb_injective {n k : ℕ}
    {I J : Finset (Fin n)} (hI : I.card = k) (hJ : J.card = k) :
    Function.Injective
      (fun p : Fin k × Fin k => (I.orderEmbOfFin hI p.1, J.orderEmbOfFin hJ p.2)) := by
  intro p q h
  exact Prod.ext ((I.orderEmbOfFin hI).injective (congrArg Prod.fst h))
    ((J.orderEmbOfFin hJ).injective (congrArg Prod.snd h))

/-- Every monomial in `detMinor R hI hJ` has row-projection `I` and column-projection `J`. -/
theorem support_proj_of_mem_detMinor {R : Type*} [CommRing R] {n k : ℕ}
    {I J : Finset (Fin n)} (hI : I.card = k) (hJ : J.card = k)
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : μ ∈ (detMinor R hI hJ).support) :
    μ.support.image Prod.fst = I ∧ μ.support.image Prod.snd = J := by
  classical
  let emb : Fin k × Fin k → Fin n × Fin n :=
    fun p => (I.orderEmbOfFin hI p.1, J.orderEmbOfFin hJ p.2)
  have hemb : Function.Injective emb := prod_orderEmb_injective hI hJ
  rw [detMinor, detPoly_eq_sum, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
  have hex : ∃ σ : Equiv.Perm (Fin k),
      (MvPolynomial.rename emb ((Equiv.Perm.sign σ : R) • permMono R σ)).coeff μ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ (Finset.sum_eq_zero fun σ _ => hall σ)
  rcases hex with ⟨σ, hσ⟩
  rw [map_smul, MvPolynomial.coeff_smul, permMono_eq_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.coeff_monomial] at hσ
  split_ifs at hσ with hEq
  · subst hEq
    have hsupp : (Finsupp.mapDomain emb (permFinsupp σ)).support =
        (permFinsupp σ).support.image emb :=
      support_mapDomain_of_injective hemb (permFinsupp σ)
    rw [hsupp, Finset.image_image, Finset.image_image]
    constructor
    · ext r
      simp only [Finset.mem_image, Function.comp_apply, mem_support_permFinsupp, Prod.exists]
      constructor
      · rintro ⟨a, b, _, rfl⟩; exact Finset.orderEmbOfFin_mem I hI a
      · intro hr
        have hmem : r ∈ Set.range (I.orderEmbOfFin hI) := by
          rw [Finset.range_orderEmbOfFin I hI]; exact hr
        rcases hmem with ⟨a, rfl⟩
        exact ⟨a, σ a, rfl, rfl⟩
    · ext c
      simp only [Finset.mem_image, Function.comp_apply, mem_support_permFinsupp, Prod.exists]
      constructor
      · rintro ⟨a, b, _, rfl⟩; exact Finset.orderEmbOfFin_mem J hJ b
      · intro hc
        have hmem : c ∈ Set.range (J.orderEmbOfFin hJ) := by
          rw [Finset.range_orderEmbOfFin J hJ]; exact hc
        rcases hmem with ⟨b, rfl⟩
        exact ⟨σ.symm b, b, by simp, rfl⟩
  · simp at hσ

/-- Every monomial in `permMinor R hI hJ` has row-projection `I` and column-projection `J`. -/
theorem support_proj_of_mem_permMinor {R : Type*} [CommRing R] {n k : ℕ}
    {I J : Finset (Fin n)} (hI : I.card = k) (hJ : J.card = k)
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : μ ∈ (permMinor R hI hJ).support) :
    μ.support.image Prod.fst = I ∧ μ.support.image Prod.snd = J := by
  classical
  let emb : Fin k × Fin k → Fin n × Fin n :=
    fun p => (I.orderEmbOfFin hI p.1, J.orderEmbOfFin hJ p.2)
  have hemb : Function.Injective emb := prod_orderEmb_injective hI hJ
  rw [permMinor, permPoly_eq_sum, map_sum, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_sum] at hμ
  have hex : ∃ σ : Equiv.Perm (Fin k),
      (MvPolynomial.rename emb (permMono R σ)).coeff μ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ (Finset.sum_eq_zero fun σ _ => hall σ)
  rcases hex with ⟨σ, hσ⟩
  rw [permMono_eq_monomial, MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at hσ
  split_ifs at hσ with hEq
  · subst hEq
    have hsupp : (Finsupp.mapDomain emb (permFinsupp σ)).support =
        (permFinsupp σ).support.image emb :=
      support_mapDomain_of_injective hemb (permFinsupp σ)
    rw [hsupp, Finset.image_image, Finset.image_image]
    constructor
    · ext r
      simp only [Finset.mem_image, Function.comp_apply, mem_support_permFinsupp, Prod.exists]
      constructor
      · rintro ⟨a, b, _, rfl⟩; exact Finset.orderEmbOfFin_mem I hI a
      · intro hr
        have hmem : r ∈ Set.range (I.orderEmbOfFin hI) := by
          rw [Finset.range_orderEmbOfFin I hI]; exact hr
        rcases hmem with ⟨a, rfl⟩
        exact ⟨a, σ a, rfl, rfl⟩
    · ext c
      simp only [Finset.mem_image, Function.comp_apply, mem_support_permFinsupp, Prod.exists]
      constructor
      · rintro ⟨a, b, _, rfl⟩; exact Finset.orderEmbOfFin_mem J hJ b
      · intro hc
        have hmem : c ∈ Set.range (J.orderEmbOfFin hJ) := by
          rw [Finset.range_orderEmbOfFin J hJ]; exact hc
        rcases hmem with ⟨b, rfl⟩
        exact ⟨σ.symm b, b, by simp, rfl⟩
  · simp at hσ

/-- **Zero-Black-Box Disjoint-Support Linear Independence of `k × k` Minors (`Section 2.1`):**
Over every `[Field F]`, all `(n.choose k)^2` determinant minors of order `k` are linearly
independent. -/
theorem detMinor_linearIndependent (F : Type*) [Field F] (n k : ℕ) :
    LinearIndependent F (fun p : SubsetPair n k => detMinor F p.2.1 p.2.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  let μ := submatrixDiagFinsupp p.2.1 p.2.2
  have hdiag : (detMinor F p.2.1 p.2.2).coeff μ = 1 := by
    simp only [μ, detMinor, submatrixDiagFinsupp]
    rw [MvPolynomial.coeff_rename_mapDomain _ (prod_orderEmb_injective p.2.1 p.2.2),
      coeff_detPoly_permFinsupp]
    simp
  have hproj : μ.support.image Prod.fst = p.1.1 ∧ μ.support.image Prod.snd = p.1.2 :=
    support_proj_of_mem_detMinor p.2.1 p.2.2
      (MvPolynomial.mem_support_iff.mpr (by rw [hdiag]; exact one_ne_zero))
  have h0 := congrArg (fun f : MvPolynomial (Fin n × Fin n) F => f.coeff μ) hc
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_zero', smul_eq_mul] at h0
  rw [Finset.sum_eq_single p] at h0
  · rw [hdiag, mul_one] at h0; exact h0
  · intro q _ hne
    have hq0 : (detMinor F q.2.1 q.2.2).coeff μ = 0 := by
      by_contra hqne
      have hqproj := support_proj_of_mem_detMinor q.2.1 q.2.2
        (MvPolynomial.mem_support_iff.mpr hqne)
      apply hne
      apply Subtype.ext
      exact Prod.ext (hqproj.1.symm.trans hproj.1) (hqproj.2.symm.trans hproj.2)
    rw [hq0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- **Zero-Black-Box Disjoint-Support Linear Independence of `k × k` Permanents (`Section 2.1`):**
Over every `[Field F]`, all `(n.choose k)^2` permanent minors of order `k` are linearly
independent. -/
theorem permMinor_linearIndependent (F : Type*) [Field F] (n k : ℕ) :
    LinearIndependent F (fun p : SubsetPair n k => permMinor F p.2.1 p.2.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  let μ := submatrixDiagFinsupp p.2.1 p.2.2
  have hdiag : (permMinor F p.2.1 p.2.2).coeff μ = 1 := by
    simp only [μ, permMinor, submatrixDiagFinsupp]
    rw [MvPolynomial.coeff_rename_mapDomain _ (prod_orderEmb_injective p.2.1 p.2.2),
      coeff_permPoly_permFinsupp]
  have hproj : μ.support.image Prod.fst = p.1.1 ∧ μ.support.image Prod.snd = p.1.2 :=
    support_proj_of_mem_permMinor p.2.1 p.2.2
      (MvPolynomial.mem_support_iff.mpr (by rw [hdiag]; exact one_ne_zero))
  have h0 := congrArg (fun f : MvPolynomial (Fin n × Fin n) F => f.coeff μ) hc
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_zero', smul_eq_mul] at h0
  rw [Finset.sum_eq_single p] at h0
  · rw [hdiag, mul_one] at h0; exact h0
  · intro q _ hne
    have hq0 : (permMinor F q.2.1 q.2.2).coeff μ = 0 := by
      by_contra hqne
      have hqproj := support_proj_of_mem_permMinor q.2.1 q.2.2
        (MvPolynomial.mem_support_iff.mpr hqne)
      apply hne
      apply Subtype.ext
      exact Prod.ext (hqproj.1.symm.trans hproj.1) (hqproj.2.symm.trans hproj.2)
    rw [hq0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Dimension of the `k × k` determinant minor space is `(n.choose k)^2`. -/
theorem finrank_minorSpace (F : Type*) [Field F] (n k : ℕ) :
    Module.finrank F (minorSpace F n k) = (n.choose k) ^ 2 := by
  rw [minorSpace, finrank_span_eq_card (detMinor_linearIndependent F n k), card_subsetPair]

/-- Dimension of the `k × k` permanent minor space is `(n.choose k)^2`. -/
theorem finrank_permMinorSpace (F : Type*) [Field F] (n k : ℕ) :
    Module.finrank F (permMinorSpace F n k) = (n.choose k) ^ 2 := by
  rw [permMinorSpace, finrank_span_eq_card (permMinor_linearIndependent F n k), card_subsetPair]

/-- **Definition 2.5 (`IsAcceptableMono`):** A matrix exponent vector `μ : (Fin n × Fin n) →₀ ℕ`
is *acceptable* iff it is squarefree (`μ p ≤ 1`) and has no two distinct variables in the same
row or column. -/
def IsAcceptableMono {n : ℕ} (μ : (Fin n × Fin n) →₀ ℕ) : Prop :=
  (∀ p, μ p ≤ 1) ∧
  (∀ p ∈ μ.support, ∀ q ∈ μ.support, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)

/-- Contracting `detPoly R n` by any unacceptable monomial yields `0`. -/
theorem contract_monomial_detPoly_eq_zero_of_not_acceptable (R : Type*) [CommRing R] {n : ℕ}
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : ¬ IsAcceptableMono μ) :
    contract (MvPolynomial.monomial μ (1 : R)) (detPoly R n) = 0 := by
  ext γ
  rw [coeff_contract_monomial, one_mul, coeff_zero']
  apply coeff_detPoly_eq_zero_of_not_perm
  intro σ hσ
  apply hμ
  constructor
  · intro p
    have hle : μ p ≤ (μ + γ) p := Nat.le_add_right _ _
    rw [← hσ, permFinsupp_apply] at hle
    split_ifs at hle <;> omega
  · intro p hp q hq hpq
    have hp' : p ∈ (permFinsupp σ).support := by
      rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply]
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      omega
    have hq' : q ∈ (permFinsupp σ).support := by
      rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply]
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      omega
    have hp_eq := (mem_support_permFinsupp σ p).mp hp'
    have hq_eq := (mem_support_permFinsupp σ q).mp hq'
    constructor
    · intro hrow; exact hpq (Prod.ext hrow (hp_eq.trans (hrow ▸ hq_eq.symm)))
    · intro hcol; exact hpq (Prod.ext (σ.injective (hp_eq.symm.trans (hcol.trans hq_eq))) hcol)

/-- Contracting `permPoly R n` by any unacceptable monomial yields `0`. -/
theorem contract_monomial_permPoly_eq_zero_of_not_acceptable (R : Type*) [CommRing R] {n : ℕ}
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : ¬ IsAcceptableMono μ) :
    contract (MvPolynomial.monomial μ (1 : R)) (permPoly R n) = 0 := by
  ext γ
  rw [coeff_contract_monomial, one_mul, coeff_zero']
  apply coeff_permPoly_eq_zero_of_not_perm
  intro σ hσ
  apply hμ
  constructor
  · intro p
    have hle : μ p ≤ (μ + γ) p := Nat.le_add_right _ _
    rw [← hσ, permFinsupp_apply] at hle
    split_ifs at hle <;> omega
  · intro p hp q hq hpq
    have hp' : p ∈ (permFinsupp σ).support := by
      rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply]
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      omega
    have hq' : q ∈ (permFinsupp σ).support := by
      rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply]
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      omega
    have hp_eq := (mem_support_permFinsupp σ p).mp hp'
    have hq_eq := (mem_support_permFinsupp σ q).mp hq'
    constructor
    · intro hrow; exact hpq (Prod.ext hrow (hp_eq.trans (hrow ▸ hq_eq.symm)))
    · intro hcol; exact hpq (Prod.ext (σ.injective (hp_eq.symm.trans (hcol.trans hq_eq))) hcol)

/-- For an acceptable exponent vector `μ`, its support cardinality equals its degree, and its row
and column projections both have cardinality `μ.degree`. -/
theorem acceptable_support_card_eq {n : ℕ} {μ : (Fin n × Fin n) →₀ ℕ} (hμ : IsAcceptableMono μ) :
    μ.support.card = μ.degree ∧
      (μ.support.image Prod.fst).card = μ.degree ∧
      (μ.support.image Prod.snd).card = μ.degree := by
  have hcard : μ.support.card = μ.degree := by
    have hsum : ∑ p ∈ μ.support, μ p = ∑ _p ∈ μ.support, 1 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpos : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hle : μ p ≤ 1 := hμ.1 p
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum.symm
  have hrow : (μ.support.image Prod.fst).card = μ.support.card :=
    Finset.card_image_of_injOn fun p hp q hq h => by
      by_contra hne; exact (hμ.2 p hp q hq hne).1 h
  have hcol : (μ.support.image Prod.snd).card = μ.support.card :=
    Finset.card_image_of_injOn fun p hp q hq h => by
      by_contra hne; exact (hμ.2 p hp q hq hne).2 h
  exact ⟨hcard, hrow.trans hcard, hcol.trans hcard⟩

/-- Contracting `detPoly R n` (resp. `permPoly R n`) by an acceptable degree-`k` monomial `μ`
yields `± detMinor` (resp. `permMinor`) on the complementary `(n - k) × (n - k)` submatrix. -/
theorem contract_monomial_acceptable_det_perm (R : Type*) [CommRing R] {n k : ℕ}
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : IsAcceptableMono μ) (hdeg : μ.degree = k) :
    let I := (μ.support.image Prod.fst)ᶜ
    let J := (μ.support.image Prod.snd)ᶜ
    ∃ (hI : I.card = n - k) (hJ : J.card = n - k) (ε : ℤˣ),
      contract (MvPolynomial.monomial μ (1 : R)) (detPoly R n) = (ε : R) • detMinor R hI hJ ∧
      contract (MvPolynomial.monomial μ (1 : R)) (permPoly R n) = permMinor R hI hJ := by
  classical
  intro I J
  obtain ⟨hcard, hrow, hcol⟩ := acceptable_support_card_eq hμ
  rw [hdeg] at hcard hrow hcol
  have hI : I.card = n - k := by
    simp only [I, Finset.card_compl, Fintype.card_fin, hrow]
  have hJ : J.card = n - k := by
    simp only [J, Finset.card_compl, Fintype.card_fin, hcol]
  let emb : Fin (n - k) × Fin (n - k) → Fin n × Fin n :=
    fun p => (I.orderEmbOfFin hI p.1, J.orderEmbOfFin hJ p.2)
  have hemb : Function.Injective emb := prod_orderEmb_injective hI hJ
  have hrow_ex : ∀ r ∈ μ.support.image Prod.fst, ∃ c : Fin n, (r, c) ∈ μ.support := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
  let fFun : Fin n → Fin n := fun r =>
    if hr : r ∈ μ.support.image Prod.fst then Classical.choose (hrow_ex r hr)
    else
      have hrI : r ∈ I := by simp [I, hr]
      have hrRange : r ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin I hI]; exact hrI
      J.orderEmbOfFin hJ (Classical.choose hrRange)
  have hf_on_R : ∀ r (hr : r ∈ μ.support.image Prod.fst), (r, fFun r) ∈ μ.support := by
    intro r hr
    simp only [fFun, hr, ↓reduceDIte]
    exact Classical.choose_spec (hrow_ex r hr)
  have hf_on_I : ∀ a : Fin (n - k), fFun (I.orderEmbOfFin hI a) = J.orderEmbOfFin hJ a := by
    intro a
    have hmemI : I.orderEmbOfFin hI a ∈ I := Finset.orderEmbOfFin_mem I hI a
    have hnotR : I.orderEmbOfFin hI a ∉ μ.support.image Prod.fst :=
      Finset.mem_compl.mp hmemI
    simp only [fFun, hnotR, ↓reduceDIte]
    have hrRange : I.orderEmbOfFin hI a ∈ Set.range (I.orderEmbOfFin hI) := ⟨a, rfl⟩
    have hch : I.orderEmbOfFin hI (Classical.choose hrRange) = I.orderEmbOfFin hI a :=
      Classical.choose_spec hrRange
    rw [(I.orderEmbOfFin hI).injective hch]
  have hf_inj : Function.Injective fFun := by
    intro r₁ r₂ hEq
    by_cases h1 : r₁ ∈ μ.support.image Prod.fst <;> by_cases h2 : r₂ ∈ μ.support.image Prod.fst
    · have hp1 := hf_on_R r₁ h1
      have hp2 := hf_on_R r₂ h2
      by_contra hne
      have hne_pair : (r₁, fFun r₁) ≠ (r₂, fFun r₂) := fun h => hne (congrArg Prod.fst h)
      exact (hμ.2 _ hp1 _ hp2 hne_pair).2 hEq
    · exfalso
      have hp1 := hf_on_R r₁ h1
      have hmemC : fFun r₁ ∈ μ.support.image Prod.snd :=
        Finset.mem_image.mpr ⟨(r₁, fFun r₁), hp1, rfl⟩
      have hmemI2 : r₂ ∈ I := Finset.mem_compl.mpr h2
      have hrange2 : r₂ ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin I hI]; exact hmemI2
      rcases hrange2 with ⟨a, rfl⟩
      rw [hf_on_I a] at hEq
      have hmemJ : J.orderEmbOfFin hJ a ∈ J := Finset.orderEmbOfFin_mem J hJ a
      rw [← hEq] at hmemJ
      exact (Finset.mem_compl.mp hmemJ) hmemC
    · exfalso
      have hp2 := hf_on_R r₂ h2
      have hmemC : fFun r₂ ∈ μ.support.image Prod.snd :=
        Finset.mem_image.mpr ⟨(r₂, fFun r₂), hp2, rfl⟩
      have hmemI1 : r₁ ∈ I := Finset.mem_compl.mpr h1
      have hrange1 : r₁ ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin I hI]; exact hmemI1
      rcases hrange1 with ⟨a, rfl⟩
      rw [hf_on_I a] at hEq
      have hmemJ : J.orderEmbOfFin hJ a ∈ J := Finset.orderEmbOfFin_mem J hJ a
      rw [hEq] at hmemJ
      exact (Finset.mem_compl.mp hmemJ) hmemC
    · have hrange1 : r₁ ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin I hI]; exact Finset.mem_compl.mpr h1
      have hrange2 : r₂ ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin I hI]; exact Finset.mem_compl.mpr h2
      rcases hrange1 with ⟨a₁, rfl⟩
      rcases hrange2 with ⟨a₂, rfl⟩
      rw [hf_on_I a₁, hf_on_I a₂] at hEq
      rw [(J.orderEmbOfFin hJ).injective hEq]
  let σ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hf_inj)
  let embI : Fin (n - k) ↪ Fin n := (I.orderEmbOfFin hI).toEmbedding
  let eI : Fin (n - k) ≃ Set.range embI := Equiv.ofInjective embI embI.injective
  let extPerm : Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) :=
    fun τ => Equiv.Perm.extendDomain τ eI
  have hsign_ext : ∀ τ : Equiv.Perm (Fin (n - k)),
      Equiv.Perm.sign (σ₀ * extPerm τ) = Equiv.Perm.sign σ₀ * Equiv.Perm.sign τ := by
    intro τ
    rw [map_mul, Equiv.Perm.sign_extendDomain τ eI]
  have hσ₀_tau_R : ∀ (τ : Equiv.Perm (Fin (n - k))) (r : Fin n),
      r ∈ μ.support.image Prod.fst → (σ₀ * extPerm τ) r = fFun r := by
    intro τ r hr
    have hnotRange : r ∉ Set.range embI := by
      rintro ⟨a, rfl⟩
      exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I hI a)) hr
    simp only [Equiv.Perm.mul_apply, extPerm]
    rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnotRange]
    rfl
  have hσ₀_tau_I : ∀ (τ : Equiv.Perm (Fin (n - k))) (a : Fin (n - k)),
      (σ₀ * extPerm τ) (I.orderEmbOfFin hI a) = J.orderEmbOfFin hJ (τ a) := by
    intro τ a
    simp only [Equiv.Perm.mul_apply, extPerm]
    have happly : Equiv.Perm.extendDomain τ eI (eI a : Fin n) = (eI (τ a) : Fin n) :=
      Equiv.Perm.extendDomain_apply_image τ eI a
    change σ₀ (Equiv.Perm.extendDomain τ eI (eI a : Fin n)) = _
    rw [happly]
    exact hf_on_I (τ a)
  have hdecomp : ∀ τ : Equiv.Perm (Fin (n - k)),
      permFinsupp (σ₀ * extPerm τ) = μ + Finsupp.mapDomain emb (permFinsupp τ) := by
    intro τ
    ext p
    rw [permFinsupp_apply, Finsupp.add_apply]
    by_cases hr : p.1 ∈ μ.support.image Prod.fst
    · have hnotRange : p ∉ Set.range emb := by
        rintro ⟨q, hq⟩
        have h1 : I.orderEmbOfFin hI q.1 = p.1 := congrArg Prod.fst hq
        exact (Finset.mem_compl.mp (h1 ▸ Finset.orderEmbOfFin_mem I hI q.1)) hr
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnotRange, add_zero, hσ₀_tau_R τ p.1 hr]
      by_cases hp2 : p.2 = fFun p.1
      · rw [ite_pos hp2]
        have hp_mem : p ∈ μ.support := by
          have := hf_on_R p.1 hr
          rwa [← hp2, Prod.mk.eta] at this
        have hpos : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
        have hle := hμ.1 p
        omega
      · rw [ite_neg hp2]
        symm
        by_contra hnz
        have hp_mem : p ∈ μ.support := Finsupp.mem_support_iff.mpr hnz
        have hp_ref := hf_on_R p.1 hr
        have hne : p ≠ (p.1, fFun p.1) := fun h => hp2 (congrArg Prod.snd h)
        exact (hμ.2 _ hp_mem _ hp_ref hne).1 rfl
    · have hμ0 : μ p = 0 := by
        by_contra hnz
        exact hr (Finset.mem_image.mpr ⟨p, Finsupp.mem_support_iff.mpr hnz, rfl⟩)
      rw [hμ0, zero_add]
      have hrangeI : p.1 ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin I hI]; exact Finset.mem_compl.mpr hr
      rcases hrangeI with ⟨a, ha⟩
      rw [← ha, hσ₀_tau_I τ a]
      by_cases hcJ : p.2 ∈ J
      · have hrangeJ : p.2 ∈ Set.range (J.orderEmbOfFin hJ) := by
          rw [Finset.range_orderEmbOfFin J hJ]; exact hcJ
        rcases hrangeJ with ⟨b, hb⟩
        have hp_eq : p = emb (a, b) := Prod.ext ha.symm hb.symm
        rw [hp_eq, Finsupp.mapDomain_apply_of_injective hemb, permFinsupp_apply]
        simp only [emb, (J.orderEmbOfFin hJ).injective.eq_iff]
      · have hne : p.2 ≠ J.orderEmbOfFin hJ (τ a) := fun h =>
          hcJ (h ▸ Finset.orderEmbOfFin_mem J hJ (τ a))
        rw [ite_neg hne]
        symm
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨q, hq⟩
        exact hcJ ((congrArg Prod.snd hq) ▸ Finset.orderEmbOfFin_mem J hJ q.2)
  have hconv : ∀ (γ : (Fin n × Fin n) →₀ ℕ) (σ : Equiv.Perm (Fin n)),
      permFinsupp σ = μ + γ →
      ∃ τ : Equiv.Perm (Fin (n - k)), σ = σ₀ * extPerm τ ∧
        γ = Finsupp.mapDomain emb (permFinsupp τ) := by
    intro γ σ hσ
    have hσ_R : ∀ r (hr : r ∈ μ.support.image Prod.fst), σ r = fFun r := by
      intro r hr
      have hp := hf_on_R r hr
      have hpos : 1 ≤ (permFinsupp σ) (r, fFun r) := by
        rw [hσ, Finsupp.add_apply]
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        omega
      have hmem : (r, fFun r) ∈ (permFinsupp σ).support :=
        Finsupp.mem_support_iff.mpr (by omega)
      exact ((mem_support_permFinsupp σ (r, fFun r)).mp hmem).symm
    have hσ_I_mem : ∀ a : Fin (n - k), σ (I.orderEmbOfFin hI a) ∈ J := by
      intro a
      rw [Finset.mem_compl]
      intro hc
      rcases Finset.mem_image.mp hc with ⟨p, hp, hp2⟩
      have hr : p.1 ∈ μ.support.image Prod.fst := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hfp : fFun p.1 = p.2 := by
        have hpref := hf_on_R p.1 hr
        by_contra hne
        exact (hμ.2 _ hpref _ hp (fun h => hne (congrArg Prod.snd h))).1 rfl
      have hσp : σ p.1 = σ (I.orderEmbOfFin hI a) := by
        rw [hσ_R p.1 hr, hfp, hp2]
      have hEq := σ.injective hσp
      exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem I hI a)) (hEq ▸ hr)
    have hσ_I_range : ∀ a : Fin (n - k), σ (I.orderEmbOfFin hI a) ∈ Set.range (J.orderEmbOfFin hJ) :=
      fun a => by rw [Finset.range_orderEmbOfFin J hJ]; exact hσ_I_mem a
    let τFun : Fin (n - k) → Fin (n - k) := fun a => Classical.choose (hσ_I_range a)
    have hτFun : ∀ a, J.orderEmbOfFin hJ (τFun a) = σ (I.orderEmbOfFin hI a) :=
      fun a => Classical.choose_spec (hσ_I_range a)
    have hτ_inj : Function.Injective τFun := by
      intro a₁ a₂ h
      have h1 := hτFun a₁
      rw [h, hτFun a₂] at h1
      exact (I.orderEmbOfFin hI).injective (σ.injective h1.symm)
    let τ : Equiv.Perm (Fin (n - k)) :=
      Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
    have hσ_eq : σ = σ₀ * extPerm τ := by
      ext r
      by_cases hr : r ∈ μ.support.image Prod.fst
      · rw [hσ_R r hr, hσ₀_tau_R τ r hr]
      · have hrangeI : r ∈ Set.range (I.orderEmbOfFin hI) := by
          rw [Finset.range_orderEmbOfFin I hI]; exact Finset.mem_compl.mpr hr
        rcases hrangeI with ⟨a, rfl⟩
        rw [hσ₀_tau_I τ a]
        exact congrArg Fin.val (hτFun a).symm
    refine ⟨τ, hσ_eq, ?_⟩
    have hsum := hdecomp τ
    rw [← hσ_eq, hσ] at hsum
    exact add_left_cancel hsum
  refine ⟨hI, hJ, Equiv.Perm.sign σ₀, ?_, ?_⟩
  · ext γ
    rw [coeff_contract_monomial, one_mul, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hex : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = μ + γ
    · rcases hex with ⟨σ, hσ⟩
      obtain ⟨τ, rfl, rfl⟩ := hconv γ σ hσ
      rw [← hσ, coeff_detPoly_permFinsupp, hsign_ext τ, Units.val_mul, Int.cast_mul, detMinor,
        MvPolynomial.coeff_rename_mapDomain _ hemb, coeff_detPoly_permFinsupp]
    · push Not at hex
      rw [coeff_detPoly_eq_zero_of_not_perm R hex]
      symm
      refine mul_eq_zero_of_right _ ?_
      by_cases hdom : ∃ δ : (Fin (n - k) × Fin (n - k)) →₀ ℕ, Finsupp.mapDomain emb δ = γ
      · rcases hdom with ⟨δ, rfl⟩
        rw [detMinor, MvPolynomial.coeff_rename_mapDomain _ hemb]
        apply coeff_detPoly_eq_zero_of_not_perm
        intro τ hτ
        exact hex (σ₀ * extPerm τ) (by rw [hdecomp τ, hτ])
      · push Not at hdom
        rw [detMinor, MvPolynomial.coeff_rename_eq_zero]
        intro δ hδ
        exact absurd hδ (hdom δ)
  · ext γ
    rw [coeff_contract_monomial, one_mul]
    by_cases hex : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = μ + γ
    · rcases hex with ⟨σ, hσ⟩
      obtain ⟨τ, rfl, rfl⟩ := hconv γ σ hσ
      rw [← hσ, coeff_permPoly_permFinsupp, permMinor,
        MvPolynomial.coeff_rename_mapDomain _ hemb, coeff_permPoly_permFinsupp]
    · push Not at hex
      rw [coeff_permPoly_eq_zero_of_not_perm R hex]
      symm
      by_cases hdom : ∃ δ : (Fin (n - k) × Fin (n - k)) →₀ ℕ, Finsupp.mapDomain emb δ = γ
      · rcases hdom with ⟨δ, rfl⟩
        rw [permMinor, MvPolynomial.coeff_rename_mapDomain _ hemb]
        apply coeff_permPoly_eq_zero_of_not_perm
        intro τ hτ
        exact hex (σ₀ * extPerm τ) (by rw [hdecomp τ, hτ])
      · push Not at hdom
        rw [permMinor, MvPolynomial.coeff_rename_eq_zero]
        intro δ hδ
        exact absurd hδ (hdom δ)

/-- Helper: `submatrixDiagFinsupp hIc hJc` is acceptable of degree `k` with row/col projections
`Iᶜ` and `Jᶜ`. -/
private theorem submatrixDiagFinsupp_props {n k : ℕ}
    {I J : Finset (Fin n)} (hIc : Iᶜ.card = k) (hJc : Jᶜ.card = k) :
    let μ := submatrixDiagFinsupp hIc hJc
    IsAcceptableMono μ ∧ μ.degree = k ∧
      (μ.support.image Prod.fst)ᶜ = I ∧ (μ.support.image Prod.snd)ᶜ = J := by
  classical
  intro μ
  let emb : Fin k × Fin k → Fin n × Fin n :=
    fun p => (Iᶜ.orderEmbOfFin hIc p.1, Jᶜ.orderEmbOfFin hJc p.2)
  have hemb : Function.Injective emb := prod_orderEmb_injective hIc hJc
  have hacc : IsAcceptableMono μ := by
    constructor
    · intro p
      by_cases h : ∃ q, emb q = p
      · rcases h with ⟨q, rfl⟩
        simp only [μ, submatrixDiagFinsupp]
        rw [Finsupp.mapDomain_apply_of_injective hemb, permFinsupp_apply]
        split_ifs <;> omega
      · push Not at h
        simp only [μ, submatrixDiagFinsupp]
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨q, hq⟩; exact h q hq)]
        omega
    · intro p hp q hq hpq
      have hsupp : μ.support = (permFinsupp (1 : Equiv.Perm (Fin k))).support.image emb :=
        support_mapDomain_of_injective hemb _
      rw [hsupp, Finset.mem_image] at hp hq
      rcases hp with ⟨p', hp', rfl⟩
      rcases hq with ⟨q', hq', rfl⟩
      have hp'eq : p'.2 = p'.1 := (mem_support_permFinsupp 1 p').mp hp'
      have hq'eq : q'.2 = q'.1 := (mem_support_permFinsupp 1 q').mp hq'
      have hne1 : p'.1 ≠ q'.1 := fun h1 =>
        hpq (by have : p' = q' := Prod.ext h1 (hp'eq.trans (h1.trans hq'eq.symm)); rw [this])
      exact ⟨fun h => hne1 ((Iᶜ.orderEmbOfFin hIc).injective h),
        fun h => hne1 (hp'eq.symm.trans (((Jᶜ.orderEmbOfFin hJc).injective h).trans hq'eq))⟩
  have hdeg : μ.degree = k := by
    simp only [μ, submatrixDiagFinsupp, finsupp_degree_mapDomain, permFinsupp_degree]
  have hproj : μ.support.image Prod.fst = Iᶜ ∧ μ.support.image Prod.snd = Jᶜ := by
    have hcoeff : (permMinor ℤ hIc hJc).coeff μ = 1 := by
      simp only [μ, permMinor, submatrixDiagFinsupp]
      rw [MvPolynomial.coeff_rename_mapDomain _ hemb, coeff_permPoly_permFinsupp]
    exact support_proj_of_mem_permMinor hIc hJc
      (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
  exact ⟨hacc, hdeg, by rw [hproj.1, compl_compl], by rw [hproj.2, compl_compl]⟩

private theorem detMinor_congr {R : Type*} [CommRing R] {n k : ℕ}
    {I₁ I₂ J₁ J₂ : Finset (Fin n)} (hI₁ : I₁.card = k) (hJ₁ : J₁.card = k)
    (hI₂ : I₂.card = k) (hJ₂ : J₂.card = k) (hI : I₁ = I₂) (hJ : J₁ = J₂) :
    detMinor R hI₁ hJ₁ = detMinor R hI₂ hJ₂ := by
  subst hI hJ; rfl

private theorem permMinor_congr {R : Type*} [CommRing R] {n k : ℕ}
    {I₁ I₂ J₁ J₂ : Finset (Fin n)} (hI₁ : I₁.card = k) (hJ₁ : J₁.card = k)
    (hI₂ : I₂.card = k) (hJ₂ : J₂.card = k) (hI : I₁ = I₂) (hJ : J₁ = J₂) :
    permMinor R hI₁ hJ₁ = permMinor R hI₂ hJ₂ := by
  subst hI hJ; rfl

/-- **Lemma 1.3 (Determinant):** For `k ≤ n` and any `[Field F]`,
`contractSpace F k (detPoly F n) = minorSpace F n (n - k)`. -/
theorem contractSpace_detPoly_eq_minorSpace (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) :
    contractSpace F k (detPoly F n) = minorSpace F n (n - k) := by
  classical
  apply le_antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    change contract g (detPoly F n) ∈ minorSpace F n (n - k)
    rw [MvPolynomial.mem_homogeneousSubmodule] at hg
    rw [MvPolynomial.as_sum g, contract_sum_left]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hdeg : μ.degree = k :=
      (weight_one_eq_degree μ).symm.trans (hg (MvPolynomial.mem_support_iff.mp hμ))
    have hsmul : MvPolynomial.monomial μ (g.coeff μ) =
        g.coeff μ • MvPolynomial.monomial μ (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsmul, contract_smul_left]
    refine Submodule.smul_mem _ _ ?_
    by_cases hacc : IsAcceptableMono μ
    · obtain ⟨hI, hJ, ε, hdet, _⟩ := contract_monomial_acceptable_det_perm F hacc hdeg
      rw [hdet]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨((μ.support.image Prod.fst)ᶜ, (μ.support.image Prod.snd)ᶜ), hI, hJ⟩, rfl⟩
    · rw [contract_monomial_detPoly_eq_zero_of_not_acceptable F hacc]
      exact Submodule.zero_mem _
  · rw [minorSpace, Submodule.span_le]
    rintro _ ⟨⟨⟨I, J⟩, hI, hJ⟩, rfl⟩
    rw [SetLike.mem_coe, mem_contractSpace_iff]
    have hIc : Iᶜ.card = k := by simp [Finset.card_compl, hI]; omega
    have hJc : Jᶜ.card = k := by simp [Finset.card_compl, hJ]; omega
    obtain ⟨hacc, hdeg, hIeq, hJeq⟩ := submatrixDiagFinsupp_props hIc hJc
    let μ := submatrixDiagFinsupp hIc hJc
    obtain ⟨hI', hJ', ε, hdet, _⟩ := contract_monomial_acceptable_det_perm F hacc hdeg
    refine ⟨(ε : F)⁻¹ • MvPolynomial.monomial μ 1, ?_, ?_⟩
    · rw [MvPolynomial.smul_eq_C_mul]
      have hmon : (MvPolynomial.monomial μ (1 : F)).IsHomogeneous k := by
        rw [← hdeg]; exact isHomogeneous_monomial_degree μ (1 : F)
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ ((ε : F)⁻¹)).mul hmon
    · have hεne : (ε : F) ≠ 0 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      rw [contract_smul_left, hdet, smul_smul, inv_mul_cancel₀ hεne, one_smul]
      exact detMinor_congr hI' hJ' hI hJ hIeq hJeq

/-- **Lemma 1.3 (Permanent Dual):** For `k ≤ n` and any `[Field F]`,
`contractSpace F k (permPoly F n) = permMinorSpace F n (n - k)`. -/
theorem contractSpace_permPoly_eq_permMinorSpace (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) :
    contractSpace F k (permPoly F n) = permMinorSpace F n (n - k) := by
  classical
  apply le_antisymm
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    change contract g (permPoly F n) ∈ permMinorSpace F n (n - k)
    rw [MvPolynomial.mem_homogeneousSubmodule] at hg
    rw [MvPolynomial.as_sum g, contract_sum_left]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have hdeg : μ.degree = k :=
      (weight_one_eq_degree μ).symm.trans (hg (MvPolynomial.mem_support_iff.mp hμ))
    have hsmul : MvPolynomial.monomial μ (g.coeff μ) =
        g.coeff μ • MvPolynomial.monomial μ (1 : F) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsmul, contract_smul_left]
    refine Submodule.smul_mem _ _ ?_
    by_cases hacc : IsAcceptableMono μ
    · obtain ⟨hI, hJ, _, _, hperm⟩ := contract_monomial_acceptable_det_perm F hacc hdeg
      rw [hperm]
      refine Submodule.subset_span ?_
      exact ⟨⟨((μ.support.image Prod.fst)ᶜ, (μ.support.image Prod.snd)ᶜ), hI, hJ⟩, rfl⟩
    · rw [contract_monomial_permPoly_eq_zero_of_not_acceptable F hacc]
      exact Submodule.zero_mem _
  · rw [permMinorSpace, Submodule.span_le]
    rintro _ ⟨⟨⟨I, J⟩, hI, hJ⟩, rfl⟩
    rw [SetLike.mem_coe, mem_contractSpace_iff]
    have hIc : Iᶜ.card = k := by simp [Finset.card_compl, hI]; omega
    have hJc : Jᶜ.card = k := by simp [Finset.card_compl, hJ]; omega
    obtain ⟨hacc, hdeg, hIeq, hJeq⟩ := submatrixDiagFinsupp_props hIc hJc
    let μ := submatrixDiagFinsupp hIc hJc
    obtain ⟨hI', hJ', _, _, hperm⟩ := contract_monomial_acceptable_det_perm F hacc hdeg
    refine ⟨MvPolynomial.monomial μ 1,
      by rw [← hdeg]; exact isHomogeneous_monomial_degree μ (1 : F), ?_⟩
    rw [hperm]
    exact permMinor_congr hI' hJ' hI hJ hIeq hJeq

/-- **Equation (5) (Determinant):** For every `[Field F]`, `n`, and `k`,
`hilbertFunc F (detPoly F n) k = (n.choose k)^2`. -/
theorem hilbertFunc_detPoly (F : Type*) [Field F] (n k : ℕ) :
    hilbertFunc F (detPoly F n) k = (n.choose k) ^ 2 := by
  rw [hilbertFunc_eq_finrank_contractSpace]
  by_cases hk : k ≤ n
  · rw [contractSpace_detPoly_eq_minorSpace F hk, finrank_minorSpace, Nat.choose_symm hk]
  · have hbot : contractSpace F k (detPoly F n) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      rw [Submodule.mem_bot]
      exact contract_eq_zero_of_lt ((MvPolynomial.mem_homogeneousSubmodule k g).mp hg)
        (detPoly_isHomogeneous F n) (by omega)
    rw [hbot, finrank_bot, Nat.choose_eq_zero_of_lt (by omega), zero_pow (by omega)]

/-- **Equation (5) (Permanent):** For every `[Field F]`, `n`, and `k`,
`hilbertFunc F (permPoly F n) k = (n.choose k)^2`. -/
theorem hilbertFunc_permPoly (F : Type*) [Field F] (n k : ℕ) :
    hilbertFunc F (permPoly F n) k = (n.choose k) ^ 2 := by
  rw [hilbertFunc_eq_finrank_contractSpace]
  by_cases hk : k ≤ n
  · rw [contractSpace_permPoly_eq_permMinorSpace F hk, finrank_permMinorSpace, Nat.choose_symm hk]
  · have hbot : contractSpace F k (permPoly F n) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      rw [Submodule.mem_bot]
      exact contract_eq_zero_of_lt ((MvPolynomial.mem_homogeneousSubmodule k g).mp hg)
        (permPoly_isHomogeneous F n) (by omega)
    rw [hbot, finrank_bot, Nat.choose_eq_zero_of_lt (by omega), zero_pow (by omega)]

/-- Vandermonde central binomial identity: `∑ k ≤ n, (n.choose k)^2 = (2 * n).choose n`. -/
theorem sum_choose_sq_eq_central (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n := by
  have h := Nat.add_choose_eq n n n
  rw [show n + n = 2 * n by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => n.choose i * n.choose j) n] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hkn, sq]

/-- **Equation (6) (Determinant):** Total dimension of the Artinian apolar algebra
`S / Ann(det_n)` is `(2 * n).choose n` over every `[Field F]`. -/
theorem finrank_quotient_apolarIdeal_detPoly (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (MvPolynomial (Fin n × Fin n) F ⧸ apolarIdeal (detPoly F n)) =
      (2 * n).choose n := by
  rw [(finrank_quotient_apolarIdeal F (detPoly_isHomogeneous F n)).2]
  simp_rw [hilbertFunc_detPoly]
  exact sum_choose_sq_eq_central n

/-- **Equation (6) (Permanent):** Total dimension of the Artinian apolar algebra
`S / Ann(perm_n)` is `(2 * n).choose n` over every `[Field F]`. -/
theorem finrank_quotient_apolarIdeal_permPoly (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (MvPolynomial (Fin n × Fin n) F ⧸ apolarIdeal (permPoly F n)) =
      (2 * n).choose n := by
  rw [(finrank_quotient_apolarIdeal F (permPoly_isHomogeneous F n)).2]
  simp_rw [hilbertFunc_permPoly]
  exact sum_choose_sq_eq_central n

/-! ## Section 4: Skew-Symmetric Pfaffians & Symmetric Hafnians (`Section 4` Core) -/

/-- Strictly upper-triangular matrix entry indices `(i, j)` with `i < j` in `Fin m`. -/
abbrev UpperIdx (m : ℕ) : Type := { p : Fin m × Fin m // p.1 < p.2 }

/-- Upper-triangular matrix entry indices `(i, j)` with `i ≤ j` in `Fin m` (including diagonal). -/
abbrev UpperLeIdx (m : ℕ) : Type := { p : Fin m × Fin m // p.1 ≤ p.2 }

/-- Canonical injection from strictly upper-triangular entries into full upper-triangular entries. -/
def upperToLeEmb (m : ℕ) : UpperIdx m ↪ UpperLeIdx m :=
  ⟨fun e => ⟨e.1, le_of_lt e.2⟩, fun _ _ h => Subtype.ext (congrArg (fun x : UpperLeIdx m => x.1) h)⟩

/-- Number of strictly upper-triangular entries in an `m × m` matrix is `m.choose 2`. -/
theorem card_upperIdx (m : ℕ) : Fintype.card (UpperIdx m) = m.choose 2 := by
  let S : Finset (Finset (Fin m)) := Finset.powersetCard 2 Finset.univ
  have hbij : (Finset.univ : Finset (UpperIdx m)).card = S.card := by
    refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin m))) ?_ ?_ ?_
    · intro e _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt e.2)⟩
    · intro e₁ _ e₂ _ hEq
      have h1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin m)) := by rw [← hEq]; simp
      have h2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin m)) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hlt1 := e₁.2
      have hlt2 := e₂.2
      apply Subtype.ext
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exfalso; exact ne_of_lt hlt1 (h1a.trans h2a.symm)
      · exact Prod.ext h1a h2b
      · exfalso; rw [h1b, h2a] at hlt1; exact lt_asymm hlt1 hlt2
      · exfalso; exact ne_of_lt hlt1 (h1b.trans h2b.symm)
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA.2
      by_cases hlt : a < b
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩, Finset.mem_univ _,
          Finset.pair_comm b a⟩
  rw [← Finset.card_univ, hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Even index `2 * i` inside `Fin (2 * n)`. -/
def evenFin {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.1, by omega⟩

/-- Odd index `2 * i + 1` inside `Fin (2 * n)`. -/
def oddFin {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i.1 + 1, by omega⟩

/-- Canonical `UpperIdx m` formed from any two distinct vertices `u ≠ v`. -/
def edgeOfPair {m : ℕ} (u v : Fin m) (h : u ≠ v) : UpperIdx m :=
  if huv : u < v then ⟨(u, v), huv⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp huv) h.symm⟩

/-- Two strictly upper-triangular edges are vertex-disjoint iff they share no endpoint. -/
def EdgeDisjoint {m : ℕ} (e₁ e₂ : UpperIdx m) : Prop :=
  e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2

instance {m : ℕ} (e₁ e₂ : UpperIdx m) : Decidable (EdgeDisjoint e₁ e₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Predicate selecting canonical perfect-matching permutations `F_{2n} ⊂ S_{2n}`:
each pair satisfies `σ(2i) < σ(2i + 1)` and left endpoints are strictly increasing. -/
def IsCanonicalMatching {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  (∀ i : Fin n, σ (evenFin i) < σ (oddFin i)) ∧
  (∀ i j : Fin n, i < j → σ (evenFin i) < σ (evenFin j))

instance {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : Decidable (IsCanonicalMatching σ) :=
  inferInstanceAs (Decidable ((∀ _, _) ∧ (∀ _ _, _ → _)))

/-- The finite set `F_{2n}` of canonical perfect-matching permutations of `Fin (2 * n)`. -/
def canonicalMatchings (n : ℕ) : Finset (Equiv.Perm (Fin (2 * n))) :=
  Finset.univ.filter (IsCanonicalMatching (n := n))

/-- The `i`-th edge `{σ(2i), σ(2i+1)}` of a permutation `σ : Equiv.Perm (Fin (2 * n))`. -/
def matchingEdge {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (i : Fin n) : UpperIdx (2 * n) :=
  edgeOfPair (σ (evenFin i)) (σ (oddFin i))
    (fun h => by
      have := σ.injective h
      have hval := congrArg Fin.val this
      simp [evenFin, oddFin] at hval)

/-- When `σ (evenFin i) < σ (oddFin i)`, `matchingEdge σ i` is `(σ (evenFin i), σ (oddFin i))`. -/
theorem matchingEdge_of_lt {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))} {i : Fin n}
    (hlt : σ (evenFin i) < σ (oddFin i)) :
    matchingEdge σ i = ⟨(σ (evenFin i), σ (oddFin i)), hlt⟩ := by
  simp [matchingEdge, edgeOfPair, hlt]

/-- Edge set of a permutation `σ : Equiv.Perm (Fin (2 * n))`. -/
def matchingEdgeSet {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : Finset (UpperIdx (2 * n)) :=
  Finset.univ.image (matchingEdge σ)

/-- Exponent vector `∑ i : Fin n, single (matchingEdge σ i) 1` of a matching `σ`. -/
noncomputable def matchingFinsupp {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    UpperIdx (2 * n) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (matchingEdge σ i) 1

/-- Monomial `∏ i : Fin n, X (matchingEdge σ i)` of a matching `σ`. -/
noncomputable def matchingMono (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin (2 * n))) : MvPolynomial (UpperIdx (2 * n)) R :=
  ∏ i : Fin n, MvPolynomial.X (matchingEdge σ i)

/-- Distinct slots of a permutation `σ` produce vertex-disjoint (hence distinct) edges. -/
theorem matchingEdge_disjoint {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) {i j : Fin n} (hij : i ≠ j) :
    EdgeDisjoint (matchingEdge σ i) (matchingEdge σ j) := by
  have hene : evenFin i ≠ evenFin j := fun h => hij (Fin.ext (by
    have := congrArg Fin.val h; simp [evenFin] at this; omega))
  have hone : oddFin i ≠ oddFin j := fun h => hij (Fin.ext (by
    have := congrArg Fin.val h; simp [oddFin] at this; omega))
  have heo1 : evenFin i ≠ oddFin j := fun h => by
    have := congrArg Fin.val h; simp [evenFin, oddFin] at this; omega
  have heo2 : oddFin i ≠ evenFin j := fun h => by
    have := congrArg Fin.val h; simp [evenFin, oddFin] at this; omega
  unfold matchingEdge edgeOfPair EdgeDisjoint
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    exact absurd (σ.injective h) (by assumption)

/-- `matchingEdge σ` is injective on `Fin n`. -/
theorem matchingEdge_injective {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    Function.Injective (matchingEdge σ) := by
  intro i j h
  by_contra hij
  exact (matchingEdge_disjoint σ hij).1 (congrArg (fun e => e.1.1) h)

/-- Support of `matchingFinsupp σ` equals `matchingEdgeSet σ`. -/
theorem support_matchingFinsupp {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    (matchingFinsupp σ).support = matchingEdgeSet σ := by
  ext e
  rw [Finsupp.mem_support_iff, matchingFinsupp, Finsupp.finsetSum_apply, matchingEdgeSet,
    Finset.mem_image]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_eq_of_ne (Ne.symm (hall i (Finset.mem_univ i)))]
  · rintro ⟨i, _, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [Finsupp.single_eq_of_ne (fun h => hj (matchingEdge_injective σ h.symm))]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Every entry of `matchingFinsupp σ` is at most `1`. -/
theorem matchingFinsupp_apply_le_one {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (e : UpperIdx (2 * n)) :
    matchingFinsupp σ e ≤ 1 := by
  unfold matchingFinsupp
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ i : Fin n, matchingEdge σ i = e
  · rcases h with ⟨i, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [Finsupp.single_eq_of_ne (fun h => hj (matchingEdge_injective σ h.symm))]
    · intro h; exact absurd (Finset.mem_univ i) h
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (h i))]
    omega

/-- Total degree of `matchingFinsupp σ` is `n`. -/
@[simp] theorem matchingFinsupp_degree {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    (matchingFinsupp σ).degree = n := by
  unfold matchingFinsupp
  rw [← weight_one_eq_degree, map_sum]
  simp [weight_one_eq_degree]

/-- `matchingMono R σ` equals `MvPolynomial.monomial (matchingFinsupp σ) 1`. -/
theorem matchingMono_eq_monomial (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin (2 * n))) :
    matchingMono R σ = MvPolynomial.monomial (matchingFinsupp σ) 1 := by
  unfold matchingMono matchingFinsupp
  have hgen : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X (matchingEdge σ i) : MvPolynomial (UpperIdx (2 * n)) R)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (matchingEdge σ i) 1) 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  exact hgen Finset.univ

/-- Equivalence decomposing `Fin (2 * n)` into pair index `Fin n` and parity `Fin 2`. -/
def finTwoMulEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Fin 2 where
  toFun x := (⟨x.1 / 2, by omega⟩, ⟨x.1 % 2, by omega⟩)
  invFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  left_inv x := by ext; simp; omega
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨b, hb⟩⟩
    ext <;> simp <;> omega

/-- Block permutation `blockPerm ρ : Equiv.Perm (Fin (2 * n))` permuting the `n` pairs
`(2i, 2i+1)` in lockstep according to `ρ : Equiv.Perm (Fin n)`. -/
def blockPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  (finTwoMulEquiv n).trans ((Equiv.prodCongr ρ (Equiv.refl (Fin 2))).trans (finTwoMulEquiv n).symm)

/-- Action of `blockPerm ρ` on `evenFin i`. -/
@[simp] theorem blockPerm_evenFin {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    blockPerm ρ (evenFin i) = evenFin (ρ i) := by
  ext
  simp [blockPerm, finTwoMulEquiv, evenFin]

/-- Action of `blockPerm ρ` on `oddFin i`. -/
@[simp] theorem blockPerm_oddFin {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    blockPerm ρ (oddFin i) = oddFin (ρ i) := by
  have hfin : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
  have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
  ext
  simp [blockPerm, finTwoMulEquiv, oddFin, hfin, hmod]

/-- `blockPerm` is multiplicative. -/
theorem blockPerm_mul {n : ℕ} (ρ₁ ρ₂ : Equiv.Perm (Fin n)) :
    blockPerm (ρ₁ * ρ₂) = blockPerm ρ₁ * blockPerm ρ₂ := by
  ext x
  simp only [blockPerm, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  rfl

/-- `blockPerm (Equiv.swap a b)` is the product of the two transpositions swapping even and odd
slots. -/
theorem blockPerm_swap {n : ℕ} (a b : Fin n) :
    blockPerm (Equiv.swap a b) =
      Equiv.swap (evenFin a) (evenFin b) * Equiv.swap (oddFin a) (oddFin b) := by
  have hene_o : ∀ i j : Fin n, evenFin i ≠ oddFin j := fun i j h => by
    have := congrArg Fin.val h; simp [evenFin, oddFin] at this; omega
  have he_inj : Function.Injective (evenFin (n := n)) := fun i j h =>
    Fin.ext (by have := congrArg Fin.val h; simp [evenFin] at this; omega)
  have ho_inj : Function.Injective (oddFin (n := n)) := fun i j h =>
    Fin.ext (by have := congrArg Fin.val h; simp [oddFin] at this; omega)
  ext x
  set k : Fin n := ⟨x.1 / 2, by omega⟩
  have hx : x = evenFin k ∨ x = oddFin k := by
    by_cases h : x.1 % 2 = 0
    · left; ext; simp [evenFin, k]; omega
    · right; ext; simp [oddFin, k]; omega
  rcases hx with hx | hx <;> rw [hx]
  · rw [blockPerm_evenFin, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hene_o k a) (hene_o k b)]
    by_cases h1 : k = a
    · subst h1; simp
    · by_cases h2 : k = b
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h => h1 (he_inj h)) (fun h => h2 (he_inj h))]
  · rw [blockPerm_oddFin, Equiv.Perm.mul_apply]
    by_cases h1 : k = a
    · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (hene_o a b).symm (hene_o b b).symm]
    · by_cases h2 : k = b
      · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (hene_o a a).symm (hene_o b a).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ho_inj h)) (fun h => h2 (ho_inj h)),
          Equiv.swap_apply_of_ne_of_ne (hene_o a k).symm (hene_o b k).symm]

/-- Every block-pair permutation `blockPerm ρ` is **even** (`sign = 1`). -/
theorem sign_blockPerm {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (blockPerm ρ) = 1 := by
  induction ρ using Equiv.Perm.swap_induction_on with
  | one =>
      have h1 : blockPerm (1 : Equiv.Perm (Fin n)) = 1 := by
        ext x; simp [blockPerm]
      rw [h1, map_one]
  | swap_mul ρ a b hab ih =>
      rw [blockPerm_mul, map_mul, ih, mul_one, blockPerm_swap, map_mul]
      have he : evenFin a ≠ evenFin b := fun h => hab (Fin.ext (by
        have := congrArg Fin.val h; simp [evenFin] at this; omega))
      have ho : oddFin a ≠ oddFin b := fun h => hab (Fin.ext (by
        have := congrArg Fin.val h; simp [oddFin] at this; omega))
      rw [Equiv.Perm.sign_swap he, Equiv.Perm.sign_swap ho]
      rfl

/-- **Same-Matching Sign Invariance (`sign_eq_of_matchingEdgeSet_eq`):**
Any two permutations `σ, τ` of `Fin (2 * n)` whose pairs are oriented `2i ↦ u < v ↤ 2i+1` and
which define the same set of `n` edges have equal sign `σ.sign = τ.sign`. -/
theorem sign_eq_of_matchingEdgeSet_eq {n : ℕ} {σ τ : Equiv.Perm (Fin (2 * n))}
    (hσ : ∀ i : Fin n, σ (evenFin i) < σ (oddFin i))
    (hτ : ∀ i : Fin n, τ (evenFin i) < τ (oddFin i))
    (hset : matchingEdgeSet σ = matchingEdgeSet τ) :
    Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
  have hex : ∀ i : Fin n, ∃ j : Fin n, matchingEdge σ j = matchingEdge τ i := by
    intro i
    have hmem : matchingEdge τ i ∈ matchingEdgeSet σ := by
      rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose ρFun hρFun using hex
  have hρ_inj : Function.Injective ρFun := by
    intro i₁ i₂ h
    have h1 := hρFun i₁
    rw [h, hρFun i₂] at h1
    exact matchingEdge_injective τ h1.symm
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective ρFun (Finite.injective_iff_bijective.mp hρ_inj)
  have hτ_eq : τ = σ * blockPerm ρ := by
    ext x
    have hx : x = evenFin ⟨x.1 / 2, by omega⟩ ∨ x = oddFin ⟨x.1 / 2, by omega⟩ := by
      by_cases h : x.1 % 2 = 0
      · left; ext; simp [evenFin]; omega
      · right; ext; simp [oddFin]; omega
    rcases hx with h | h <;> rw [h]
    · rw [Equiv.Perm.mul_apply, blockPerm_evenFin]
      have heq := hρFun ⟨x.1 / 2, by omega⟩
      rw [matchingEdge_of_lt (hσ _), matchingEdge_of_lt (hτ _)] at heq
      exact congrArg Fin.val (congrArg (fun e : UpperIdx (2 * n) => e.1.1) heq).symm
    · rw [Equiv.Perm.mul_apply, blockPerm_oddFin]
      have heq := hρFun ⟨x.1 / 2, by omega⟩
      rw [matchingEdge_of_lt (hσ _), matchingEdge_of_lt (hτ _)] at heq
      exact congrArg Fin.val (congrArg (fun e : UpperIdx (2 * n) => e.1.2) heq).symm
  rw [hτ_eq, map_mul, sign_blockPerm, mul_one]

/-- Two strictly monotone maps `Fin n → Fin m` with identical images are equal. -/
private theorem strictMono_eq_of_image_eq {n m : ℕ} {f g : Fin n → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  let S := Finset.univ.image f
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hf_eq : f = S.orderEmbOfFin hcard := by
    exact Finset.orderEmbOfFin_unique (s := S) hcard
      (f := OrderEmbedding.ofStrictMono f hf)
      (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x))
      (fun _ _ h => hf h)
  have hg_eq : g = S.orderEmbOfFin hcard := by
    exact Finset.orderEmbOfFin_unique (s := S) hcard
      (f := OrderEmbedding.ofStrictMono g hg)
      (fun x => by
        show g x ∈ S
        rw [show S = Finset.univ.image g from himg]
        exact Finset.mem_image_of_mem g (Finset.mem_univ x))
      (fun _ _ h => hg h)
  exact hf_eq.trans hg_eq.symm

/-- `matchingEdgeSet` is injective on `canonicalMatchings n`. -/
theorem matchingEdgeSet_injOn_canonicalMatchings {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin (2 * n))}
    (h1 : σ₁ ∈ canonicalMatchings n) (h2 : σ₂ ∈ canonicalMatchings n)
    (hset : matchingEdgeSet σ₁ = matchingEdgeSet σ₂) : σ₁ = σ₂ := by
  have hc1 := (Finset.mem_filter.mp h1).2
  have hc2 := (Finset.mem_filter.mp h2).2
  have himg_fst : ∀ σ, IsCanonicalMatching σ →
      Finset.univ.image (fun i : Fin n => σ (evenFin i)) =
        (matchingEdgeSet σ).image (fun e => e.1.1) := by
    intro σ hσ
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, matchingEdgeSet]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨matchingEdge σ i, ⟨i, rfl⟩, by rw [matchingEdge_of_lt (hσ.1 i)]⟩
    · rintro ⟨e, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [matchingEdge_of_lt (hσ.1 i)]⟩
  have heven : (fun i : Fin n => σ₁ (evenFin i)) = fun i : Fin n => σ₂ (evenFin i) :=
    strictMono_eq_of_image_eq hc1.2 hc2.2
      ((himg_fst σ₁ hc1).trans ((congrArg (Finset.image fun e => e.1.1) hset).trans
        (himg_fst σ₂ hc2).symm))
  have hodd : ∀ i : Fin n, σ₁ (oddFin i) = σ₂ (oddFin i) := by
    intro i
    have hmem : matchingEdge σ₁ i ∈ matchingEdgeSet σ₂ := by
      rw [← hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [matchingEdge_of_lt (hc1.1 i), matchingEdge_of_lt (hc2.1 j)] at hj
    have hfst : σ₂ (evenFin j) = σ₁ (evenFin i) := congrArg (fun e : UpperIdx (2 * n) => e.1.1) hj
    rw [congrFun heven i] at hfst
    have hij : j = i := by
      have := σ₂.injective hfst
      exact Fin.ext (by have := congrArg Fin.val this; simp [evenFin] at this; omega)
    subst hij
    exact (congrArg (fun e : UpperIdx (2 * n) => e.1.2) hj).symm
  ext x
  by_cases h : x.1 % 2 = 0
  · have hx : x = evenFin ⟨x.1 / 2, by omega⟩ := by ext; simp [evenFin]; omega
    rw [hx]; exact congrArg Fin.val (congrFun heven _)
  · have hx : x = oddFin ⟨x.1 / 2, by omega⟩ := by ext; simp [oddFin]; omega
    rw [hx]; exact congrArg Fin.val (hodd _)

/-- `matchingFinsupp` is injective on `canonicalMatchings n`. -/
theorem matchingFinsupp_injOn_canonicalMatchings {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin (2 * n))}
    (h1 : σ₁ ∈ canonicalMatchings n) (h2 : σ₂ ∈ canonicalMatchings n)
    (heq : matchingFinsupp σ₁ = matchingFinsupp σ₂) : σ₁ = σ₂ :=
  matchingEdgeSet_injOn_canonicalMatchings h1 h2
    (by rw [← support_matchingFinsupp, ← support_matchingFinsupp, heq])

/-- **Perfect Matching Realization Lemma (`exists_canonicalMatching_of_disjoint_edges`):**
Every `n`-element set `M` of pairwise vertex-disjoint strictly upper-triangular edges in
`Fin (2 * n)` is the edge set of a unique canonical matching `σ ∈ canonicalMatchings n`. -/
theorem exists_canonicalMatching_of_disjoint_edges {n : ℕ}
    {M : Finset (UpperIdx (2 * n))} (hcard : M.card = n)
    (hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → EdgeDisjoint e₁ e₂) :
    ∃ σ ∈ canonicalMatchings n, matchingEdgeSet σ = M := by
  let L : Finset (Fin (2 * n)) := M.image (fun e => e.1.1)
  have hLcard : L.card = n := by
    refine (Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq => ?_).trans hcard
    by_contra hne
    exact (hdisj e₁ h1 e₂ h2 hne).1 hEq
  let ιL : Fin n ↪o Fin (2 * n) := L.orderEmbOfFin hLcard
  have hex : ∀ i : Fin n, ∃ e ∈ M, e.1.1 = ιL i := by
    intro i
    have hmem : ιL i ∈ L := Finset.orderEmbOfFin_mem L hLcard i
    exact Finset.mem_image.mp hmem
  choose eSeq heSeq_mem heSeq_fst using hex
  have heSeq_inj : Function.Injective eSeq := by
    intro i j h
    have h1 := heSeq_fst i
    rw [h, heSeq_fst j] at h1
    exact ιL.injective h1.symm
  let f : Fin (2 * n) → Fin (2 * n) := fun x =>
    if x.1 % 2 = 0 then (eSeq ⟨x.1 / 2, by omega⟩).1.1
    else (eSeq ⟨x.1 / 2, by omega⟩).1.2
  have hf_even : ∀ i : Fin n, f (evenFin i) = (eSeq i).1.1 := by
    intro i
    have h1 : (evenFin i).1 % 2 = 0 := by simp [evenFin]
    have h2 : (⟨(evenFin i).1 / 2, by omega⟩ : Fin n) = i := by ext; simp [evenFin]
    simp [f, h1, h2]
  have hf_odd : ∀ i : Fin n, f (oddFin i) = (eSeq i).1.2 := by
    intro i
    have h1 : (oddFin i).1 % 2 ≠ 0 := by simp [oddFin]
    have h2 : (⟨(oddFin i).1 / 2, by omega⟩ : Fin n) = i := by ext; simp [oddFin]; omega
    simp [f, h1, h2]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    set i : Fin n := ⟨x.1 / 2, by omega⟩
    set j : Fin n := ⟨y.1 / 2, by omega⟩
    have hx : x = evenFin i ∨ x = oddFin i := by
      by_cases h : x.1 % 2 = 0
      · left; ext; simp [evenFin, i]; omega
      · right; ext; simp [oddFin, i]; omega
    have hy : y = evenFin j ∨ y = oddFin j := by
      by_cases h : y.1 % 2 = 0
      · left; ext; simp [evenFin, j]; omega
      · right; ext; simp [oddFin, j]; omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hxy ⊢
    · rw [hf_even, hf_even, heSeq_fst, heSeq_fst] at hxy
      rw [ιL.injective hxy]
    · exfalso
      rw [hf_even, hf_odd] at hxy
      by_cases hij : i = j
      · rw [hij] at hxy; exact ne_of_lt (eSeq j).2 hxy
      · exact (hdisj _ (heSeq_mem i) _ (heSeq_mem j) (fun h => hij (heSeq_inj h))).2.1 hxy
    · exfalso
      rw [hf_odd, hf_even] at hxy
      by_cases hij : i = j
      · rw [hij] at hxy; exact ne_of_lt (eSeq j).2 hxy.symm
      · exact (hdisj _ (heSeq_mem i) _ (heSeq_mem j) (fun h => hij (heSeq_inj h))).2.2.1 hxy
    · rw [hf_odd, hf_odd] at hxy
      by_cases hij : i = j
      · rw [hij]
      · exfalso
        exact (hdisj _ (heSeq_mem i) _ (heSeq_mem j) (fun h => hij (heSeq_inj h))).2.2.2 hxy
  let σ : Equiv.Perm (Fin (2 * n)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_can : σ ∈ canonicalMatchings n := by
    rw [canonicalMatchings, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      change f (evenFin i) < f (oddFin i)
      rw [hf_even, hf_odd]
      exact (eSeq i).2
    · intro i j hij
      change f (evenFin i) < f (evenFin j)
      rw [hf_even, hf_even, heSeq_fst, heSeq_fst]
      exact ιL.strictMono hij
  refine ⟨σ, hσ_can, ?_⟩
  have hcard_eq : (matchingEdgeSet σ).card = M.card := by
    rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective σ),
      Finset.card_univ, Fintype.card_fin, hcard]
  refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard_eq.symm)
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hlt : σ (evenFin i) < σ (oddFin i) := (Finset.mem_filter.mp hσ_can).2.1 i
  rw [matchingEdge_of_lt hlt]
  have heq : (⟨(σ (evenFin i), σ (oddFin i)), hlt⟩ : UpperIdx (2 * n)) = eSeq i := by
    apply Subtype.ext
    exact Prod.ext (hf_even i) (hf_odd i)
  rw [heq]
  exact heSeq_mem i

/-- **Equation (11) (`pfaffianPoly`):** The Pfaffian polynomial of a generic `2n × 2n` skew-symmetric
matrix in strictly upper-triangular variables `UpperIdx (2 * n)`. -/
noncomputable def pfaffianPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (UpperIdx (2 * n)) R :=
  ∑ σ ∈ canonicalMatchings n, (Equiv.Perm.sign σ : R) • matchingMono R σ

/-- **Equation (12) (`hafnianPoly`):** The Hafnian polynomial of a generic zero-diagonal `2n × 2n`
symmetric matrix in strictly upper-triangular variables `UpperIdx (2 * n)`. -/
noncomputable def hafnianPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (UpperIdx (2 * n)) R :=
  ∑ σ ∈ canonicalMatchings n, matchingMono R σ

/-- The Hafnian polynomial of a generic full `2n × 2n` symmetric matrix in `UpperLeIdx (2 * n)`
variables (diagonal variables do not appear). -/
noncomputable def hafnianFullSymmPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (UpperLeIdx (2 * n)) R :=
  MvPolynomial.rename (upperToLeEmb (2 * n)) (hafnianPoly R n)

/-- Coefficient of `pfaffianPoly R n` at `matchingFinsupp σ` (`σ ∈ F_{2n}`) is `(σ.sign : R)`. -/
theorem coeff_pfaffianPoly_matching {R : Type*} [CommRing R] {n : ℕ}
    {σ : Equiv.Perm (Fin (2 * n))} (hσ : σ ∈ canonicalMatchings n) :
    (pfaffianPoly R n).coeff (matchingFinsupp σ) = (Equiv.Perm.sign σ : R) := by
  rw [pfaffianPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single σ]
  · rw [MvPolynomial.coeff_smul, matchingMono_eq_monomial, MvPolynomial.coeff_monomial, ite_pos rfl,
      smul_eq_mul, mul_one]
  · intro τ hτ hne
    rw [MvPolynomial.coeff_smul, matchingMono_eq_monomial, MvPolynomial.coeff_monomial,
      ite_neg (fun h => hne (matchingFinsupp_injOn_canonicalMatchings hτ hσ h)), smul_zero]
  · intro h; exact absurd hσ h

/-- Coefficient of `pfaffianPoly R n` at any non-matching exponent vector is `0`. -/
theorem coeff_pfaffianPoly_eq_zero_of_not_matching {R : Type*} [CommRing R] {n : ℕ}
    {μ : UpperIdx (2 * n) →₀ ℕ} (hμ : ∀ σ ∈ canonicalMatchings n, matchingFinsupp σ ≠ μ) :
    (pfaffianPoly R n).coeff μ = 0 := by
  rw [pfaffianPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [MvPolynomial.coeff_smul, matchingMono_eq_monomial, MvPolynomial.coeff_monomial,
    ite_neg (hμ σ hσ), smul_zero]

/-- Coefficient of `hafnianPoly R n` at `matchingFinsupp σ` (`σ ∈ F_{2n}`) is `1`. -/
theorem coeff_hafnianPoly_matching {R : Type*} [CommRing R] {n : ℕ}
    {σ : Equiv.Perm (Fin (2 * n))} (hσ : σ ∈ canonicalMatchings n) :
    (hafnianPoly R n).coeff (matchingFinsupp σ) = 1 := by
  rw [hafnianPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single σ]
  · rw [matchingMono_eq_monomial, MvPolynomial.coeff_monomial, ite_pos rfl]
  · intro τ hτ hne
    rw [matchingMono_eq_monomial, MvPolynomial.coeff_monomial,
      ite_neg (fun h => hne (matchingFinsupp_injOn_canonicalMatchings hτ hσ h))]
  · intro h; exact absurd hσ h

/-- Coefficient of `hafnianPoly R n` at any non-matching exponent vector is `0`. -/
theorem coeff_hafnianPoly_eq_zero_of_not_matching {R : Type*} [CommRing R] {n : ℕ}
    {μ : UpperIdx (2 * n) →₀ ℕ} (hμ : ∀ σ ∈ canonicalMatchings n, matchingFinsupp σ ≠ μ) :
    (hafnianPoly R n).coeff μ = 0 := by
  rw [hafnianPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [matchingMono_eq_monomial, MvPolynomial.coeff_monomial, ite_neg (hμ σ hσ)]

/-- `pfaffianPoly R n` is homogeneous of degree `n`. -/
theorem pfaffianPoly_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (pfaffianPoly R n).IsHomogeneous n := by
  intro μ hμ
  by_cases hex : ∃ σ ∈ canonicalMatchings n, matchingFinsupp σ = μ
  · rcases hex with ⟨σ, _, rfl⟩
    exact (weight_one_eq_degree _).trans (matchingFinsupp_degree σ)
  · push Not at hex
    exact absurd (coeff_pfaffianPoly_eq_zero_of_not_matching hex) hμ

/-- `hafnianPoly R n` is homogeneous of degree `n`. -/
theorem hafnianPoly_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (hafnianPoly R n).IsHomogeneous n := by
  intro μ hμ
  by_cases hex : ∃ σ ∈ canonicalMatchings n, matchingFinsupp σ = μ
  · rcases hex with ⟨σ, _, rfl⟩
    exact (weight_one_eq_degree _).trans (matchingFinsupp_degree σ)
  · push Not at hex
    exact absurd (coeff_hafnianPoly_eq_zero_of_not_matching hex) hμ

/-- `hafnianFullSymmPoly R n` is homogeneous of degree `n`. -/
theorem hafnianFullSymmPoly_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (hafnianFullSymmPoly R n).IsHomogeneous n :=
  isHomogeneous_rename (upperToLeEmb (2 * n)) (hafnianPoly_isHomogeneous R n)

/-- `pfaffianPoly R n` is multilinear. -/
theorem pfaffianPoly_isMultilinear (R : Type*) [CommRing R] (n : ℕ) :
    IsMultilinear (pfaffianPoly R n) := by
  intro μ hμ e
  rw [MvPolynomial.mem_support_iff] at hμ
  by_cases hex : ∃ σ ∈ canonicalMatchings n, matchingFinsupp σ = μ
  · rcases hex with ⟨σ, _, rfl⟩; exact matchingFinsupp_apply_le_one σ e
  · push Not at hex; exact absurd (coeff_pfaffianPoly_eq_zero_of_not_matching hex) hμ

/-- `hafnianPoly R n` is multilinear. -/
theorem hafnianPoly_isMultilinear (R : Type*) [CommRing R] (n : ℕ) :
    IsMultilinear (hafnianPoly R n) := by
  intro μ hμ e
  rw [MvPolynomial.mem_support_iff] at hμ
  by_cases hex : ∃ σ ∈ canonicalMatchings n, matchingFinsupp σ = μ
  · rcases hex with ⟨σ, _, rfl⟩; exact matchingFinsupp_apply_le_one σ e
  · push Not at hex; exact absurd (coeff_hafnianPoly_eq_zero_of_not_matching hex) hμ

/-- `hafnianFullSymmPoly R n` is multilinear. -/
theorem hafnianFullSymmPoly_isMultilinear (R : Type*) [CommRing R] (n : ℕ) :
    IsMultilinear (hafnianFullSymmPoly R n) := by
  intro μ hμ e
  rw [hafnianFullSymmPoly, MvPolynomial.mem_support_iff] at hμ
  by_cases hex : ∃ δ : UpperIdx (2 * n) →₀ ℕ,
      Finsupp.mapDomain (upperToLeEmb (2 * n)) δ = μ
  · rcases hex with ⟨δ, rfl⟩
    rw [MvPolynomial.coeff_rename_mapDomain _ (upperToLeEmb (2 * n)).injective] at hμ
    by_cases he : ∃ e' : UpperIdx (2 * n), upperToLeEmb (2 * n) e' = e
    · rcases he with ⟨e', rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective (upperToLeEmb (2 * n)).injective]
      exact hafnianPoly_isMultilinear R n δ (MvPolynomial.mem_support_iff.mpr hμ) e'
    · push Not at he
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨e', h⟩; exact he e' h)]
      omega
  · push Not at hex
    rw [MvPolynomial.coeff_rename_eq_zero] at hμ
    · exact absurd rfl hμ
    · intro δ hδ; exact absurd hδ (hex δ)

/-- Even-cardinality vertex subsets `I ⊆ Fin (2 * n)` of size `2 * t`. -/
abbrev EvenSubset (n t : ℕ) : Type :=
  { I : Finset (Fin (2 * n)) // I.card = 2 * t }

/-- Cardinality of `EvenSubset n t` is `(2 * n).choose (2 * t)`. -/
theorem card_evenSubset (n t : ℕ) : Fintype.card (EvenSubset n t) = (2 * n).choose (2 * t) := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun I : Finset (Fin (2 * n)) => I.card = 2 * t) =
      Finset.powersetCard (2 * t) Finset.univ := by
    ext I; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Strictly upper-triangular variable embedding induced by an order-embedding `ι : Fin k ↪o Fin m`. -/
def embedUpperIdx {k m : ℕ} (ι : Fin k ↪o Fin m) : UpperIdx k ↪ UpperIdx m where
  toFun e := ⟨(ι e.1.1, ι e.1.2), ι.strictMono e.2⟩
  inj' _ _ h := Subtype.ext (Prod.ext
    (ι.injective (congrArg (fun e : UpperIdx m => e.1.1) h))
    (ι.injective (congrArg (fun e : UpperIdx m => e.1.2) h)))

/-- **Definition 4.2 (`pfaffianMinor`):** The `2t`-Pfaffian minor on vertex subset `I` of size `2t`. -/
noncomputable def pfaffianMinor (R : Type*) [CommRing R] {n t : ℕ}
    {I : Finset (Fin (2 * n))} (hI : I.card = 2 * t) :
    MvPolynomial (UpperIdx (2 * n)) R :=
  MvPolynomial.rename (embedUpperIdx (I.orderEmbOfFin hI)) (pfaffianPoly R t)

/-- The `2t`-Hafnian minor on vertex subset `I` of size `2t`. -/
noncomputable def hafnianMinor (R : Type*) [CommRing R] {n t : ℕ}
    {I : Finset (Fin (2 * n))} (hI : I.card = 2 * t) :
    MvPolynomial (UpperIdx (2 * n)) R :=
  MvPolynomial.rename (embedUpperIdx (I.orderEmbOfFin hI)) (hafnianPoly R t)

/-- Subspace `P_{2t}(X^{sk})` spanned by all `2t`-Pfaffian minors of a `2n × 2n` skew matrix. -/
noncomputable def pfaffianMinorSpace (F : Type*) [Field F] (n t : ℕ) :
    Submodule F (MvPolynomial (UpperIdx (2 * n)) F) :=
  Submodule.span F (Set.range fun I : EvenSubset n t => pfaffianMinor F I.2)

/-- Subspace `H_{2t}(X^s)` spanned by all `2t`-Hafnian minors of a `2n × 2n` symmetric matrix. -/
noncomputable def hafnianMinorSpace (F : Type*) [Field F] (n t : ℕ) :
    Submodule F (MvPolynomial (UpperIdx (2 * n)) F) :=
  Submodule.span F (Set.range fun I : EvenSubset n t => hafnianMinor F I.2)

/-- Vertex set covered by an edge-monomial `μ : UpperIdx m →₀ ℕ`. -/
def edgeMonoVertices {m : ℕ} (μ : UpperIdx m →₀ ℕ) : Finset (Fin m) :=
  μ.support.image (fun e => e.1.1) ∪ μ.support.image (fun e => e.1.2)

/-- Helper: vertex set of `Finsupp.mapDomain (embedUpperIdx ι) (matchingFinsupp σ)` equals `I`. -/
private theorem edgeMonoVertices_mapDomain_matching {n t : ℕ}
    {I : Finset (Fin (2 * n))} (hI : I.card = 2 * t)
    {σ : Equiv.Perm (Fin (2 * t))} (hσ : σ ∈ canonicalMatchings t) :
    edgeMonoVertices (Finsupp.mapDomain (embedUpperIdx (I.orderEmbOfFin hI)) (matchingFinsupp σ)) =
      I := by
  classical
  let ι := I.orderEmbOfFin hI
  let emb := embedUpperIdx ι
  have hsupp : (Finsupp.mapDomain emb (matchingFinsupp σ)).support =
      (matchingEdgeSet σ).image emb := by
    rw [support_mapDomain_of_injective emb.injective, support_matchingFinsupp]
  ext v
  rw [edgeMonoVertices, hsupp]
  simp only [Finset.mem_union, Finset.mem_image, matchingEdgeSet]
  have hσ_can := (Finset.mem_filter.mp hσ).2
  constructor
  · rintro (⟨_, ⟨_, ⟨i, _, rfl⟩, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨i, _, rfl⟩, rfl⟩, rfl⟩)
    · exact Finset.orderEmbOfFin_mem I hI _
    · exact Finset.orderEmbOfFin_mem I hI _
  · intro hv
    have hrange : v ∈ Set.range (I.orderEmbOfFin hI) := by
      rw [Finset.range_orderEmbOfFin I hI]; exact hv
    rcases hrange with ⟨x, rfl⟩
    let y := σ.symm x
    set i : Fin t := ⟨y.1 / 2, by omega⟩
    have hy : y = evenFin i ∨ y = oddFin i := by
      by_cases h : y.1 % 2 = 0
      · left; ext; simp [evenFin, i]; omega
      · right; ext; simp [oddFin, i]; omega
    rcases hy with hye | hyo
    · left
      have hσeq : σ (evenFin i) = x := by rw [← hye]; exact σ.apply_symm_apply x
      refine ⟨emb (matchingEdge σ i), ⟨matchingEdge σ i, ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
      change ι (matchingEdge σ i).1.1 = ι x
      rw [matchingEdge_of_lt (hσ_can.1 i)]
      exact congrArg ι hσeq
    · right
      have hσeq : σ (oddFin i) = x := by rw [← hyo]; exact σ.apply_symm_apply x
      refine ⟨emb (matchingEdge σ i), ⟨matchingEdge σ i, ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
      change ι (matchingEdge σ i).1.2 = ι x
      rw [matchingEdge_of_lt (hσ_can.1 i)]
      exact congrArg ι hσeq

/-- Every monomial in `pfaffianMinor R hI` covers exactly vertex set `I`. -/
theorem edgeMonoVertices_of_mem_pfaffianMinor {R : Type*} [CommRing R] {n t : ℕ}
    {I : Finset (Fin (2 * n))} (hI : I.card = 2 * t)
    {μ : UpperIdx (2 * n) →₀ ℕ} (hμ : μ ∈ (pfaffianMinor R hI).support) :
    edgeMonoVertices μ = I := by
  classical
  let emb := embedUpperIdx (I.orderEmbOfFin hI)
  rw [pfaffianMinor, pfaffianPoly, map_sum, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_sum] at hμ
  have hex : ∃ σ ∈ canonicalMatchings t,
      (MvPolynomial.rename emb ((Equiv.Perm.sign σ : R) • matchingMono R σ)).coeff μ ≠ 0 := by
    by_contra hall; push Not at hall; exact hμ (Finset.sum_eq_zero hall)
  rcases hex with ⟨σ, hσ, hne⟩
  rw [map_smul, MvPolynomial.coeff_smul, matchingMono_eq_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hEq
  · subst hEq; exact edgeMonoVertices_mapDomain_matching hI hσ
  · simp at hne

/-- Every monomial in `hafnianMinor R hI` covers exactly vertex set `I`. -/
theorem edgeMonoVertices_of_mem_hafnianMinor {R : Type*} [CommRing R] {n t : ℕ}
    {I : Finset (Fin (2 * n))} (hI : I.card = 2 * t)
    {μ : UpperIdx (2 * n) →₀ ℕ} (hμ : μ ∈ (hafnianMinor R hI).support) :
    edgeMonoVertices μ = I := by
  classical
  let emb := embedUpperIdx (I.orderEmbOfFin hI)
  rw [hafnianMinor, hafnianPoly, map_sum, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_sum] at hμ
  have hex : ∃ σ ∈ canonicalMatchings t,
      (MvPolynomial.rename emb (matchingMono R σ)).coeff μ ≠ 0 := by
    by_contra hall; push Not at hall; exact hμ (Finset.sum_eq_zero hall)
  rcases hex with ⟨σ, hσ, hne⟩
  rw [matchingMono_eq_monomial, MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hEq
  · subst hEq; exact edgeMonoVertices_mapDomain_matching hI hσ
  · simp at hne

/-- The identity permutation `1` belongs to `canonicalMatchings t`. -/
theorem one_mem_canonicalMatchings (t : ℕ) : (1 : Equiv.Perm (Fin (2 * t))) ∈ canonicalMatchings t := by
  rw [canonicalMatchings, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_, fun i j hij => ?_⟩
  · simp [evenFin, oddFin]
  · simp only [Equiv.Perm.one_apply, evenFin, Fin.mk_lt_mk]
    have : i.1 < j.1 := hij
    omega

/-- **Zero-Black-Box Disjoint-Support Linear Independence of `2t`-Pfaffians (`Corollary 4.4`):**
Over every `[Field F]`, all `(2 * n).choose (2 * t)` Pfaffian minors are linearly independent. -/
theorem pfaffianMinor_linearIndependent (F : Type*) [Field F] (n t : ℕ) :
    LinearIndependent F (fun I : EvenSubset n t => pfaffianMinor F I.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc I
  let emb := embedUpperIdx (I.1.orderEmbOfFin I.2)
  let μ := Finsupp.mapDomain emb (matchingFinsupp (1 : Equiv.Perm (Fin (2 * t))))
  have hdiag : (pfaffianMinor F I.2).coeff μ = 1 := by
    simp only [μ, pfaffianMinor]
    rw [MvPolynomial.coeff_rename_mapDomain _ emb.injective,
      coeff_pfaffianPoly_matching (one_mem_canonicalMatchings t)]
    simp
  have hver : edgeMonoVertices μ = I.1 :=
    edgeMonoVertices_of_mem_pfaffianMinor I.2
      (MvPolynomial.mem_support_iff.mpr (by rw [hdiag]; exact one_ne_zero))
  have h0 := congrArg (fun f : MvPolynomial (UpperIdx (2 * n)) F => f.coeff μ) hc
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_zero', smul_eq_mul] at h0
  rw [Finset.sum_eq_single I] at h0
  · rw [hdiag, mul_one] at h0; exact h0
  · intro J _ hne
    have hJ0 : (pfaffianMinor F J.2).coeff μ = 0 := by
      by_contra hJne
      have hJver := edgeMonoVertices_of_mem_pfaffianMinor J.2 (MvPolynomial.mem_support_iff.mpr hJne)
      exact hne (Subtype.ext (hJver.symm.trans hver))
    rw [hJ0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ I) h

/-- **Zero-Black-Box Disjoint-Support Linear Independence of `2t`-Hafnians:**
Over every `[Field F]`, all `(2 * n).choose (2 * t)` Hafnian minors are linearly independent. -/
theorem hafnianMinor_linearIndependent (F : Type*) [Field F] (n t : ℕ) :
    LinearIndependent F (fun I : EvenSubset n t => hafnianMinor F I.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc I
  let emb := embedUpperIdx (I.1.orderEmbOfFin I.2)
  let μ := Finsupp.mapDomain emb (matchingFinsupp (1 : Equiv.Perm (Fin (2 * t))))
  have hdiag : (hafnianMinor F I.2).coeff μ = 1 := by
    simp only [μ, hafnianMinor]
    rw [MvPolynomial.coeff_rename_mapDomain _ emb.injective,
      coeff_hafnianPoly_matching (one_mem_canonicalMatchings t)]
  have hver : edgeMonoVertices μ = I.1 :=
    edgeMonoVertices_of_mem_hafnianMinor I.2
      (MvPolynomial.mem_support_iff.mpr (by rw [hdiag]; exact one_ne_zero))
  have h0 := congrArg (fun f : MvPolynomial (UpperIdx (2 * n)) F => f.coeff μ) hc
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeff_zero', smul_eq_mul] at h0
  rw [Finset.sum_eq_single I] at h0
  · rw [hdiag, mul_one] at h0; exact h0
  · intro J _ hne
    have hJ0 : (hafnianMinor F J.2).coeff μ = 0 := by
      by_contra hJne
      have hJver := edgeMonoVertices_of_mem_hafnianMinor J.2 (MvPolynomial.mem_support_iff.mpr hJne)
      exact hne (Subtype.ext (hJver.symm.trans hver))
    rw [hJ0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ I) h

/-- Dimension of the `2t`-Pfaffian minor space is `(2 * n).choose (2 * t)`. -/
theorem finrank_pfaffianMinorSpace (F : Type*) [Field F] (n t : ℕ) :
    Module.finrank F (pfaffianMinorSpace F n t) = (2 * n).choose (2 * t) := by
  rw [pfaffianMinorSpace, finrank_span_eq_card (pfaffianMinor_linearIndependent F n t),
    card_evenSubset]

/-- Dimension of the `2t`-Hafnian minor space is `(2 * n).choose (2 * t)`. -/
theorem finrank_hafnianMinorSpace (F : Type*) [Field F] (n t : ℕ) :
    Module.finrank F (hafnianMinorSpace F n t) = (2 * n).choose (2 * t) := by
  rw [hafnianMinorSpace, finrank_span_eq_card (hafnianMinor_linearIndependent F n t),
    card_evenSubset]

/-- Even binomial sum identity (`Corollary 4.4`):
`∑ t ∈ Finset.range (n + 1), (2 * n).choose (2 * t) = 2 ^ (2 * n - 1)` for every `n ≥ 1`. -/
theorem sum_choose_even_eq_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.range (n + 1), (2 * n).choose (2 * t) = 2 ^ (2 * n - 1) := by
  have hsum_all : ∑ k ∈ Finset.range (2 * n + 1), ((2 * n).choose k : ℤ) = (2 : ℤ) ^ (2 * n) := by
    have := Nat.sum_range_choose (2 * n)
    exact_mod_cast this
  have halt : ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * ((2 * n).choose k : ℤ) = 0 := by
    have hbin := add_pow (-1 : ℤ) (1 : ℤ) (2 * n)
    have hzero : (-1 + 1 : ℤ) ^ (2 * n) = 0 := by
      rw [neg_add_cancel, zero_pow (by omega)]
    rw [hzero] at hbin
    symm
    simpa [one_pow, mul_one] using hbin
  have hcomb : ∑ k ∈ Finset.range (2 * n + 1),
      (1 + (-1 : ℤ) ^ k) * ((2 * n).choose k : ℤ) = (2 : ℤ) ^ (2 * n) := by
    have h1 : ∑ k ∈ Finset.range (2 * n + 1),
        (1 + (-1 : ℤ) ^ k) * ((2 * n).choose k : ℤ) =
      (∑ k ∈ Finset.range (2 * n + 1), ((2 * n).choose k : ℤ)) +
      (∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * ((2 * n).choose k : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hsum_all, halt, add_zero]
  have hsplit : ∑ k ∈ Finset.range (2 * n + 1),
      (1 + (-1 : ℤ) ^ k) * ((2 * n).choose k : ℤ) =
      2 * ∑ t ∈ Finset.range (n + 1), ((2 * n).choose (2 * t) : ℤ) := by
    rw [Finset.mul_sum]
    have hstep : ∀ m : ℕ,
        ∑ k ∈ Finset.range (2 * m + 1), (1 + (-1 : ℤ) ^ k) * ((2 * n).choose k : ℤ) =
          ∑ t ∈ Finset.range (m + 1), 2 * ((2 * n).choose (2 * t) : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih,
            Finset.sum_range_succ (n := m + 1)]
          have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
            rw [pow_succ, pow_mul]; norm_num
          have heven : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
            rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
          rw [hodd, heven, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
          ring
    exact hstep n
  rw [hsplit] at hcomb
  have hpow : (2 : ℤ) ^ (2 * n) = 2 * (2 : ℤ) ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
  rw [hpow] at hcomb
  have hcancel : ∑ t ∈ Finset.range (n + 1), ((2 * n).choose (2 * t) : ℤ) =
      (2 : ℤ) ^ (2 * n - 1) :=
    mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hcomb
  exact_mod_cast hcancel

end PNP.Shafiei12ApolarIdealCore
