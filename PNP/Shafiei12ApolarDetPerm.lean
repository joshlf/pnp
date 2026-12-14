/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Shafiei12ApolarIdealCore

/-!
# Shafiei (2015) Apolar Ideals of Generic Determinants, Permanents & Rectangular Minors

This module formalizes Section 2.2 of Masoumeh Shafiei's *"Apolarity for determinants and
permanents of generic matrices"* (*Journal of Commutative Algebra* **7**(1):89–117, 2015,
`doi:10.1216/jca-2015-7-1-89`, `arXiv:1212.0515v2`) over an arbitrary `[Field F]` (including
characteristic `2`), together with explicit errata repairs and counterexample witnesses:

1. **Degree-2 Generators `U_D`, `P_D`, `M_D` & Lemmas 2.2, 2.4, 2.6, 2.7, 2.9 (`Section 1`):**
   - Defines `unacceptableGenSet`, `perm2x2GenSet`, `det2x2GenSet`, `idealUD`, `idealPDUD`, and
     `idealMDUD`.
   - Proves **Lemma 2.2** (`perm2x2_contract_detPoly` and dual `det2x2_contract_permPoly`),
     **Corollary 2.4**, and **Lemma 2.9** over every commutative ring `R`.
   - Proves **Lemma 2.6** (`lem2_6_PD_MD_isCompl`) guarded by `(2 : F) ≠ 0` (fixing the `L257`
     sign typo), proves `finrank = (n.choose 2)^2` for both `P_D` and `M_D`, and exhibits an
     explicit `ZMod 2` witness (`lem2_6_fails_char2`) showing why `(2 : F) ≠ 0` is necessary for
     `P_D ∩ M_D = ⊥` while Theorems 2.12 and 2.13 remain valid over `ZMod 2`.
2. **Repaired Proposition 2.10 & Errata `[SH12-E1, E2]` (`Section 2`):**
   - Proves `prop2_10_det` and `prop2_10_perm` over every `[Field F]` via characteristic-free
     transposition induction on `Equiv.Perm (Fin n)`.
   - Provides the explicit `[SH12-E1]` negative witness (`erratum_E1_minor_fails_annihilate_det3`:
     `det2x2 (1,2; 1,2) ◦ det_3 = 2 • X (0, 0) ≠ 0` when `(2 : F) ≠ 0`), the repaired `n = 3`
     permanent binomial identity (`erratum_E1_repaired_n3_permanent_identity`), and the
     constructive `[SH12-E2]` bridging permutation lemma (`erratum_E2_constructive_bridge_perm`)
     for all `n ≥ 3`.
3. **Repaired Corollary 2.11 (`[SH12-E3]`), Theorem 2.12 & Theorem 2.13 (`Section 3`):**
   - Closes the subring-vs-full-ring gap in Corollary 2.11 via direct-sum support decomposition
     indexed by `k × k` row-column pairs `(I, J)`, proving `cor2_11_det`, `cor2_11_perm`,
     **Lemma 2.7** (`lem2_7_det_deg2`), **Theorem 2.12** (`apolarIdeal (detPoly F n) = idealPDUD F n`),
     and **Theorem 2.13** (`apolarIdeal (permPoly F n) = idealMDUD F n`) over every `[Field F]`.
4. **Rectangular `m × n` Matrix Minors (`Corollary 2.14` & Permanent Dual, `Section 4`):**
   - Proves **Corollary 2.14** (`cor2_14_rect_det_minors`) and its permanent dual
     (`cor2_14_rect_perm_minors`): for every `m ≤ n` and every `[Field F]`, the common apolar
     ideal of all `m × m` minors (resp. permanents) of a generic `m × n` matrix is generated in
     degree `2` by all `2 × 2` permanents (resp. minors) and degree-2 unacceptable monomials.
-/

set_option autoImplicit false

namespace PNP.Shafiei12ApolarDetPerm

open scoped BigOperators
open PNP.CaiChenLiCharNe2HessianCore
open PNP.Shafiei12ApolarIdealCore

private theorem ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private theorem coeff_zero' {σ R : Type*} [CommSemiring R] (μ : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by simp

private theorem coeff_add' {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_sub' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p - q).coeff μ = p.coeff μ - q.coeff μ := by
  rw [sub_eq_add_neg, coeff_add', MvPolynomial.coeff_neg, ← sub_eq_add_neg]

/-! ## Section 1: Degree-2 Generators `U_D`, `P_D`, `M_D` & Lemmas 2.2, 2.4, 2.6, 2.9 -/

/-- The `2 × 2` subpermanent `X (i, j) * X (k, l) + X (i, l) * X (k, j)` in `Fin m × Fin n`. -/
noncomputable def perm2x2 (R : Type*) [CommSemiring R] {m n : ℕ}
    (i k : Fin m) (j l : Fin n) : MvPolynomial (Fin m × Fin n) R :=
  MvPolynomial.X (i, j) * MvPolynomial.X (k, l) + MvPolynomial.X (i, l) * MvPolynomial.X (k, j)

/-- The `2 × 2` subdeterminant (minor) `X (i, j) * X (k, l) - X (i, l) * X (k, j)`. -/
noncomputable def det2x2 (R : Type*) [CommRing R] {m n : ℕ}
    (i k : Fin m) (j l : Fin n) : MvPolynomial (Fin m × Fin n) R :=
  MvPolynomial.X (i, j) * MvPolynomial.X (k, l) - MvPolynomial.X (i, l) * MvPolynomial.X (k, j)

/-- Degree-2 unacceptable monomial generators on a rectangular `m × n` matrix:
all `X p * X q` sharing a row (`p.1 = q.1`) or column (`p.2 = q.2`, including squares `p = q`). -/
def unacceptableGenSetRect (R : Type*) [CommSemiring R] (m n : ℕ) :
    Set (MvPolynomial (Fin m × Fin n) R) :=
  { g | ∃ p q : Fin m × Fin n, (p.1 = q.1 ∨ p.2 = q.2) ∧ g = MvPolynomial.X p * MvPolynomial.X q }

/-- All `2 × 2` subpermanents `perm2x2 R i k j l` (`i < k`, `j < l`) of an `m × n` matrix. -/
def perm2x2GenSetRect (R : Type*) [CommSemiring R] (m n : ℕ) :
    Set (MvPolynomial (Fin m × Fin n) R) :=
  { g | ∃ (i k : Fin m) (j l : Fin n), i < k ∧ j < l ∧ g = perm2x2 R i k j l }

/-- All `2 × 2` subdeterminants `det2x2 R i k j l` (`i < k`, `j < l`) of an `m × n` matrix. -/
def det2x2GenSetRect (R : Type*) [CommRing R] (m n : ℕ) :
    Set (MvPolynomial (Fin m × Fin n) R) :=
  { g | ∃ (i k : Fin m) (j l : Fin n), i < k ∧ j < l ∧ g = det2x2 R i k j l }

/-- Square `n × n` specialization of degree-2 unacceptable generators (`U_D`). -/
abbrev unacceptableGenSet (R : Type*) [CommSemiring R] (n : ℕ) :
    Set (MvPolynomial (Fin n × Fin n) R) :=
  unacceptableGenSetRect R n n

/-- Square `n × n` specialization of `2 × 2` subpermanent generators (`P_D`). -/
abbrev perm2x2GenSet (R : Type*) [CommSemiring R] (n : ℕ) :
    Set (MvPolynomial (Fin n × Fin n) R) :=
  perm2x2GenSetRect R n n

/-- Square `n × n` specialization of `2 × 2` subdeterminant generators (`M_D`). -/
abbrev det2x2GenSet (R : Type*) [CommRing R] (n : ℕ) :
    Set (MvPolynomial (Fin n × Fin n) R) :=
  det2x2GenSetRect R n n

/-- Ideal generated by all degree-2 unacceptable monomials of an `m × n` matrix. -/
noncomputable def idealUDRect (R : Type*) [CommRing R] (m n : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) R) :=
  Ideal.span (unacceptableGenSetRect R m n)

/-- Ideal `(P_D + U_D)` generated in degree 2 on an `m × n` matrix. -/
noncomputable def idealPDUDRect (R : Type*) [CommRing R] (m n : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) R) :=
  Ideal.span (perm2x2GenSetRect R m n ∪ unacceptableGenSetRect R m n)

/-- Ideal `(M_D + U_D)` generated in degree 2 on an `m × n` matrix. -/
noncomputable def idealMDUDRect (R : Type*) [CommRing R] (m n : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) R) :=
  Ideal.span (det2x2GenSetRect R m n ∪ unacceptableGenSetRect R m n)

/-- Square `n × n` unacceptable ideal `(U_D)`. -/
noncomputable abbrev idealUD (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n × Fin n) R) :=
  idealUDRect R n n

/-- Square `n × n` apolar candidate ideal `(P_D + U_D)` for `det_n`. -/
noncomputable abbrev idealPDUD (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n × Fin n) R) :=
  idealPDUDRect R n n

/-- Square `n × n` apolar candidate ideal `(M_D + U_D)` for `perm_n`. -/
noncomputable abbrev idealMDUD (R : Type*) [CommRing R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n × Fin n) R) :=
  idealMDUDRect R n n

/-- Vector subspace `P_D` spanned by all `2 × 2` permanents of `D`. -/
noncomputable def spacePD (F : Type*) [Field F] (n : ℕ) :
    Submodule F (MvPolynomial (Fin n × Fin n) F) :=
  Submodule.span F (perm2x2GenSet F n)

/-- Vector subspace `M_D` spanned by all `2 × 2` minors of `D`. -/
noncomputable def spaceMD (F : Type*) [Field F] (n : ℕ) :
    Submodule F (MvPolynomial (Fin n × Fin n) F) :=
  Submodule.span F (det2x2GenSet F n)

/-- Vector subspace `U_D` spanned by all degree-2 unacceptable monomials of `D`. -/
noncomputable def spaceUD (F : Type*) [Field F] (n : ℕ) :
    Submodule F (MvPolynomial (Fin n × Fin n) F) :=
  Submodule.span F (unacceptableGenSet F n)

/-- Vector subspace of degree-`k` acceptable polynomials (`Definition 2.5`). -/
noncomputable def acceptableSpace (F : Type*) [Field F] (n k : ℕ) :
    Submodule F (MvPolynomial (Fin n × Fin n) F) :=
  Submodule.span F { p | ∃ μ : (Fin n × Fin n) →₀ ℕ,
    μ.degree = k ∧ IsAcceptableMono μ ∧ p = MvPolynomial.monomial μ 1 }

/-- Helper: `perm2x2 R i k j l` belongs to `idealPDUDRect R m n` for any `i ≠ k`, `j ≠ l`. -/
theorem perm2x2_mem_idealPDUDRect (R : Type*) [CommRing R] {m n : ℕ}
    {i k : Fin m} {j l : Fin n} (hik : i ≠ k) (hjl : j ≠ l) :
    perm2x2 R i k j l ∈ idealPDUDRect R m n := by
  have hmem : ∀ a b : Fin m, ∀ c d : Fin n, a < b → c < d →
      perm2x2 R a b c d ∈ idealPDUDRect R m n := fun a b c d hab hcd =>
    Ideal.subset_span (Or.inl ⟨a, b, c, d, hab, hcd, rfl⟩)
  rcases lt_or_gt_of_ne hik with hik' | hki' <;> rcases lt_or_gt_of_ne hjl with hjl' | hlj'
  · exact hmem i k j l hik' hjl'
  · have hEq : perm2x2 R i k j l = perm2x2 R i k l j := by unfold perm2x2; ring
    rw [hEq]; exact hmem i k l j hik' hlj'
  · have hEq : perm2x2 R i k j l = perm2x2 R k i j l := by unfold perm2x2; ring
    rw [hEq]; exact hmem k i j l hki' hjl'
  · have hEq : perm2x2 R i k j l = perm2x2 R k i l j := by unfold perm2x2; ring
    rw [hEq]; exact hmem k i l j hki' hlj'

/-- Helper: `det2x2 R i k j l` belongs to `idealMDUDRect R m n` for any `i ≠ k`, `j ≠ l`. -/
theorem det2x2_mem_idealMDUDRect (R : Type*) [CommRing R] {m n : ℕ}
    {i k : Fin m} {j l : Fin n} (hik : i ≠ k) (hjl : j ≠ l) :
    det2x2 R i k j l ∈ idealMDUDRect R m n := by
  have hmem : ∀ a b : Fin m, ∀ c d : Fin n, a < b → c < d →
      det2x2 R a b c d ∈ idealMDUDRect R m n := fun a b c d hab hcd =>
    Ideal.subset_span (Or.inl ⟨a, b, c, d, hab, hcd, rfl⟩)
  rcases lt_or_gt_of_ne hik with hik' | hki' <;> rcases lt_or_gt_of_ne hjl with hjl' | hlj'
  · exact hmem i k j l hik' hjl'
  · have hEq : det2x2 R i k j l = -det2x2 R i k l j := by unfold det2x2; ring
    rw [hEq]; exact (idealMDUDRect R m n).neg_mem (hmem i k l j hik' hlj')
  · have hEq : det2x2 R i k j l = -det2x2 R k i j l := by unfold det2x2; ring
    rw [hEq]; exact (idealMDUDRect R m n).neg_mem (hmem k i j l hki' hjl')
  · have hEq : det2x2 R i k j l = det2x2 R k i l j := by unfold det2x2; ring
    rw [hEq]; exact hmem k i l j hki' hlj'

/-- Helper: transposing rows `i, k` swaps `(i, j)+(k, l)` with `(i, l)+(k, j)` in `permFinsupp`. -/
private theorem permFinsupp_swap_rows {n : ℕ} {i k j l : Fin n} (hik : i ≠ k)
    {σ : Equiv.Perm (Fin n)} (hi : σ i = j) (hk : σ k = l) :
    permFinsupp (σ * Equiv.swap i k) +
      (Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) =
    permFinsupp σ + (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) := by
  ext p
  rcases p with ⟨r, c⟩
  simp only [Finsupp.add_apply, permFinsupp_apply, Finsupp.single_apply]
  by_cases h1 : r = i
  · subst h1
    have hsw : (σ * Equiv.swap r k) r = l := by simp [Equiv.Perm.mul_apply, hk]
    rw [hsw, hi]
    by_cases h2 : c = j
    · subst h2
      by_cases h3 : c = l
      · subst h3; simp [Prod.ext_iff, Ne.symm hik]
      · simp [h3, Ne.symm h3, Prod.ext_iff, Ne.symm hik]
    · by_cases h3 : c = l
      · subst h3; simp [h2, Ne.symm h2, Prod.ext_iff, Ne.symm hik]
      · simp [h2, Ne.symm h2, h3, Ne.symm h3, Prod.ext_iff, Ne.symm hik]
  · by_cases h2 : r = k
    · subst h2
      have hsw : (σ * Equiv.swap i r) r = j := by simp [Equiv.Perm.mul_apply, hi]
      rw [hsw, hk]
      by_cases h3 : c = j
      · subst h3
        by_cases h4 : c = l
        · subst h4; simp [Prod.ext_iff, Ne.symm h1]
        · simp [h4, Ne.symm h4, Prod.ext_iff, Ne.symm h1]
      · by_cases h4 : c = l
        · subst h4; simp [h3, Ne.symm h3, Prod.ext_iff, Ne.symm h1]
        · simp [h3, Ne.symm h3, h4, Ne.symm h4, Prod.ext_iff, Ne.symm h1]
    · have hsw : (σ * Equiv.swap i k) r = σ r := by
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsw]
      simp [Prod.ext_iff, Ne.symm h1, Ne.symm h2]

/-- **Lemma 2.2:** Every `2 × 2` permanent of `D` annihilates `detPoly R n` over any commutative
ring `R`. -/
theorem perm2x2_contract_detPoly (R : Type*) [CommRing R] {n : ℕ}
    {i k j l : Fin n} (hik : i ≠ k) (_hjl : j ≠ l) :
    contract (perm2x2 R i k j l) (detPoly R n) = 0 := by
  ext γ
  rw [perm2x2, contract_add_left, coeff_add', coeff_zero']
  have hX : ∀ p q : Fin n × Fin n,
      (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) R) =
        MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
    intro p q; simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  rw [hX, hX, coeff_contract_monomial, coeff_contract_monomial, one_mul, one_mul]
  let α₁ : (Fin n × Fin n) →₀ ℕ := Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1
  let α₂ : (Fin n × Fin n) →₀ ℕ := Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1
  change (detPoly R n).coeff (α₁ + γ) + (detPoly R n).coeff (α₂ + γ) = 0
  by_cases h1 : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = α₁ + γ
  · rcases h1 with ⟨σ, hσ⟩
    have hi : σ i = j := by
      have hmem : (i, j) ∈ (permFinsupp σ).support := by
        rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_eq_same]
        omega
      exact ((mem_support_permFinsupp σ (i, j)).mp hmem).symm
    have hk : σ k = l := by
      have hmem : (k, l) ∈ (permFinsupp σ).support := by
        rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_eq_same]
        omega
      exact ((mem_support_permFinsupp σ (k, l)).mp hmem).symm
    have hsw := permFinsupp_swap_rows hik hi hk
    have hσ₂ : permFinsupp (σ * Equiv.swap i k) = α₂ + γ := by
      have hcancel : permFinsupp (σ * Equiv.swap i k) + α₁ = (α₂ + γ) + α₁ := by
        calc permFinsupp (σ * Equiv.swap i k) + α₁
            = permFinsupp σ + α₂ := hsw
          _ = (α₁ + γ) + α₂ := by rw [hσ]
          _ = (α₂ + γ) + α₁ := by abel
      exact add_right_cancel hcancel
    rw [← hσ, ← hσ₂, coeff_detPoly_permFinsupp, coeff_detPoly_permFinsupp,
      map_mul, Equiv.Perm.sign_swap hik]
    simp
  · by_cases h2 : ∃ τ : Equiv.Perm (Fin n), permFinsupp τ = α₂ + γ
    · rcases h2 with ⟨τ, hτ⟩
      have hi : τ i = l := by
        have hmem : (i, l) ∈ (permFinsupp τ).support := by
          rw [hτ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_eq_same]
          omega
        exact ((mem_support_permFinsupp τ (i, l)).mp hmem).symm
      have hk : τ k = j := by
        have hmem : (k, j) ∈ (permFinsupp τ).support := by
          rw [hτ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_eq_same]
          omega
        exact ((mem_support_permFinsupp τ (k, j)).mp hmem).symm
      have hsw := permFinsupp_swap_rows hik hi hk
      have hτ₁ : permFinsupp (τ * Equiv.swap i k) = α₁ + γ := by
        have hcancel : permFinsupp (τ * Equiv.swap i k) + α₂ = (α₁ + γ) + α₂ := by
          calc permFinsupp (τ * Equiv.swap i k) + α₂
              = permFinsupp τ + α₁ := hsw
            _ = (α₂ + γ) + α₁ := by rw [hτ]
            _ = (α₁ + γ) + α₂ := by abel
        exact add_right_cancel hcancel
      exact absurd ⟨τ * Equiv.swap i k, hτ₁⟩ h1
    · push Not at h1 h2
      rw [coeff_detPoly_eq_zero_of_not_perm R h1, coeff_detPoly_eq_zero_of_not_perm R h2, add_zero]

/-- **Lemma 2.2 (Permanent Dual):** Every `2 × 2` minor of `D` annihilates `permPoly R n` over any
commutative ring `R`. -/
theorem det2x2_contract_permPoly (R : Type*) [CommRing R] {n : ℕ}
    {i k j l : Fin n} (hik : i ≠ k) (_hjl : j ≠ l) :
    contract (det2x2 R i k j l) (permPoly R n) = 0 := by
  ext γ
  rw [det2x2, contract_sub_left, coeff_sub', coeff_zero']
  have hX : ∀ p q : Fin n × Fin n,
      (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) R) =
        MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
    intro p q; simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  rw [hX, hX, coeff_contract_monomial, coeff_contract_monomial, one_mul, one_mul]
  let α₁ : (Fin n × Fin n) →₀ ℕ := Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1
  let α₂ : (Fin n × Fin n) →₀ ℕ := Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1
  change (permPoly R n).coeff (α₁ + γ) - (permPoly R n).coeff (α₂ + γ) = 0
  by_cases h1 : ∃ σ : Equiv.Perm (Fin n), permFinsupp σ = α₁ + γ
  · rcases h1 with ⟨σ, hσ⟩
    have hi : σ i = j := by
      have hmem : (i, j) ∈ (permFinsupp σ).support := by
        rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_eq_same]
        omega
      exact ((mem_support_permFinsupp σ (i, j)).mp hmem).symm
    have hk : σ k = l := by
      have hmem : (k, l) ∈ (permFinsupp σ).support := by
        rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
          Finsupp.single_eq_same]
        omega
      exact ((mem_support_permFinsupp σ (k, l)).mp hmem).symm
    have hsw := permFinsupp_swap_rows hik hi hk
    have hσ₂ : permFinsupp (σ * Equiv.swap i k) = α₂ + γ := by
      have hcancel : permFinsupp (σ * Equiv.swap i k) + α₁ = (α₂ + γ) + α₁ := by
        calc permFinsupp (σ * Equiv.swap i k) + α₁
            = permFinsupp σ + α₂ := hsw
          _ = (α₁ + γ) + α₂ := by rw [hσ]
          _ = (α₂ + γ) + α₁ := by abel
      exact add_right_cancel hcancel
    rw [← hσ, ← hσ₂, coeff_permPoly_permFinsupp, coeff_permPoly_permFinsupp, sub_self]
  · by_cases h2 : ∃ τ : Equiv.Perm (Fin n), permFinsupp τ = α₂ + γ
    · rcases h2 with ⟨τ, hτ⟩
      have hi : τ i = l := by
        have hmem : (i, l) ∈ (permFinsupp τ).support := by
          rw [hτ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_eq_same]
          omega
        exact ((mem_support_permFinsupp τ (i, l)).mp hmem).symm
      have hk : τ k = j := by
        have hmem : (k, j) ∈ (permFinsupp τ).support := by
          rw [hτ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
            Finsupp.single_eq_same]
          omega
        exact ((mem_support_permFinsupp τ (k, j)).mp hmem).symm
      have hsw := permFinsupp_swap_rows hik hi hk
      have hτ₁ : permFinsupp (τ * Equiv.swap i k) = α₁ + γ := by
        have hcancel : permFinsupp (τ * Equiv.swap i k) + α₂ = (α₁ + γ) + α₂ := by
          calc permFinsupp (τ * Equiv.swap i k) + α₂
              = permFinsupp τ + α₁ := hsw
            _ = (α₂ + γ) + α₁ := by rw [hτ]
            _ = (α₁ + γ) + α₂ := by abel
        exact add_right_cancel hcancel
      exact absurd ⟨τ * Equiv.swap i k, hτ₁⟩ h1
    · push Not at h1 h2
      rw [coeff_permPoly_eq_zero_of_not_perm R h1, coeff_permPoly_eq_zero_of_not_perm R h2,
        sub_self]

/-- Helper: `Finsupp.single p 1 + Finsupp.single q 1` is unacceptable when `p.1 = q.1 ∨ p.2 = q.2`. -/
private theorem not_acceptable_pair {n : ℕ} {p q : Fin n × Fin n} (h : p.1 = q.1 ∨ p.2 = q.2) :
    ¬ IsAcceptableMono (Finsupp.single p 1 + Finsupp.single q 1) := by
  intro hacc
  by_cases hpq : p = q
  · subst hpq
    have hle := hacc.1 p
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  · have hp : p ∈ (Finsupp.single p 1 + Finsupp.single q 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hq : q ∈ (Finsupp.single p 1 + Finsupp.single q 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hne := hacc.2 p hp q hq hpq
    rcases h with h1 | h2
    · exact hne.1 h1
    · exact hne.2 h2

/-- The degree-2 unacceptable ideal `(U_D)` is contained in `apolarIdeal (detPoly R n)`. -/
theorem idealUD_le_apolarIdeal_detPoly (R : Type*) [CommRing R] (n : ℕ) :
    idealUD R n ≤ apolarIdeal (detPoly R n) := by
  rw [idealUD, idealUDRect, Ideal.span_le]
  rintro _ ⟨p, q, hpq, rfl⟩
  rw [SetLike.mem_coe, mem_apolarIdeal]
  have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) R) =
      MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  rw [hX]
  exact contract_monomial_detPoly_eq_zero_of_not_acceptable R (not_acceptable_pair hpq)

/-- The degree-2 unacceptable ideal `(U_D)` is contained in `apolarIdeal (permPoly R n)`. -/
theorem idealUD_le_apolarIdeal_permPoly (R : Type*) [CommRing R] (n : ℕ) :
    idealUD R n ≤ apolarIdeal (permPoly R n) := by
  rw [idealUD, idealUDRect, Ideal.span_le]
  rintro _ ⟨p, q, hpq, rfl⟩
  rw [SetLike.mem_coe, mem_apolarIdeal]
  have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) R) =
      MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  rw [hX]
  exact contract_monomial_permPoly_eq_zero_of_not_acceptable R (not_acceptable_pair hpq)

/-- Forward inclusion `(P_D + U_D) ⊆ Ann(det_n)` over every commutative ring `R`. -/
theorem idealPDUD_le_apolarIdeal_detPoly (R : Type*) [CommRing R] (n : ℕ) :
    idealPDUD R n ≤ apolarIdeal (detPoly R n) := by
  rw [idealPDUD, idealPDUDRect, Ideal.span_le]
  rintro g (⟨i, k, j, l, hik, hjl, rfl⟩ | hu)
  · exact perm2x2_contract_detPoly R (ne_of_lt hik) (ne_of_lt hjl)
  · exact idealUD_le_apolarIdeal_detPoly R n (Ideal.subset_span hu)

/-- Forward inclusion `(M_D + U_D) ⊆ Ann(perm_n)` over every commutative ring `R`. -/
theorem idealMDUD_le_apolarIdeal_permPoly (R : Type*) [CommRing R] (n : ℕ) :
    idealMDUD R n ≤ apolarIdeal (permPoly R n) := by
  rw [idealMDUD, idealMDUDRect, Ideal.span_le]
  rintro g (⟨i, k, j, l, hik, hjl, rfl⟩ | hu)
  · exact det2x2_contract_permPoly R (ne_of_lt hik) (ne_of_lt hjl)
  · exact idealUD_le_apolarIdeal_permPoly R n (Ideal.subset_span hu)

/-- **Corollary 2.4 & Lemma 2.9 (Determinant):** Every element of `idealPDUD F n` annihilates
every element of the `k × k` minor space `minorSpace F n k` (`k ≤ n`). -/
theorem lem2_9_idealPDUD_contract_minorSpace (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n)
    {g : MvPolynomial (Fin n × Fin n) F} (hg : g ∈ idealPDUD F n)
    {f : MvPolynomial (Fin n × Fin n) F} (hf : f ∈ minorSpace F n k) :
    contract g f = 0 := by
  have hkn : n - (n - k) = k := by omega
  have hmem : f ∈ contractSpace F (n - k) (detPoly F n) := by
    rw [contractSpace_detPoly_eq_minorSpace F (Nat.sub_le n k), hkn]
    exact hf
  rcases mem_contractSpace_iff.mp hmem with ⟨q, _, rfl⟩
  rw [← contract_mul, mul_comm, contract_mul,
    mem_apolarIdeal.mp (idealPDUD_le_apolarIdeal_detPoly F n hg), contract_zero_right]

/-- **Lemma 2.9 (Permanent Dual):** Every element of `idealMDUD F n` annihilates every element of
`permMinorSpace F n k` (`k ≤ n`). -/
theorem lem2_9_idealMDUD_contract_permMinorSpace (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n)
    {g : MvPolynomial (Fin n × Fin n) F} (hg : g ∈ idealMDUD F n)
    {f : MvPolynomial (Fin n × Fin n) F} (hf : f ∈ permMinorSpace F n k) :
    contract g f = 0 := by
  have hkn : n - (n - k) = k := by omega
  have hmem : f ∈ contractSpace F (n - k) (permPoly F n) := by
    rw [contractSpace_permPoly_eq_permMinorSpace F (Nat.sub_le n k), hkn]
    exact hf
  rcases mem_contractSpace_iff.mp hmem with ⟨q, _, rfl⟩
  rw [← contract_mul, mul_comm, contract_mul,
    mem_apolarIdeal.mp (idealMDUD_le_apolarIdeal_permPoly F n hg), contract_zero_right]

/-- Canonical identification of `2 × 2` subpermanent generators with `2 × 2` permanent minors. -/
theorem spacePD_eq_permMinorSpace_two (F : Type*) [Field F] (n : ℕ) :
    spacePD F n = permMinorSpace F n 2 := by
  apply le_antisymm
  · rw [spacePD, Submodule.span_le]
    rintro _ ⟨i, k, j, l, hik, hjl, rfl⟩
    let I : Finset (Fin n) := {i, k}
    let J : Finset (Fin n) := {j, l}
    have hI : I.card = 2 := Finset.card_pair (ne_of_lt hik)
    have hJ : J.card = 2 := Finset.card_pair (ne_of_lt hjl)
    have hI0 : I.orderEmbOfFin hI 0 = i := by
      have h0 := Finset.orderEmbOfFin_mem I hI 0
      have h1 := Finset.orderEmbOfFin_mem I hI 1
      have hlt : I.orderEmbOfFin hI 0 < I.orderEmbOfFin hI 1 :=
        (I.orderEmbOfFin hI).strictMono (by decide)
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with ha | hb <;> rcases h1 with hc | hd
      · exact ha
      · exact ha
      · rw [hb, hc] at hlt; exact absurd hik (not_lt.mpr (le_of_lt hlt))
      · rw [hb, hd] at hlt; exact absurd rfl (ne_of_lt hlt)
    have hI1 : I.orderEmbOfFin hI 1 = k := by
      have h1 := Finset.orderEmbOfFin_mem I hI 1
      have hlt : I.orderEmbOfFin hI 0 < I.orderEmbOfFin hI 1 :=
        (I.orderEmbOfFin hI).strictMono (by decide)
      rw [hI0] at hlt
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with ha | hb
      · rw [ha] at hlt; exact absurd rfl (ne_of_lt hlt)
      · exact hb
    have hJ0 : J.orderEmbOfFin hJ 0 = j := by
      have h0 := Finset.orderEmbOfFin_mem J hJ 0
      have h1 := Finset.orderEmbOfFin_mem J hJ 1
      have hlt : J.orderEmbOfFin hJ 0 < J.orderEmbOfFin hJ 1 :=
        (J.orderEmbOfFin hJ).strictMono (by decide)
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with ha | hb <;> rcases h1 with hc | hd
      · exact ha
      · exact ha
      · rw [hb, hc] at hlt; exact absurd hjl (not_lt.mpr (le_of_lt hlt))
      · rw [hb, hd] at hlt; exact absurd rfl (ne_of_lt hlt)
    have hJ1 : J.orderEmbOfFin hJ 1 = l := by
      have h1 := Finset.orderEmbOfFin_mem J hJ 1
      have hlt : J.orderEmbOfFin hJ 0 < J.orderEmbOfFin hJ 1 :=
        (J.orderEmbOfFin hJ).strictMono (by decide)
      rw [hJ0] at hlt
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with ha | hb
      · rw [ha] at hlt; exact absurd rfl (ne_of_lt hlt)
      · exact hb
    have hperm2 : permPoly F 2 =
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) +
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
      rw [permPoly_eq_sum]
      let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have h1s : (1 : Equiv.Perm (Fin 2)) ≠ s := fun h => by
        have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h; simp [s] at this
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_pair h1s, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        decide
      rw [huniv, Finset.sum_pair h1s, permMono, permMono, Fin.prod_univ_two, Fin.prod_univ_two]
      simp [s]
    have hEq : perm2x2 F i k j l = permMinor F hI hJ := by
      rw [permMinor, hperm2, map_add, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
        MvPolynomial.rename_X, MvPolynomial.rename_X, hI0, hI1, hJ0, hJ1]
      rfl
    rw [SetLike.mem_coe, hEq]
    exact Submodule.subset_span ⟨⟨(I, J), hI, hJ⟩, rfl⟩
  · rw [permMinorSpace, Submodule.span_le]
    rintro _ ⟨⟨⟨I, J⟩, hI, hJ⟩, rfl⟩
    have hperm2 : permPoly F 2 =
        MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) +
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
      rw [permPoly_eq_sum]
      let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have h1s : (1 : Equiv.Perm (Fin 2)) ≠ s := fun h => by
        have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h; simp [s] at this
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_pair h1s, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        decide
      rw [huniv, Finset.sum_pair h1s, permMono, permMono, Fin.prod_univ_two, Fin.prod_univ_two]
      simp [s]
    have hEq : permMinor F hI hJ =
        perm2x2 F (I.orderEmbOfFin hI 0) (I.orderEmbOfFin hI 1)
          (J.orderEmbOfFin hJ 0) (J.orderEmbOfFin hJ 1) := by
      rw [permMinor, hperm2, map_add, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
        MvPolynomial.rename_X, MvPolynomial.rename_X]
      rfl
    change permMinor F hI hJ ∈ spacePD F n
    rw [hEq]
    exact Submodule.subset_span ⟨_, _, _, _, (I.orderEmbOfFin hI).strictMono (by decide),
      (J.orderEmbOfFin hJ).strictMono (by decide), rfl⟩

/-- Canonical identification of `2 × 2` minor generators with `minorSpace F n 2`. -/
theorem spaceMD_eq_minorSpace_two (F : Type*) [Field F] (n : ℕ) :
    spaceMD F n = minorSpace F n 2 := by
  have hdet2 : detPoly F 2 =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
    rw [detPoly_eq_sum]
    let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have h1s : (1 : Equiv.Perm (Fin 2)) ≠ s := fun h => by
      have := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h; simp [s] at this
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_pair h1s, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [huniv, Finset.sum_pair h1s, permMono, permMono, Fin.prod_univ_two, Fin.prod_univ_two]
    have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
    simp [s, hs, sub_eq_add_neg]
  apply le_antisymm
  · rw [spaceMD, Submodule.span_le]
    rintro _ ⟨i, k, j, l, hik, hjl, rfl⟩
    let I : Finset (Fin n) := {i, k}
    let J : Finset (Fin n) := {j, l}
    have hI : I.card = 2 := Finset.card_pair (ne_of_lt hik)
    have hJ : J.card = 2 := Finset.card_pair (ne_of_lt hjl)
    have hI0 : I.orderEmbOfFin hI 0 = i := by
      have h0 := Finset.orderEmbOfFin_mem I hI 0
      have h1 := Finset.orderEmbOfFin_mem I hI 1
      have hlt : I.orderEmbOfFin hI 0 < I.orderEmbOfFin hI 1 :=
        (I.orderEmbOfFin hI).strictMono (by decide)
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with ha | hb <;> rcases h1 with hc | hd
      · exact ha
      · exact ha
      · rw [hb, hc] at hlt; exact absurd hik (not_lt.mpr (le_of_lt hlt))
      · rw [hb, hd] at hlt; exact absurd rfl (ne_of_lt hlt)
    have hI1 : I.orderEmbOfFin hI 1 = k := by
      have h1 := Finset.orderEmbOfFin_mem I hI 1
      have hlt : I.orderEmbOfFin hI 0 < I.orderEmbOfFin hI 1 :=
        (I.orderEmbOfFin hI).strictMono (by decide)
      rw [hI0] at hlt
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with ha | hb
      · rw [ha] at hlt; exact absurd rfl (ne_of_lt hlt)
      · exact hb
    have hJ0 : J.orderEmbOfFin hJ 0 = j := by
      have h0 := Finset.orderEmbOfFin_mem J hJ 0
      have h1 := Finset.orderEmbOfFin_mem J hJ 1
      have hlt : J.orderEmbOfFin hJ 0 < J.orderEmbOfFin hJ 1 :=
        (J.orderEmbOfFin hJ).strictMono (by decide)
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with ha | hb <;> rcases h1 with hc | hd
      · exact ha
      · exact ha
      · rw [hb, hc] at hlt; exact absurd hjl (not_lt.mpr (le_of_lt hlt))
      · rw [hb, hd] at hlt; exact absurd rfl (ne_of_lt hlt)
    have hJ1 : J.orderEmbOfFin hJ 1 = l := by
      have h1 := Finset.orderEmbOfFin_mem J hJ 1
      have hlt : J.orderEmbOfFin hJ 0 < J.orderEmbOfFin hJ 1 :=
        (J.orderEmbOfFin hJ).strictMono (by decide)
      rw [hJ0] at hlt
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with ha | hb
      · rw [ha] at hlt; exact absurd rfl (ne_of_lt hlt)
      · exact hb
    have hEq : det2x2 F i k j l = detMinor F hI hJ := by
      rw [detMinor, hdet2, map_sub, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
        MvPolynomial.rename_X, MvPolynomial.rename_X, hI0, hI1, hJ0, hJ1]
      rfl
    rw [SetLike.mem_coe, hEq]
    exact Submodule.subset_span ⟨⟨(I, J), hI, hJ⟩, rfl⟩
  · rw [minorSpace, Submodule.span_le]
    rintro _ ⟨⟨⟨I, J⟩, hI, hJ⟩, rfl⟩
    have hEq : detMinor F hI hJ =
        det2x2 F (I.orderEmbOfFin hI 0) (I.orderEmbOfFin hI 1)
          (J.orderEmbOfFin hJ 0) (J.orderEmbOfFin hJ 1) := by
      rw [detMinor, hdet2, map_sub, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
        MvPolynomial.rename_X, MvPolynomial.rename_X]
      rfl
    change detMinor F hI hJ ∈ spaceMD F n
    rw [hEq]
    exact Submodule.subset_span ⟨_, _, _, _, (I.orderEmbOfFin hI).strictMono (by decide),
      (J.orderEmbOfFin hJ).strictMono (by decide), rfl⟩

/-- Exact dimension of `spacePD F n` is `(n.choose 2)^2` over every `[Field F]`. -/
theorem finrank_spacePD (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (spacePD F n) = (n.choose 2) ^ 2 := by
  rw [spacePD_eq_permMinorSpace_two, finrank_permMinorSpace]

/-- Exact dimension of `spaceMD F n` is `(n.choose 2)^2` over every `[Field F]`. -/
theorem finrank_spaceMD (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (spaceMD F n) = (n.choose 2) ^ 2 := by
  rw [spaceMD_eq_minorSpace_two, finrank_minorSpace]

/-- **Lemma 2.6 (with `[SH12-E6]` `(2 : F) ≠ 0` guard and `L257` typo repair):**
Whenever `(2 : F) ≠ 0`, `spacePD F n` and `spaceMD F n` form an internal direct sum equal to
`acceptableSpace F n 2` (`P_D ⊕ M_D = Ψ`). -/
theorem lem2_6_PD_MD_isCompl (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) :
    spacePD F n ⊔ spaceMD F n = acceptableSpace F n 2 ∧
      spacePD F n ⊓ spaceMD F n = ⊥ := by
  classical
  have hXpair : ∀ p q : Fin n × Fin n, p.1 ≠ q.1 → p.2 ≠ q.2 →
      MvPolynomial.X p * MvPolynomial.X q ∈ spacePD F n ⊔ spaceMD F n := by
    intro p q hrow hcol
    have hP : perm2x2 F p.1 q.1 p.2 q.2 ∈ spacePD F n := by
      rcases lt_or_gt_of_ne hrow with h1 | h1 <;> rcases lt_or_gt_of_ne hcol with h2' | h2'
      · exact Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩
      · have : perm2x2 F p.1 q.1 p.2 q.2 = perm2x2 F p.1 q.1 q.2 p.2 := by unfold perm2x2; ring
        rw [this]; exact Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩
      · have : perm2x2 F p.1 q.1 p.2 q.2 = perm2x2 F q.1 p.1 p.2 q.2 := by unfold perm2x2; ring
        rw [this]; exact Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩
      · have : perm2x2 F p.1 q.1 p.2 q.2 = perm2x2 F q.1 p.1 q.2 p.2 := by unfold perm2x2; ring
        rw [this]; exact Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩
    have hM : det2x2 F p.1 q.1 p.2 q.2 ∈ spaceMD F n := by
      rcases lt_or_gt_of_ne hrow with h1 | h1 <;> rcases lt_or_gt_of_ne hcol with h2' | h2'
      · exact Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩
      · have : det2x2 F p.1 q.1 p.2 q.2 = -det2x2 F p.1 q.1 q.2 p.2 := by unfold det2x2; ring
        rw [this]; exact (spaceMD F n).neg_mem (Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩)
      · have : det2x2 F p.1 q.1 p.2 q.2 = -det2x2 F q.1 p.1 p.2 q.2 := by unfold det2x2; ring
        rw [this]; exact (spaceMD F n).neg_mem (Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩)
      · have : det2x2 F p.1 q.1 p.2 q.2 = det2x2 F q.1 p.1 q.2 p.2 := by unfold det2x2; ring
        rw [this]; exact Submodule.subset_span ⟨_, _, _, _, h1, h2', rfl⟩
    -- Repaired `L257` identity: `d_{ij} d_{kl} = (1/2) ((d_{ij} d_{kl} + d_{il} d_{kj}) +
    -- (d_{ij} d_{kl} - d_{il} d_{kj}))`
    have hid : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F) =
        (2 : F)⁻¹ • (perm2x2 F p.1 q.1 p.2 q.2 + det2x2 F p.1 q.1 p.2 q.2) := by
      unfold perm2x2 det2x2
      rw [Prod.mk.eta, Prod.mk.eta, MvPolynomial.smul_eq_C_mul]
      have hsum : (MvPolynomial.X p * MvPolynomial.X q +
          MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2)) +
        (MvPolynomial.X p * MvPolynomial.X q -
          MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2)) =
        MvPolynomial.C (2 : F) * (MvPolynomial.X p * MvPolynomial.X q) := by
        rw [map_ofNat]; ring
      rw [hsum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]
    rw [hid]
    exact Submodule.smul_mem _ _ (Submodule.add_mem_sup hP hM)
  have hacc_pair : ∀ p q : Fin n × Fin n, p.1 ≠ q.1 → p.2 ≠ q.2 →
      MvPolynomial.X p * MvPolynomial.X q ∈ acceptableSpace F n 2 := by
    intro p q hrow hcol
    have hpq : p ≠ q := fun h => hrow (congrArg Prod.fst h)
    have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F) =
        MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [hX]
    refine Submodule.subset_span ⟨Finsupp.single p 1 + Finsupp.single q 1, ?_, ?_, rfl⟩
    · rw [finsupp_degree_add, finsupp_degree_single, finsupp_degree_single]
    · constructor
      · intro r
        rw [Finsupp.add_apply]
        by_cases hrp : r = p
        · subst hrp; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq]; omega
        · rw [Finsupp.single_eq_of_ne hrp, zero_add]
          by_cases hrq : r = q
          · subst hrq; rw [Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne hrq]; omega
      · intro r₁ hr₁ r₂ hr₂ hr12
        have hmem : ∀ r ∈ (Finsupp.single p (1 : ℕ) + Finsupp.single q 1).support, r = p ∨ r = q := by
          intro r hr
          rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hr
          by_cases hrp : r = p
          · exact Or.inl hrp
          · right; by_contra hrq
            rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq] at hr
            exact hr rfl
        rcases hmem r₁ hr₁ with rfl | rfl <;> rcases hmem r₂ hr₂ with rfl | rfl
        · exact absurd rfl hr12
        · exact ⟨hrow, hcol⟩
        · exact ⟨hrow.symm, hcol.symm⟩
        · exact absurd rfl hr12
  constructor
  · apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [spacePD, Submodule.span_le]
        rintro _ ⟨i, k, j, l, hik, hjl, rfl⟩
        exact Submodule.add_mem _ (hacc_pair (i, j) (k, l) (ne_of_lt hik) (ne_of_lt hjl))
          (hacc_pair (i, l) (k, j) (ne_of_lt hik) (ne_of_gt hjl))
      · rw [spaceMD, Submodule.span_le]
        rintro _ ⟨i, k, j, l, hik, hjl, rfl⟩
        exact Submodule.sub_mem _ (hacc_pair (i, j) (k, l) (ne_of_lt hik) (ne_of_lt hjl))
          (hacc_pair (i, l) (k, j) (ne_of_lt hik) (ne_of_gt hjl))
    · rw [acceptableSpace, Submodule.span_le]
      rintro _ ⟨μ, hdeg, hacc, rfl⟩
      obtain ⟨s, hs⟩ := exists_sym2ToMono_of_degree_two hdeg
      induction s using Sym2.ind with
      | _ p q =>
          change Finsupp.single p 1 + Finsupp.single q 1 = μ at hs
          subst hs
          have hrowcol : p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
            by_contra h
            push Not at h
            by_cases h1 : p.1 = q.1
            · exact not_acceptable_pair (Or.inl h1) hacc
            · exact not_acceptable_pair (Or.inr (h h1)) hacc
          have hX : MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) (1 : F) =
              MvPolynomial.X p * MvPolynomial.X q := by
            simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
          rw [SetLike.mem_coe, hX]
          exact hXpair p q hrowcol.1 hrowcol.2
  · -- Prove `spacePD F n ⊓ spaceMD F n = ⊥` via symmetry vs antisymmetry of `(i,j)(k,l) ↔ (i,l)(k,j)`
    rw [eq_bot_iff]
    intro g ⟨hgP, hgM⟩
    rw [Submodule.mem_bot]
    have hsymP : ∀ p ∈ spacePD F n, ∀ (i k j l : Fin n), i < k → j < l →
        p.coeff (Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) =
        p.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) := by
      intro p hp
      refine Submodule.span_induction (p := fun p _ => ∀ (i k j l : Fin n), i < k → j < l →
          p.coeff (Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) =
          p.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1)) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨a, b, c, d, hab, hcd, rfl⟩ i k j l hik hjl
        have hX : ∀ u v : Fin n × Fin n,
            (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin n × Fin n) F) =
              MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
          intro u v; simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        simp only [perm2x2, coeff_add', hX, MvPolynomial.coeff_monomial]
        have h1 : (Finsupp.single (a, c) (1 : ℕ) + Finsupp.single (b, d) 1 =
            Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) ↔
            (a = i ∧ b = k ∧ c = j ∧ d = l) := by
          constructor
          · intro h
            have hsym := @sym2ToMono_injective _ s((a, c), (b, d)) s((i, j), (k, l)) h
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, rfl⟩
            · exfalso
              rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact lt_asymm hab hik
          · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
        have h2 : (Finsupp.single (a, d) (1 : ℕ) + Finsupp.single (b, c) 1 =
            Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) ↔ False := by
          simp only [iff_false]; intro h
          have hsym := @sym2ToMono_injective _ s((a, d), (b, c)) s((i, j), (k, l)) h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact lt_asymm hcd hjl
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact lt_asymm hab hik
        have h3 : (Finsupp.single (a, c) (1 : ℕ) + Finsupp.single (b, d) 1 =
            Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) ↔ False := by
          simp only [iff_false]; intro h
          have hsym := @sym2ToMono_injective _ s((a, c), (b, d)) s((i, l), (k, j)) h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            exact lt_asymm hcd hjl
          · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            exact lt_asymm hab hik
        have h4 : (Finsupp.single (a, d) (1 : ℕ) + Finsupp.single (b, c) 1 =
            Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) ↔
            (a = i ∧ b = k ∧ c = j ∧ d = l) := by
          constructor
          · intro h
            have hsym := @sym2ToMono_injective _ s((a, d), (b, c)) s((i, l), (k, j)) h
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
            · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, rfl⟩
            · exfalso
              rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
              exact lt_asymm hab hik
          · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
        simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, zero_add]
      · intro _ _ _ _ _ _; simp
      · intro p q _ _ ihp ihq i k j l hik hjl
        simp only [coeff_add', ihp i k j l hik hjl, ihq i k j l hik hjl]
      · intro c p _ ihp i k j l hik hjl
        simp only [MvPolynomial.coeff_smul, ihp i k j l hik hjl]
    have hantiM : ∀ p ∈ spaceMD F n, ∀ (i k j l : Fin n), i < k → j < l →
        p.coeff (Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) =
        -p.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) := by
      intro p hp
      refine Submodule.span_induction (p := fun p _ => ∀ (i k j l : Fin n), i < k → j < l →
          p.coeff (Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) =
          -p.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1)) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨a, b, c, d, hab, hcd, rfl⟩ i k j l hik hjl
        have hX : ∀ u v : Fin n × Fin n,
            (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin n × Fin n) F) =
              MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
          intro u v; simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        simp only [det2x2, coeff_sub', hX, MvPolynomial.coeff_monomial]
        have h1 : (Finsupp.single (a, c) (1 : ℕ) + Finsupp.single (b, d) 1 =
            Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) ↔
            (a = i ∧ b = k ∧ c = j ∧ d = l) := by
          constructor
          · intro h
            have hsym := @sym2ToMono_injective _ s((a, c), (b, d)) s((i, j), (k, l)) h
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, rfl⟩
            · exfalso
              rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact lt_asymm hab hik
          · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
        have h2 : (Finsupp.single (a, d) (1 : ℕ) + Finsupp.single (b, c) 1 =
            Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) ↔ False := by
          simp only [iff_false]; intro h
          have hsym := @sym2ToMono_injective _ s((a, d), (b, c)) s((i, j), (k, l)) h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact lt_asymm hcd hjl
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact lt_asymm hab hik
        have h3 : (Finsupp.single (a, c) (1 : ℕ) + Finsupp.single (b, d) 1 =
            Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) ↔ False := by
          simp only [iff_false]; intro h
          have hsym := @sym2ToMono_injective _ s((a, c), (b, d)) s((i, l), (k, j)) h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            exact lt_asymm hcd hjl
          · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
            exact lt_asymm hab hik
        have h4 : (Finsupp.single (a, d) (1 : ℕ) + Finsupp.single (b, c) 1 =
            Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) ↔
            (a = i ∧ b = k ∧ c = j ∧ d = l) := by
          constructor
          · intro h
            have hsym := @sym2ToMono_injective _ s((a, d), (b, c)) s((i, l), (k, j)) h
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
            · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl, rfl⟩
            · exfalso
              rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
              exact lt_asymm hab hik
          · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl
        simp only [h1, h2, h3, h4, ↓reduceIte, sub_zero, zero_sub, neg_neg]
      · intro _ _ _ _ _ _; simp
      · intro p q _ _ ihp ihq i k j l hik hjl
        simp only [coeff_add', ihp i k j l hik hjl, ihq i k j l hik hjl]; ring
      · intro c p _ ihp i k j l hik hjl
        simp only [MvPolynomial.coeff_smul, ihp i k j l hik hjl, smul_eq_mul]; ring
    have hsupp_acc : ∀ μ ∈ g.support, μ.degree = 2 ∧ IsAcceptableMono μ := by
      have hg_acc : g ∈ acceptableSpace F n 2 := by
        have hle : spacePD F n ≤ acceptableSpace F n 2 := by
          rw [spacePD, Submodule.span_le]
          rintro _ ⟨i, k, j, l, hik, hjl, rfl⟩
          exact Submodule.add_mem _ (hacc_pair (i, j) (k, l) (ne_of_lt hik) (ne_of_lt hjl))
            (hacc_pair (i, l) (k, j) (ne_of_lt hik) (ne_of_gt hjl))
        exact hle hgP
      refine Submodule.span_induction (p := fun p _ => ∀ μ ∈ p.support, μ.degree = 2 ∧
          IsAcceptableMono μ) ?_ ?_ ?_ ?_ hg_acc
      · rintro _ ⟨ν, hdeg, hacc, rfl⟩ μ hμ
        have hEq : μ = ν := by
          have := MvPolynomial.support_monomial_subset hμ
          exact Finset.mem_singleton.mp this
        subst hEq; exact ⟨hdeg, hacc⟩
      · intro μ hμ; simp at hμ
      · intro p q _ _ ihp ihq μ hμ
        rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
        · exact ihp μ h
        · exact ihq μ h
      · intro c p _ ihp μ hμ
        exact ihp μ (MvPolynomial.support_smul hμ)
    ext μ
    rw [coeff_zero']
    by_contra hne
    obtain ⟨hdeg, hacc⟩ := hsupp_acc μ (MvPolynomial.mem_support_iff.mpr hne)
    obtain ⟨s, hs⟩ := exists_sym2ToMono_of_degree_two hdeg
    induction s using Sym2.ind with
    | _ p q =>
        change Finsupp.single p 1 + Finsupp.single q 1 = μ at hs
        subst hs
        have hrc : p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
          by_contra h
          push Not at h
          by_cases h1 : p.1 = q.1
          · exact not_acceptable_pair (Or.inl h1) hacc
          · exact not_acceptable_pair (Or.inr (h h1)) hacc
        have hzero_of : ∀ (i k j l : Fin n), i < k → j < l →
            g.coeff (Finsupp.single (i, j) 1 + Finsupp.single (k, l) 1) = 0 ∧
            g.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) = 0 := by
          intro i k j l hik hjl
          have hs1 := hsymP g hgP i k j l hik hjl
          have hs2 := hantiM g hgM i k j l hik hjl
          have h2c : (2 : F) * g.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) = 0 := by
            have hneg := hs1.symm.trans hs2
            have hsum := congrArg (· + g.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1))
              hneg
            rw [neg_add_cancel] at hsum
            rw [two_mul]
            exact hsum
          have hc2 : g.coeff (Finsupp.single (i, l) 1 + Finsupp.single (k, j) 1) = 0 :=
            (mul_eq_zero.mp h2c).resolve_left h2
          exact ⟨hs1.trans hc2, hc2⟩
        rcases lt_or_gt_of_ne hrc.1 with h1 | h1 <;> rcases lt_or_gt_of_ne hrc.2 with h2' | h2'
        · exact hne (hzero_of p.1 q.1 p.2 q.2 h1 h2').1
        · exact hne (hzero_of p.1 q.1 q.2 p.2 h1 h2').2
        · rw [add_comm] at hne
          exact hne (hzero_of q.1 p.1 p.2 q.2 h1 h2').2
        · rw [add_comm] at hne
          exact hne (hzero_of q.1 p.1 q.2 p.2 h1 h2').1

/-- **Characteristic-2 Necessity Witness for Lemma 2.6 (`[SH12-E6]`):**
Over `ZMod 2`, `perm2x2 (ZMod 2) 0 1 0 1 = det2x2 (ZMod 2) 0 1 0 1 ≠ 0`, so
`spacePD (ZMod 2) 2 ⊓ spaceMD (ZMod 2) 2 ≠ ⊥`. -/
theorem lem2_6_fails_char2 :
    spacePD (ZMod 2) 2 ⊓ spaceMD (ZMod 2) 2 ≠ ⊥ := by
  intro hbot
  have hmemP : perm2x2 (ZMod 2) 0 1 0 1 ∈ spacePD (ZMod 2) 2 :=
    Submodule.subset_span ⟨0, 1, 0, 1, by decide, by decide, rfl⟩
  have hEq : perm2x2 (ZMod 2) (0 : Fin 2) 1 (0 : Fin 2) 1 =
      det2x2 (ZMod 2) (0 : Fin 2) 1 (0 : Fin 2) 1 := by
    unfold perm2x2 det2x2
    rw [sub_eq_add_neg]
    congr 1
    have h2 : (2 : MvPolynomial (Fin 2 × Fin 2) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* _), show (2 : ZMod 2) = 0 by decide, map_zero]
    have hadd : (MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)) * MvPolynomial.X (1, 0) +
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) (ZMod 2)) =
          0 := by
      have : (MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)) * MvPolynomial.X (1, 0) +
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) (ZMod 2)) =
          (2 : MvPolynomial (Fin 2 × Fin 2) (ZMod 2)) *
            (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) := by ring
      rw [this, h2, zero_mul]
    exact eq_neg_of_add_eq_zero_left hadd
  have hmemM : perm2x2 (ZMod 2) (0 : Fin 2) 1 (0 : Fin 2) 1 ∈ spaceMD (ZMod 2) 2 := by
    rw [hEq]; exact Submodule.subset_span ⟨0, 1, 0, 1, by decide, by decide, rfl⟩
  have h0 : perm2x2 (ZMod 2) (0 : Fin 2) 1 (0 : Fin 2) 1 = 0 := by
    have hmem : perm2x2 (ZMod 2) (0 : Fin 2) 1 (0 : Fin 2) 1 ∈
        spacePD (ZMod 2) 2 ⊓ spaceMD (ZMod 2) 2 := ⟨hmemP, hmemM⟩
    rw [hbot] at hmem
    exact (Submodule.mem_bot (ZMod 2)).mp hmem
  have hc := congrArg (fun p : MvPolynomial (Fin 2 × Fin 2) (ZMod 2) =>
    p.coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1)) h0
  have hX : ∀ u v : Fin 2 × Fin 2,
      (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin 2 × Fin 2) (ZMod 2)) =
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    intro u v; simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  simp only [perm2x2, coeff_add', coeff_zero', hX, MvPolynomial.coeff_monomial] at hc
  have hne : Finsupp.single ((0 : Fin 2), (1 : Fin 2)) (1 : ℕ) + Finsupp.single (1, 0) 1 ≠
      Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 := by
    intro h
    have := congrArg (fun f : (Fin 2 × Fin 2) →₀ ℕ => f (0, 0)) h
    simp at this
  simp only [hne, ↓reduceIte, add_zero] at hc
  exact one_ne_zero hc

/-! ## Section 2: Repaired Proposition 2.10 & Audited Errata `[SH12-E1, E2]` -/

/-- Every unacceptable monomial `monomial μ c` belongs to the degree-2 unacceptable ideal `idealUD`. -/
theorem monomial_mem_idealUD_of_not_acceptable (R : Type*) [CommRing R] {n : ℕ}
    {μ : (Fin n × Fin n) →₀ ℕ} (hμ : ¬ IsAcceptableMono μ) (c : R) :
    MvPolynomial.monomial μ c ∈ idealUD R n := by
  classical
  have hcases : (∃ p : Fin n × Fin n, 2 ≤ μ p) ∨
      (∃ p ∈ μ.support, ∃ q ∈ μ.support, p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)) := by
    by_contra h
    push Not at h
    apply hμ
    refine ⟨fun p => by have := h.1 p; omega, fun p hp q hq hpq => ?_⟩
    exact h.2 p hp q hq hpq
  rcases hcases with ⟨p, hp⟩ | ⟨p, hp, q, hq, hpq, hrc⟩
  · let ν : (Fin n × Fin n) →₀ ℕ := μ - Finsupp.single p 2
    have hadd : ν + (Finsupp.single p 1 + Finsupp.single p 1) = μ := by
      ext r
      simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hr : r = p
      · subst hr; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hr]
    have hfac : MvPolynomial.monomial μ c =
        MvPolynomial.monomial ν c * (MvPolynomial.X p * MvPolynomial.X p) := by
      have hX : (MvPolynomial.X p * MvPolynomial.X p : MvPolynomial (Fin n × Fin n) R) =
          MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single p 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
    rw [hfac]
    exact (idealUD R n).mul_mem_left _ (Ideal.subset_span ⟨p, p, Or.inl rfl, rfl⟩)
  · let ν : (Fin n × Fin n) →₀ ℕ := μ - (Finsupp.single p 1 + Finsupp.single q 1)
    have hp1 : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hq1 : 1 ≤ μ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    have hadd : ν + (Finsupp.single p 1 + Finsupp.single q 1) = μ := by
      ext r
      simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hrp : r = p
      · subst hrp; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq]; omega
      · by_cases hrq : r = q
        · subst hrq; rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq]; omega
    have hfac : MvPolynomial.monomial μ c =
        MvPolynomial.monomial ν c * (MvPolynomial.X p * MvPolynomial.X q) := by
      have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) R) =
          MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
    rw [hfac]
    exact (idealUD R n).mul_mem_left _ (Ideal.subset_span ⟨p, q, hrc, rfl⟩)

/-- Every exponent vector of degree strictly exceeding `n` in `Fin n × Fin n` is unacceptable. -/
theorem not_acceptable_of_degree_gt {n : ℕ} {μ : (Fin n × Fin n) →₀ ℕ} (hgt : n < μ.degree) :
    ¬ IsAcceptableMono μ := by
  intro hacc
  have hrow := (acceptable_support_card_eq hacc).2.1
  have hle : (μ.support.image Prod.fst).card ≤ n := by
    have := Finset.card_le_univ (μ.support.image Prod.fst)
    simpa [Fintype.card_fin] using this
  omega

/-- **Corollary 2.11 (High-Degree Saturation):** Every homogeneous polynomial of degree `> n`
lies in `idealUD R n` (hence in both `idealPDUD R n` and `idealMDUD R n`). -/
theorem mem_idealUD_of_isHomogeneous_gt (R : Type*) [CommRing R] {n k : ℕ} (hk : n < k)
    {h : MvPolynomial (Fin n × Fin n) R} (hh : h.IsHomogeneous k) :
    h ∈ idealUD R n := by
  rw [MvPolynomial.as_sum h]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have hdeg : μ.degree = k :=
    (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hμ))
  exact monomial_mem_idealUD_of_not_acceptable R (not_acceptable_of_degree_gt (by omega)) _

/-- Every acceptable exponent vector of degree `n` in `Fin n × Fin n` is `permFinsupp σ` for a
unique permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_acceptable_degree_eq {n : ℕ} {μ : (Fin n × Fin n) →₀ ℕ}
    (hacc : IsAcceptableMono μ) (hdeg : μ.degree = n) :
    ∃ σ : Equiv.Perm (Fin n), μ = permFinsupp σ := by
  obtain ⟨_, hrow, _⟩ := acceptable_support_card_eq hacc
  rw [hdeg] at hrow
  have hrow_univ : μ.support.image Prod.fst = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hrow, Fintype.card_fin])
  have hex : ∀ i : Fin n, ∃ j : Fin n, (i, j) ∈ μ.support := by
    intro i
    have hi : i ∈ μ.support.image Prod.fst := by rw [hrow_univ]; exact Finset.mem_univ i
    rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
    exact ⟨p.2, hp⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    by_contra hne
    have hne_pair : (i₁, f i₁) ≠ (i₂, f i₂) := fun h => hne (congrArg Prod.fst h)
    exact (hacc.2 _ (hf i₁) _ (hf i₂) hne_pair).2 hEq
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  ext p
  rw [permFinsupp_apply]
  by_cases hp2 : p.2 = σ p.1
  · rw [ite_pos hp2]
    have hmem : p ∈ μ.support := by
      have := hf p.1
      have : (p.1, σ p.1) ∈ μ.support := this
      rwa [← hp2, Prod.mk.eta] at this
    have hpos : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    have hle := hacc.1 p
    omega
  · rw [ite_neg hp2]
    by_contra hnz
    have hmem : p ∈ μ.support := Finsupp.mem_support_iff.mpr hnz
    have href : (p.1, σ p.1) ∈ μ.support := hf p.1
    have hne : p ≠ (p.1, σ p.1) := fun h => hp2 (congrArg Prod.snd h)
    exact (hacc.2 _ hmem _ href hne).1 rfl

/-- **Transposition Step for `det_n`:** Swapping rows `a ≠ b` relates `permMono R σ` and
`permMono R (σ * swap a b)` modulo `idealPDUD R n` over every commutative ring `R`. -/
theorem det_swap_step_mem_idealPDUD (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    permMono R σ + permMono R (σ * Equiv.swap a b) ∈ idealPDUD R n := by
  classical
  let rest : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hprod_split : ∀ τ : Equiv.Perm (Fin n),
      permMono R τ =
        (∏ r ∈ rest, MvPolynomial.X (r, τ r)) *
          (MvPolynomial.X (a, τ a) * MvPolynomial.X (b, τ b)) := by
    intro τ
    unfold permMono
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ hb_mem]
    ring
  have hrest_eq : (∏ r ∈ rest, (MvPolynomial.X (r, (σ * Equiv.swap a b) r) :
      MvPolynomial (Fin n × Fin n) R)) = ∏ r ∈ rest, MvPolynomial.X (r, σ r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
    have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hra hrb]
  rw [hprod_split σ, hprod_split (σ * Equiv.swap a b), hrest_eq, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, ← mul_add]
  have h2x2 : (MvPolynomial.X (a, σ a) * MvPolynomial.X (b, σ b) +
      MvPolynomial.X (a, σ b) * MvPolynomial.X (b, σ a) : MvPolynomial (Fin n × Fin n) R) =
      perm2x2 R a b (σ a) (σ b) := rfl
  rw [h2x2]
  exact (idealPDUD R n).mul_mem_left _
    (perm2x2_mem_idealPDUDRect R hab (fun h => hab (σ.injective h)))

/-- **Transposition Step for `perm_n`:** Swapping rows `a ≠ b` relates `permMono R σ` and
`permMono R (σ * swap a b)` modulo `idealMDUD R n` over every commutative ring `R`. -/
theorem perm_swap_step_mem_idealMDUD (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    permMono R σ - permMono R (σ * Equiv.swap a b) ∈ idealMDUD R n := by
  classical
  let rest : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hprod_split : ∀ τ : Equiv.Perm (Fin n),
      permMono R τ =
        (∏ r ∈ rest, MvPolynomial.X (r, τ r)) *
          (MvPolynomial.X (a, τ a) * MvPolynomial.X (b, τ b)) := by
    intro τ
    unfold permMono
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ hb_mem]
    ring
  have hrest_eq : (∏ r ∈ rest, (MvPolynomial.X (r, (σ * Equiv.swap a b) r) :
      MvPolynomial (Fin n × Fin n) R)) = ∏ r ∈ rest, MvPolynomial.X (r, σ r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrb : r ≠ b := (Finset.mem_erase.mp hr).1
    have hra : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hra hrb]
  rw [hprod_split σ, hprod_split (σ * Equiv.swap a b), hrest_eq, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, ← mul_sub]
  have h2x2 : (MvPolynomial.X (a, σ a) * MvPolynomial.X (b, σ b) -
      MvPolynomial.X (a, σ b) * MvPolynomial.X (b, σ a) : MvPolynomial (Fin n × Fin n) R) =
      det2x2 R a b (σ a) (σ b) := rfl
  rw [h2x2]
  exact (idealMDUD R n).mul_mem_left _
    (det2x2_mem_idealMDUDRect R hab (fun h => hab (σ.injective h)))

/-- **Characteristic-Free Binomial Generation for `det_n` (`Proposition 2.10` core):**
For every permutation `σ ∈ S_n` and every commutative ring `R`,
`permMono R σ - (σ.sign : R) • permMono R 1 ∈ idealPDUD R n`. -/
theorem det_binomial_mem_idealPDUD (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMono R σ - (Equiv.Perm.sign σ : R) • permMono R 1 ∈ idealPDUD R n := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ a b hab ih =>
      have hstep := det_swap_step_mem_idealPDUD R τ hab
      have hsign : (Equiv.Perm.sign (τ * Equiv.swap a b) : R) = -(Equiv.Perm.sign τ : R) := by
        rw [map_mul, Equiv.Perm.sign_swap hab]; simp
      rw [hsign, neg_smul, sub_neg_eq_add]
      have hcomb : permMono R (τ * Equiv.swap a b) + (Equiv.Perm.sign τ : R) • permMono R 1 =
          (permMono R τ + permMono R (τ * Equiv.swap a b)) -
            (permMono R τ - (Equiv.Perm.sign τ : R) • permMono R 1) := by abel
      rw [hcomb]
      exact (idealPDUD R n).sub_mem hstep ih

/-- **Characteristic-Free Binomial Generation for `perm_n` (`Proposition 2.10` dual core):**
For every permutation `σ ∈ S_n` and every commutative ring `R`,
`permMono R σ - permMono R 1 ∈ idealMDUD R n`. -/
theorem perm_binomial_mem_idealMDUD (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMono R σ - permMono R 1 ∈ idealMDUD R n := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ a b hab ih =>
      have hstep := perm_swap_step_mem_idealMDUD R τ hab
      have hcomb : permMono R (τ * Equiv.swap a b) - permMono R 1 =
          (permMono R τ - permMono R 1) -
            (permMono R τ - permMono R (τ * Equiv.swap a b)) := by abel
      rw [hcomb]
      exact (idealMDUD R n).sub_mem ih hstep

/-- **Repaired Proposition 2.10 (Determinant, arbitrary `[Field F]`):**
A homogeneous degree-`n` polynomial `h` annihilates `detPoly F n` iff `h ∈ idealPDUD F n`. -/
theorem prop2_10_det (F : Type*) [Field F] {n : ℕ}
    {h : MvPolynomial (Fin n × Fin n) F} (hh : h.IsHomogeneous n) :
    h ∈ apolarIdeal (detPoly F n) ↔ h ∈ idealPDUD F n := by
  classical
  constructor
  · intro hann
    have hcoeff0 : (contract h (detPoly F n)).coeff 0 = 0 := by
      rw [mem_apolarIdeal.mp hann, coeff_zero']
    rw [coeff_contract] at hcoeff0
    -- Split `h` into acceptable (permutation) terms and unacceptable terms
    let h_acc : MvPolynomial (Fin n × Fin n) F :=
      ∑ σ : Equiv.Perm (Fin n), h.coeff (permFinsupp σ) • permMono F σ
    have h_diff_mem : h - h_acc ∈ idealPDUD F n := by
      have hsum_split : h - h_acc =
          ∑ μ ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ),
            MvPolynomial.monomial μ (h.coeff μ) := by
        ext μ
        rw [coeff_sub']
        have hrhs : (∑ ν ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ),
            MvPolynomial.monomial ν (h.coeff ν)).coeff μ =
            ∑ ν ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ),
              (MvPolynomial.monomial ν (h.coeff ν)).coeff μ := MvPolynomial.coeff_sum _ _ _
        rw [hrhs]
        by_cases hacc : IsAcceptableMono μ
        · have hnot : μ ∉ h.support.filter (fun μ => ¬ IsAcceptableMono μ) := by
            simp [hacc]
          rw [Finset.sum_eq_zero (fun ν hν => by
            rw [MvPolynomial.coeff_monomial, ite_neg (fun hEq : ν = μ => hnot (hEq ▸ hν))])]
          by_cases hmem : μ ∈ h.support
          · have hdeg : μ.degree = n :=
              (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hmem))
            obtain ⟨σ, rfl⟩ := exists_perm_of_acceptable_degree_eq hacc hdeg
            have hacc_c : h_acc.coeff (permFinsupp σ) = h.coeff (permFinsupp σ) := by
              simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
                permMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
              rw [Finset.sum_eq_single σ]
              · simp
              · intro τ _ hne; rw [ite_neg (fun h => hne (permFinsupp_injective h)), mul_zero]
              · intro habs; exact absurd (Finset.mem_univ σ) habs
            rw [hacc_c, sub_self]
          · have hz : h.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hmem
            have hacc_c : h_acc.coeff μ = 0 := by
              simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
                permMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
              refine Finset.sum_eq_zero fun σ _ => ?_
              by_cases hEq : permFinsupp σ = μ
              · subst hEq; rw [hz, zero_mul]
              · rw [ite_neg hEq, mul_zero]
            rw [hz, hacc_c, sub_self]
        · have hacc_c : h_acc.coeff μ = 0 := by
            simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
              permMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
            refine Finset.sum_eq_zero fun σ _ => ?_
            have hne : permFinsupp σ ≠ μ := by
              intro hEq; subst hEq
              apply hacc
              constructor
              · intro p; rw [permFinsupp_apply]; split_ifs <;> omega
              · intro p hp q hq hpq
                have hp' := (mem_support_permFinsupp σ p).mp hp
                have hq' := (mem_support_permFinsupp σ q).mp hq
                exact ⟨fun h1 => hpq (Prod.ext h1 (hp'.trans (h1 ▸ hq'.symm))),
                  fun h2 => hpq (Prod.ext (σ.injective (hp'.symm.trans (h2.trans hq'))) h2)⟩
            rw [ite_neg hne, mul_zero]
          rw [hacc_c, sub_zero]
          by_cases hmem : μ ∈ h.support
          · have hfilt : μ ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ) :=
              Finset.mem_filter.mpr ⟨hmem, hacc⟩
            rw [Finset.sum_eq_single μ]
            · simp
            · intro ν _ hne; rw [MvPolynomial.coeff_monomial, ite_neg hne]
            · intro habs; exact absurd hfilt habs
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            symm
            refine Finset.sum_eq_zero fun ν hν => ?_
            rw [MvPolynomial.coeff_monomial, ite_neg (fun hEq : ν = μ => hmem (hEq ▸ (Finset.mem_filter.mp hν).1))]
      rw [hsum_split]
      refine Ideal.sum_mem _ fun μ hμ => ?_
      have hle : idealUD F n ≤ idealPDUD F n := Ideal.span_mono Set.subset_union_right
      exact hle (monomial_mem_idealUD_of_not_acceptable F (Finset.mem_filter.mp hμ).2 _)
    -- Now `h_acc` also annihilates `detPoly F n`, giving `∑ σ, h.coeff (permFinsupp σ) * σ.sign = 0`
    have hsum0 : ∑ σ : Equiv.Perm (Fin n), h.coeff (permFinsupp σ) * (Equiv.Perm.sign σ : F) = 0 := by
      have hacc_ann : h_acc ∈ apolarIdeal (detPoly F n) := by
        have hEq : h_acc = h - (h - h_acc) := by abel
        rw [hEq]
        exact (apolarIdeal (detPoly F n)).sub_mem hann (idealPDUD_le_apolarIdeal_detPoly F n h_diff_mem)
      have hc0 := congrArg (fun p : MvPolynomial (Fin n × Fin n) F => p.coeff 0)
        (mem_apolarIdeal.mp hacc_ann)
      rw [coeff_zero', contract_sum_left, MvPolynomial.coeff_sum] at hc0
      rw [← hc0]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [contract_smul_left, MvPolynomial.coeff_smul, permMono_eq_monomial,
        coeff_contract_monomial, one_mul, add_zero, coeff_detPoly_permFinsupp, smul_eq_mul]
    have hacc_eq : h_acc =
        ∑ σ : Equiv.Perm (Fin n),
          h.coeff (permFinsupp σ) • (permMono F σ - (Equiv.Perm.sign σ : F) • permMono F 1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, hsum0, zero_smul,
        sub_zero]
      rfl
    have hacc_mem : h_acc ∈ idealPDUD F n := by
      rw [hacc_eq]
      refine Ideal.sum_mem _ fun σ _ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      exact (idealPDUD F n).mul_mem_left _ (det_binomial_mem_idealPDUD F σ)
    have hrecon : h = (h - h_acc) + h_acc := by abel
    rw [hrecon]
    exact (idealPDUD F n).add_mem h_diff_mem hacc_mem
  · exact fun hmem => idealPDUD_le_apolarIdeal_detPoly F n hmem

/-- **Repaired Proposition 2.10 (Permanent Dual, arbitrary `[Field F]`):**
A homogeneous degree-`n` polynomial `h` annihilates `permPoly F n` iff `h ∈ idealMDUD F n`. -/
theorem prop2_10_perm (F : Type*) [Field F] {n : ℕ}
    {h : MvPolynomial (Fin n × Fin n) F} (hh : h.IsHomogeneous n) :
    h ∈ apolarIdeal (permPoly F n) ↔ h ∈ idealMDUD F n := by
  classical
  constructor
  · intro hann
    let h_acc : MvPolynomial (Fin n × Fin n) F :=
      ∑ σ : Equiv.Perm (Fin n), h.coeff (permFinsupp σ) • permMono F σ
    have h_diff_mem : h - h_acc ∈ idealMDUD F n := by
      have hsum_split : h - h_acc =
          ∑ μ ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ),
            MvPolynomial.monomial μ (h.coeff μ) := by
        ext μ
        rw [coeff_sub']
        have hrhs : (∑ ν ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ),
            MvPolynomial.monomial ν (h.coeff ν)).coeff μ =
            ∑ ν ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ),
              (MvPolynomial.monomial ν (h.coeff ν)).coeff μ := MvPolynomial.coeff_sum _ _ _
        rw [hrhs]
        by_cases hacc : IsAcceptableMono μ
        · have hnot : μ ∉ h.support.filter (fun μ => ¬ IsAcceptableMono μ) := by simp [hacc]
          rw [Finset.sum_eq_zero (fun ν hν => by
            rw [MvPolynomial.coeff_monomial, ite_neg (fun hEq : ν = μ => hnot (hEq ▸ hν))])]
          by_cases hmem : μ ∈ h.support
          · have hdeg : μ.degree = n :=
              (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hmem))
            obtain ⟨σ, rfl⟩ := exists_perm_of_acceptable_degree_eq hacc hdeg
            have hacc_c : h_acc.coeff (permFinsupp σ) = h.coeff (permFinsupp σ) := by
              simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
                permMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
              rw [Finset.sum_eq_single σ]
              · simp
              · intro τ _ hne; rw [ite_neg (fun h => hne (permFinsupp_injective h)), mul_zero]
              · intro habs; exact absurd (Finset.mem_univ σ) habs
            rw [hacc_c, sub_self]
          · have hz : h.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hmem
            have hacc_c : h_acc.coeff μ = 0 := by
              simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
                permMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
              refine Finset.sum_eq_zero fun σ _ => ?_
              by_cases hEq : permFinsupp σ = μ
              · subst hEq; rw [hz, zero_mul]
              · rw [ite_neg hEq, mul_zero]
            rw [hz, hacc_c, sub_self]
        · have hacc_c : h_acc.coeff μ = 0 := by
            simp only [h_acc, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
              permMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
            refine Finset.sum_eq_zero fun σ _ => ?_
            have hne : permFinsupp σ ≠ μ := by
              intro hEq; subst hEq
              apply hacc
              constructor
              · intro p; rw [permFinsupp_apply]; split_ifs <;> omega
              · intro p hp q hq hpq
                have hp' := (mem_support_permFinsupp σ p).mp hp
                have hq' := (mem_support_permFinsupp σ q).mp hq
                exact ⟨fun h1 => hpq (Prod.ext h1 (hp'.trans (h1 ▸ hq'.symm))),
                  fun h2 => hpq (Prod.ext (σ.injective (hp'.symm.trans (h2.trans hq'))) h2)⟩
            rw [ite_neg hne, mul_zero]
          rw [hacc_c, sub_zero]
          by_cases hmem : μ ∈ h.support
          · have hfilt : μ ∈ h.support.filter (fun μ => ¬ IsAcceptableMono μ) :=
              Finset.mem_filter.mpr ⟨hmem, hacc⟩
            rw [Finset.sum_eq_single μ]
            · simp
            · intro ν _ hne; rw [MvPolynomial.coeff_monomial, ite_neg hne]
            · intro habs; exact absurd hfilt habs
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            symm
            refine Finset.sum_eq_zero fun ν hν => ?_
            rw [MvPolynomial.coeff_monomial,
              ite_neg (fun hEq : ν = μ => hmem (hEq ▸ (Finset.mem_filter.mp hν).1))]
      rw [hsum_split]
      refine Ideal.sum_mem _ fun μ hμ => ?_
      have hle : idealUD F n ≤ idealMDUD F n := Ideal.span_mono Set.subset_union_right
      exact hle (monomial_mem_idealUD_of_not_acceptable F (Finset.mem_filter.mp hμ).2 _)
    have hsum0 : ∑ σ : Equiv.Perm (Fin n), h.coeff (permFinsupp σ) = 0 := by
      have hacc_ann : h_acc ∈ apolarIdeal (permPoly F n) := by
        have hEq : h_acc = h - (h - h_acc) := by abel
        rw [hEq]
        exact (apolarIdeal (permPoly F n)).sub_mem hann
          (idealMDUD_le_apolarIdeal_permPoly F n h_diff_mem)
      have hc0 := congrArg (fun p : MvPolynomial (Fin n × Fin n) F => p.coeff 0)
        (mem_apolarIdeal.mp hacc_ann)
      rw [coeff_zero', contract_sum_left, MvPolynomial.coeff_sum] at hc0
      rw [← hc0]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [contract_smul_left, MvPolynomial.coeff_smul, permMono_eq_monomial,
        coeff_contract_monomial, one_mul, add_zero, coeff_permPoly_permFinsupp, smul_eq_mul, mul_one]
    have hacc_eq : h_acc =
        ∑ σ : Equiv.Perm (Fin n), h.coeff (permFinsupp σ) • (permMono F σ - permMono F 1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
      rfl
    have hacc_mem : h_acc ∈ idealMDUD F n := by
      rw [hacc_eq]
      refine Ideal.sum_mem _ fun σ _ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      exact (idealMDUD F n).mul_mem_left _ (perm_binomial_mem_idealMDUD F σ)
    have hrecon : h = (h - h_acc) + h_acc := by abel
    rw [hrecon]
    exact (idealMDUD F n).add_mem h_diff_mem hacc_mem
  · exact fun hmem => idealMDUD_le_apolarIdeal_permPoly F n hmem

/-- **Erratum `[SH12-E1]` Negative Witness (`NC-M4`):**
In Shafiei's printed proof of Proposition 2.10 (p. 8), the `2 × 2` minor `M_{11} = d_{22} d_{33} -
d_{23} d_{32}` is used instead of the `2 × 2` permanent `P_{11} = d_{22} d_{33} + d_{23} d_{32}`.
Over any field with `(2 : F) ≠ 0`, contracting `det_3` by `M_{11}` yields `2 • X (0, 0) ≠ 0`. -/
theorem erratum_E1_minor_fails_annihilate_det3 (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    contract (det2x2 F (1 : Fin 3) 2 1 2) (detPoly F 3) =
      (2 : F) • MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) ∧
    contract (det2x2 F (1 : Fin 3) 2 1 2) (detPoly F 3) ≠ 0 := by
  have hval : contract (det2x2 F (1 : Fin 3) 2 1 2) (detPoly F 3) =
      (2 : F) • MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) := by
    have hX : ∀ p q : Fin 3 × Fin 3,
        (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin 3 × Fin 3) F) =
          MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
      intro p q; simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    have hadd : det2x2 F (1 : Fin 3) 2 1 2 =
        perm2x2 F (1 : Fin 3) 2 1 2 -
          (2 : F) • (MvPolynomial.X ((1 : Fin 3), (2 : Fin 3)) * MvPolynomial.X (2, 1)) := by
      unfold det2x2 perm2x2
      rw [MvPolynomial.smul_eq_C_mul, map_ofNat]
      ring
    rw [hadd, contract_sub_left, perm2x2_contract_detPoly F (by decide) (by decide), zero_sub,
      contract_smul_left, hX]
    ext γ
    rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_smul, coeff_contract_monomial, one_mul,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul, smul_eq_mul]
    by_cases hγ : γ = Finsupp.single ((0 : Fin 3), (0 : Fin 3)) 1
    · subst hγ
      let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hτ : permFinsupp τ =
          Finsupp.single ((1 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (2, 1) 1 +
            Finsupp.single (0, 0) 1 := by
        ext p
        rcases p with ⟨r, c⟩
        fin_cases r <;> fin_cases c <;> simp [permFinsupp_apply, hτ0, τ]
      rw [← hτ, coeff_detPoly_permFinsupp, Equiv.Perm.sign_swap (by decide), ite_pos rfl]
      simp
    · rw [ite_neg (Ne.symm hγ), mul_zero]
      have hz : (detPoly F 3).coeff
          (Finsupp.single ((1 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (2, 1) 1 + γ) = 0 := by
        apply coeff_detPoly_eq_zero_of_not_perm
        intro σ hσ
        have h1 : σ 1 = 2 := by
          have hm : ((1 : Fin 3), (2 : Fin 3)) ∈ (permFinsupp σ).support := by
            rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
              Finsupp.single_eq_same]; omega
          exact ((mem_support_permFinsupp σ (1, 2)).mp hm).symm
        have h2' : σ 2 = 1 := by
          have hm : ((2 : Fin 3), (1 : Fin 3)) ∈ (permFinsupp σ).support := by
            rw [hσ, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply,
              Finsupp.single_eq_same]; omega
          exact ((mem_support_permFinsupp σ (2, 1)).mp hm).symm
        have h0 : σ 0 = 0 := by
          have hne1 : σ 0 ≠ 2 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
          have hne2 : σ 0 ≠ 1 := fun h => absurd (σ.injective (h.trans h2'.symm)) (by decide)
          apply Fin.ext
          have hlt := (σ 0).2
          have hv1 : (σ 0).1 ≠ 2 := fun h => hne1 (Fin.ext h)
          have hv2 : (σ 0).1 ≠ 1 := fun h => hne2 (Fin.ext h)
          omega
        have hsw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hσeq : σ = Equiv.swap 1 2 := by
          ext x; fin_cases x <;> simp [h0, h1, h2', hsw0]
        have hτ : permFinsupp (Equiv.swap (1 : Fin 3) 2) =
            Finsupp.single ((1 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (2, 1) 1 +
              Finsupp.single (0, 0) 1 := by
          ext p; rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> simp [permFinsupp_apply, hsw0]
        rw [hσeq, hτ] at hσ
        exact hγ (add_left_cancel hσ).symm
      rw [hz, mul_zero, neg_zero]
  refine ⟨hval, ?_⟩
  intro h0
  rw [h0] at hval
  have hc := congrArg (fun p : MvPolynomial (Fin 3 × Fin 3) F =>
    p.coeff (Finsupp.single ((0 : Fin 3), (0 : Fin 3)) 1)) hval
  simp only [coeff_zero', MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul,
    ↓reduceIte, mul_one] at hc
  exact h2 hc.symm

/-- **Erratum `[SH12-E1]` Repaired `n = 3` Permanent Identity:**
`X (0, 0) * P_{00} - X (2, 1) * P_{21} = X(0,0)X(1,1)X(2,2) - X(0,2)X(1,0)X(2,1) ∈ idealPDUD F 3`
using `2 × 2` permanents (never `2 × 2` minors). -/
theorem erratum_E1_repaired_n3_permanent_identity (R : Type*) [CommRing R] :
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) * perm2x2 R 1 2 1 2 -
      MvPolynomial.X (2, 1) * perm2x2 R 0 1 0 2 =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) -
        MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) ∧
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 3)) * perm2x2 R 1 2 1 2 -
      MvPolynomial.X (2, 1) * perm2x2 R 0 1 0 2) ∈ idealPDUD R 3 := by
  constructor
  · unfold perm2x2; ring
  · refine (idealPDUD R 3).sub_mem ?_ ?_
    · exact (idealPDUD R 3).mul_mem_left _ (perm2x2_mem_idealPDUDRect R (by decide) (by decide))
    · exact (idealPDUD R 3).mul_mem_left _ (perm2x2_mem_idealPDUDRect R (by decide) (by decide))

/-- **Erratum `[SH12-E2]` Constructive Bridging Permutation (`n ≥ 3`):**
For any `n ≥ 3` and any two permutations `σ, τ : Equiv.Perm (Fin n)` with no common fixed entry
(`∀ i, σ i ≠ τ i`), there exists a bridging permutation `β : Equiv.Perm (Fin n)` sharing row `0`
with `σ` (`β 0 = σ 0`) and some row `j ≠ 0` with `τ` (`β j = τ j`). -/
theorem erratum_E2_constructive_bridge_perm {n : ℕ} (hn : 3 ≤ n)
    (σ τ : Equiv.Perm (Fin n)) (hdisj : ∀ i : Fin n, σ i ≠ τ i) :
    ∃ (β : Equiv.Perm (Fin n)) (j : Fin n),
      j ≠ ⟨0, by omega⟩ ∧ β ⟨0, by omega⟩ = σ ⟨0, by omega⟩ ∧ β j = τ j := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  let bad : Finset (Fin n) := {z, τ.symm (σ z)}
  have hbad_lt : bad.card < (Finset.univ : Finset (Fin n)).card := by
    have hle : bad.card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp he
    have := Finset.card_le_card hsub
    omega
  obtain ⟨j, hj⟩ := hne
  have hj_not : j ∉ bad := (Finset.mem_sdiff.mp hj).2
  have hjz : j ≠ z := fun h => hj_not (by simp [bad, h])
  have hτj_ne : τ j ≠ σ z := fun h =>
    hj_not (by simp only [bad, Finset.mem_insert, Finset.mem_singleton]; right; rw [← h]; simp)
  let domRest : Finset (Fin n) := Finset.univ \ {z, j}
  let codRest : Finset (Fin n) := Finset.univ \ {σ z, τ j}
  have hdom_card : domRest.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hjz.symm]
  have hcod_card : codRest.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hτj_ne.symm]
  let eRest : domRest ≃ codRest := Fintype.equivOfCardEq (by simp [hdom_card, hcod_card])
  let f : Fin n → Fin n := fun i =>
    if hiz : i = z then σ z
    else if hij : i = j then τ j
    else (eRest ⟨i, by
      simp only [domRest, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      exact ⟨hiz, hij⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha1 : a = z <;> by_cases hb1 : b = z
    · exact ha1.trans hb1.symm
    · by_cases hb2 : b = j
      · simp only [f, ha1, hb2, hjz, ↓reduceDIte] at hab
        exact absurd hab.symm hτj_ne
      · simp only [f, ha1, hb1, hb2, ↓reduceDIte] at hab
        have hmem := (eRest ⟨b, by simp [domRest, hb1, hb2]⟩).2
        rw [← hab] at hmem
        simp [codRest] at hmem
    · by_cases ha2 : a = j
      · simp only [f, hb1, ha2, hjz, ↓reduceDIte] at hab
        exact absurd hab hτj_ne
      · simp only [f, ha1, hb1, ha2, ↓reduceDIte] at hab
        have hmem := (eRest ⟨a, by simp [domRest, ha1, ha2]⟩).2
        rw [hab] at hmem
        simp [codRest] at hmem
    · by_cases ha2 : a = j <;> by_cases hb2 : b = j
      · exact ha2.trans hb2.symm
      · simp only [f, hb1, ha2, hb2, hjz, ↓reduceDIte] at hab
        have hmem := (eRest ⟨b, by simp [domRest, hb1, hb2]⟩).2
        rw [← hab] at hmem
        simp [codRest] at hmem
      · simp only [f, ha1, ha2, hb2, hjz, ↓reduceDIte] at hab
        have hmem := (eRest ⟨a, by simp [domRest, ha1, ha2]⟩).2
        rw [hab] at hmem
        simp [codRest] at hmem
      · simp only [f, ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
        have hEq := eRest.injective (Subtype.ext hab)
        exact congrArg Subtype.val hEq
  let β : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have _ := hdisj z
  refine ⟨β, j, hjz, ?_, ?_⟩
  · change f z = σ z; simp [f]
  · change f j = τ j; simp [f, hjz]

/-! ## Section 3: Repaired Corollary 2.11 (`[SH12-E3]`), Theorems 2.12 & 2.13 -/

/-- Helper: order-preserving submatrix renaming sends `idealPDUD R k` into `idealPDUDRect R m n`. -/
theorem rename_mem_idealPDUDRect_of_mem_idealPDUD (R : Type*) [CommRing R] {k m n : ℕ}
    (ιR : Fin k ↪o Fin m) (ιC : Fin k ↪o Fin n)
    {p : MvPolynomial (Fin k × Fin k) R} (hp : p ∈ idealPDUD R k) :
    MvPolynomial.rename (fun q : Fin k × Fin k => (ιR q.1, ιC q.2)) p ∈ idealPDUDRect R m n := by
  let emb : Fin k × Fin k → Fin m × Fin n := fun q => (ιR q.1, ιC q.2)
  have hle : Ideal.map (MvPolynomial.rename emb).toRingHom (idealPDUD R k) ≤ idealPDUDRect R m n := by
    rw [idealPDUD, idealPDUDRect, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, (⟨i, j, a, b, hij, hab, rfl⟩ | ⟨p₁, p₂, hp12, rfl⟩), rfl⟩
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, perm2x2, map_add, map_mul,
        MvPolynomial.rename_X]
      exact Ideal.subset_span (Or.inl ⟨ιR i, ιR j, ιC a, ιC b, ιR.strictMono hij, ιC.strictMono hab,
        rfl⟩)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_X]
      have hrc : (emb p₁).1 = (emb p₂).1 ∨ (emb p₁).2 = (emb p₂).2 := by
        rcases hp12 with h1 | h2
        · left; exact congrArg ιR h1
        · right; exact congrArg ιC h2
      exact Ideal.subset_span (Or.inr ⟨emb p₁, emb p₂, hrc, rfl⟩)
  exact hle (Ideal.mem_map_of_mem _ hp)

/-- Helper: order-preserving submatrix renaming sends `idealMDUD R k` into `idealMDUDRect R m n`. -/
theorem rename_mem_idealMDUDRect_of_mem_idealMDUD (R : Type*) [CommRing R] {k m n : ℕ}
    (ιR : Fin k ↪o Fin m) (ιC : Fin k ↪o Fin n)
    {p : MvPolynomial (Fin k × Fin k) R} (hp : p ∈ idealMDUD R k) :
    MvPolynomial.rename (fun q : Fin k × Fin k => (ιR q.1, ιC q.2)) p ∈ idealMDUDRect R m n := by
  let emb : Fin k × Fin k → Fin m × Fin n := fun q => (ιR q.1, ιC q.2)
  have hle : Ideal.map (MvPolynomial.rename emb).toRingHom (idealMDUD R k) ≤ idealMDUDRect R m n := by
    rw [idealMDUD, idealMDUDRect, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, (⟨i, j, a, b, hij, hab, rfl⟩ | ⟨p₁, p₂, hp12, rfl⟩), rfl⟩
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, det2x2, map_sub, map_mul,
        MvPolynomial.rename_X]
      exact Ideal.subset_span (Or.inl ⟨ιR i, ιR j, ιC a, ιC b, ιR.strictMono hij, ιC.strictMono hab,
        rfl⟩)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_X]
      have hrc : (emb p₁).1 = (emb p₂).1 ∨ (emb p₁).2 = (emb p₂).2 := by
        rcases hp12 with h1 | h2
        · left; exact congrArg ιR h1
        · right; exact congrArg ιC h2
      exact Ideal.subset_span (Or.inr ⟨emb p₁, emb p₂, hrc, rfl⟩)
  exact hle (Ideal.mem_map_of_mem _ hp)

/-- Contraction commutes with injective variable renaming when both polynomials are supported in
the range of the embedding. -/
theorem contract_rename_inj {σ τ R : Type*} [CommSemiring R] {e : σ → τ}
    (he : Function.Injective e) (g f : MvPolynomial σ R) :
    contract (MvPolynomial.rename e g) (MvPolynomial.rename e f) =
      MvPolynomial.rename e (contract g f) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial α c =>
      ext γ
      rw [MvPolynomial.rename_monomial, coeff_contract_monomial]
      by_cases hdom : ∃ δ : σ →₀ ℕ, Finsupp.mapDomain e δ = γ
      · rcases hdom with ⟨δ, rfl⟩
        rw [← Finsupp.mapDomain_add, MvPolynomial.coeff_rename_mapDomain _ he,
          MvPolynomial.coeff_rename_mapDomain _ he, coeff_contract_monomial]
      · push Not at hdom
        have hren0 : (MvPolynomial.rename e (contract (MvPolynomial.monomial α c) f)).coeff γ = 0 := by
          apply MvPolynomial.coeff_rename_eq_zero
          intro δ hδ
          exact absurd hδ (hdom δ)
        rw [hren0]
        refine mul_eq_zero_of_right c ?_
        apply MvPolynomial.coeff_rename_eq_zero
        intro β hβ
        exfalso
        -- If `mapDomain e β = mapDomain e α + γ`, then `γ` is supported in `Set.range e`!
        have hsupp : ∀ y ∈ γ.support, y ∈ Set.range e := by
          intro y hy
          have hpos : 0 < (Finsupp.mapDomain e β) y := by
            rw [hβ, Finsupp.add_apply]
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
            omega
          by_contra hnr
          rw [Finsupp.mapDomain_of_notMem_range β y hnr] at hpos
          omega
        let δ : σ →₀ ℕ := Finsupp.onFinset (Finset.image (fun y =>
            if hy : y ∈ Set.range e then Classical.choose hy else Classical.choose
              (show ∃ _ : σ, True from by
                have : γ ≠ 0 := fun h => hdom 0 (by simp [h])
                obtain ⟨y₀, hy₀⟩ := Finsupp.support_nonempty_iff.mpr this
                rcases hsupp y₀ hy₀ with ⟨x₀, _⟩
                exact ⟨x₀, trivial⟩)) γ.support)
          (fun x => γ (e x))
          (fun x hx => by
            rw [Finset.mem_image]
            refine ⟨e x, Finsupp.mem_support_iff.mpr hx, ?_⟩
            have hr : e x ∈ Set.range e := ⟨x, rfl⟩
            simp only [hr, ↓reduceDIte]
            exact he (Classical.choose_spec hr))
        apply hdom δ
        ext y
        by_cases hy : y ∈ Set.range e
        · rcases hy with ⟨x, rfl⟩
          rw [Finsupp.mapDomain_apply_of_injective he]
          rfl
        · rw [Finsupp.mapDomain_of_notMem_range _ y hy]
          symm
          by_contra hnz
          exact hy (hsupp y (Finsupp.mem_support_iff.mpr hnz))
  | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, contract_add_left, contract_add_left, map_add, ih₁, ih₂]

/-- **Support-Decomposition Support Lemma (`[SH12-E3]`):**
For any rectangular `m × n` matrix (`k ≤ m`, `k ≤ n`) and any homogeneous degree-`k` polynomial
`h : MvPolynomial (Fin m × Fin n) F`, `h` decomposes uniquely as an unacceptable part in
`idealUDRect F m n` plus a sum of `k × k` submatrix components `rename emb_{I,J} (h'_{I,J})`,
each homogeneous of degree `k`, whose contraction against `detMinor_{I',J'}` / `permMinor_{I',J'}`
vanishes whenever `(I', J') ≠ (I, J)`. -/
private theorem rect_support_decomp (F : Type*) [Field F] {m n k : ℕ}
    {h : MvPolynomial (Fin m × Fin n) F} (hh : h.IsHomogeneous k) :
    let RectPair := { p : Finset (Fin m) × Finset (Fin n) // p.1.card = k ∧ p.2.card = k }
    ∃ (h_unacc : MvPolynomial (Fin m × Fin n) F)
      (h_sub : RectPair → MvPolynomial (Fin k × Fin k) F),
      h_unacc ∈ idealUDRect F m n ∧
      (∀ p : RectPair, (h_sub p).IsHomogeneous k) ∧
      h = h_unacc + ∑ p : RectPair,
        MvPolynomial.rename
          (fun q : Fin k × Fin k => (p.1.1.orderEmbOfFin p.2.1 q.1, p.1.2.orderEmbOfFin p.2.2 q.2))
          (h_sub p) ∧
      (∀ (p q : RectPair), p ≠ q → ∀ (f : MvPolynomial (Fin k × Fin k) F),
        f.IsHomogeneous k →
        (∀ μ ∈ f.support, μ.support.image Prod.fst = Finset.univ ∧
          μ.support.image Prod.snd = Finset.univ) →
        contract (MvPolynomial.rename
          (fun r : Fin k × Fin k => (q.1.1.orderEmbOfFin q.2.1 r.1, q.1.2.orderEmbOfFin q.2.2 r.2))
          (h_sub q))
          (MvPolynomial.rename
          (fun r : Fin k × Fin k => (p.1.1.orderEmbOfFin p.2.1 r.1, p.1.2.orderEmbOfFin p.2.2 r.2))
          f) = 0) := by
  classical
  intro RectPair
  -- Define rectangular acceptability predicate
  let IsAccRect : ((Fin m × Fin n) →₀ ℕ) → Prop := fun μ =>
    (∀ p, μ p ≤ 1) ∧
    (∀ p ∈ μ.support, ∀ q ∈ μ.support, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)
  have hacc_card : ∀ μ : (Fin m × Fin n) →₀ ℕ, IsAccRect μ →
      μ.support.card = μ.degree ∧
        (μ.support.image Prod.fst).card = μ.degree ∧
        (μ.support.image Prod.snd).card = μ.degree := by
    intro μ hμ
    have hcard : μ.support.card = μ.degree := by
      have hsum : ∑ p ∈ μ.support, μ p = ∑ _p ∈ μ.support, 1 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpos : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hle := hμ.1 p
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum; exact hsum.symm
    have hr : (μ.support.image Prod.fst).card = μ.support.card :=
      Finset.card_image_of_injOn fun p hp q hq h => by
        by_contra hne; exact (hμ.2 p hp q hq hne).1 h
    have hc : (μ.support.image Prod.snd).card = μ.support.card :=
      Finset.card_image_of_injOn fun p hp q hq h => by
        by_contra hne; exact (hμ.2 p hp q hq hne).2 h
    exact ⟨hcard, hr.trans hcard, hc.trans hcard⟩
  have hnot_acc_mem : ∀ μ : (Fin m × Fin n) →₀ ℕ, ¬ IsAccRect μ → ∀ c : F,
      MvPolynomial.monomial μ c ∈ idealUDRect F m n := by
    intro μ hμ c
    have hcases : (∃ p : Fin m × Fin n, 2 ≤ μ p) ∨
        (∃ p ∈ μ.support, ∃ q ∈ μ.support, p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)) := by
      by_contra hc; push Not at hc; apply hμ
      exact ⟨fun p => by have := hc.1 p; omega, fun p hp q hq hpq => hc.2 p hp q hq hpq⟩
    rcases hcases with ⟨p, hp⟩ | ⟨p, hp, q, hq, hpq, hrc⟩
    · let ν : (Fin m × Fin n) →₀ ℕ := μ - Finsupp.single p 2
      have hadd : ν + (Finsupp.single p 1 + Finsupp.single p 1) = μ := by
        ext r; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hr : r = p
        · subst hr; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hr]
      have hfac : MvPolynomial.monomial μ c =
          MvPolynomial.monomial ν c * (MvPolynomial.X p * MvPolynomial.X p) := by
        have hX : (MvPolynomial.X p * MvPolynomial.X p : MvPolynomial (Fin m × Fin n) F) =
            MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single p 1) 1 := by
          simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
      rw [hfac]
      exact (idealUDRect F m n).mul_mem_left _ (Ideal.subset_span ⟨p, p, Or.inl rfl, rfl⟩)
    · let ν : (Fin m × Fin n) →₀ ℕ := μ - (Finsupp.single p 1 + Finsupp.single q 1)
      have hp1 : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hq1 : 1 ≤ μ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      have hadd : ν + (Finsupp.single p 1 + Finsupp.single q 1) = μ := by
        ext r; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hrp : r = p
        · subst hrp; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq]; omega
        · by_cases hrq : r = q
          · subst hrq; rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq]; omega
      have hfac : MvPolynomial.monomial μ c =
          MvPolynomial.monomial ν c * (MvPolynomial.X p * MvPolynomial.X q) := by
        have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin m × Fin n) F) =
            MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
          simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
      rw [hfac]
      exact (idealUDRect F m n).mul_mem_left _ (Ideal.subset_span ⟨p, q, hrc, rfl⟩)
  let embOf : RectPair → (Fin k × Fin k → Fin m × Fin n) :=
    fun p q => (p.1.1.orderEmbOfFin p.2.1 q.1, p.1.2.orderEmbOfFin p.2.2 q.2)
  have hemb_inj : ∀ p : RectPair, Function.Injective (embOf p) := fun p q₁ q₂ h =>
    Prod.ext ((p.1.1.orderEmbOfFin p.2.1).injective (congrArg Prod.fst h))
      ((p.1.2.orderEmbOfFin p.2.2).injective (congrArg Prod.snd h))
  let h_unacc : MvPolynomial (Fin m × Fin n) F :=
    ∑ μ ∈ h.support.filter (fun μ => ¬ IsAccRect μ), MvPolynomial.monomial μ (h.coeff μ)
  let h_sub : RectPair → MvPolynomial (Fin k × Fin k) F := fun p =>
    ∑ σ : Equiv.Perm (Fin k),
      h.coeff (Finsupp.mapDomain (embOf p) (permFinsupp σ)) • permMono F σ
  have hunacc_mem : h_unacc ∈ idealUDRect F m n :=
    Ideal.sum_mem _ fun μ hμ => hnot_acc_mem μ (Finset.mem_filter.mp hμ).2 _
  have hsub_hom : ∀ p : RectPair, (h_sub p).IsHomogeneous k := by
    intro p
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, permMono_eq_monomial]
    have hmon : (MvPolynomial.monomial (permFinsupp σ) (1 : F)).IsHomogeneous k := by
      simpa using isHomogeneous_monomial_degree (permFinsupp σ) (1 : F)
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul hmon
  have hsub_proj : ∀ (p : RectPair) (μ : (Fin m × Fin n) →₀ ℕ),
      μ ∈ (MvPolynomial.rename (embOf p) (h_sub p)).support →
      μ.support.image Prod.fst = p.1.1 ∧ μ.support.image Prod.snd = p.1.2 := by
    intro p μ hμ
    rw [map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ
    have hex : ∃ σ : Equiv.Perm (Fin k),
        (MvPolynomial.rename (embOf p)
          (h.coeff (Finsupp.mapDomain (embOf p) (permFinsupp σ)) • permMono F σ)).coeff μ ≠ 0 := by
      by_contra hall; push Not at hall; exact hμ (Finset.sum_eq_zero fun σ _ => hall σ)
    rcases hex with ⟨σ, hσ⟩
    rw [map_smul, MvPolynomial.coeff_smul, permMono_eq_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.coeff_monomial] at hσ
    split_ifs at hσ with hEq
    · subst hEq
      rw [support_mapDomain_of_injective (hemb_inj p), Finset.image_image, Finset.image_image]
      constructor
      · ext r
        simp only [Finset.mem_image, Function.comp_apply, mem_support_permFinsupp, Prod.exists,
          embOf]
        constructor
        · rintro ⟨a, _, _, rfl⟩; exact Finset.orderEmbOfFin_mem p.1.1 p.2.1 a
        · intro hr
          have hmem : r ∈ Set.range (p.1.1.orderEmbOfFin p.2.1) := by
            rw [Finset.range_orderEmbOfFin]; exact hr
          rcases hmem with ⟨a, rfl⟩
          exact ⟨a, σ a, rfl, rfl⟩
      · ext c
        simp only [Finset.mem_image, Function.comp_apply, mem_support_permFinsupp, Prod.exists,
          embOf]
        constructor
        · rintro ⟨_, b, _, rfl⟩; exact Finset.orderEmbOfFin_mem p.1.2 p.2.2 b
        · intro hc
          have hmem : c ∈ Set.range (p.1.2.orderEmbOfFin p.2.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hc
          rcases hmem with ⟨b, rfl⟩
          exact ⟨σ.symm b, b, by simp, rfl⟩
    · simp at hσ
  have hsub_acc : ∀ (p : RectPair) (σ : Equiv.Perm (Fin k)),
      IsAccRect (Finsupp.mapDomain (embOf p) (permFinsupp σ)) := by
    intro p σ
    constructor
    · intro x
      by_cases hr : x ∈ Set.range (embOf p)
      · rcases hr with ⟨q, rfl⟩
        rw [Finsupp.mapDomain_apply_of_injective (hemb_inj p), permFinsupp_apply]
        split_ifs <;> omega
      · rw [Finsupp.mapDomain_of_notMem_range _ x hr]; omega
    · intro x₁ hx₁ x₂ hx₂ hne
      rw [support_mapDomain_of_injective (hemb_inj p), Finset.mem_image] at hx₁ hx₂
      rcases hx₁ with ⟨q₁, hq₁, rfl⟩
      rcases hx₂ with ⟨q₂, hq₂, rfl⟩
      have h1 := (mem_support_permFinsupp σ q₁).mp hq₁
      have h2 := (mem_support_permFinsupp σ q₂).mp hq₂
      have hne1 : q₁.1 ≠ q₂.1 := fun h =>
        hne (congrArg (embOf p) (Prod.ext h (h1.trans (h ▸ h2.symm))))
      exact ⟨fun h => hne1 ((p.1.1.orderEmbOfFin p.2.1).injective h),
        fun h => hne1 (σ.injective (h1.symm.trans (((p.1.2.orderEmbOfFin p.2.2).injective h).trans h2)))⟩
  have hrecon : h = h_unacc + ∑ p : RectPair, MvPolynomial.rename (embOf p) (h_sub p) := by
    ext μ
    rw [coeff_add']
    by_cases hacc : IsAccRect μ
    · have hunacc_c : h_unacc.coeff μ = 0 := by
        simp only [h_unacc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun ν hν => ite_neg fun hEq => ?_
        exact (Finset.mem_filter.mp hν).2 (hEq ▸ hacc)
      rw [hunacc_c, zero_add, MvPolynomial.coeff_sum]
      by_cases hmem : μ ∈ h.support
      · have hdeg : μ.degree = k :=
          (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hmem))
        obtain ⟨_, hrow, hcol⟩ := hacc_card μ hacc
        rw [hdeg] at hrow hcol
        let p₀ : RectPair := ⟨(μ.support.image Prod.fst, μ.support.image Prod.snd), hrow, hcol⟩
        -- Pull μ back to a permutation `σ₀ : Equiv.Perm (Fin k)` on `p₀`
        have hex : ∀ a : Fin k, ∃ b : Fin k, embOf p₀ (a, b) ∈ μ.support := by
          intro a
          have hr : p₀.1.1.orderEmbOfFin p₀.2.1 a ∈ μ.support.image Prod.fst :=
            Finset.orderEmbOfFin_mem p₀.1.1 p₀.2.1 a
          rcases Finset.mem_image.mp hr with ⟨x, hx, hx1⟩
          have hc : x.2 ∈ p₀.1.2 := Finset.mem_image.mpr ⟨x, hx, rfl⟩
          have hrange : x.2 ∈ Set.range (p₀.1.2.orderEmbOfFin p₀.2.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hc
          rcases hrange with ⟨b, hb⟩
          refine ⟨b, ?_⟩
          have : embOf p₀ (a, b) = x := Prod.ext hx1.symm hb
          rwa [this]
        choose g hg using hex
        have hg_inj : Function.Injective g := by
          intro a₁ a₂ hEq
          by_contra hne
          have hpair : embOf p₀ (a₁, g a₁) ≠ embOf p₀ (a₂, g a₂) := fun h =>
            hne (congrArg Prod.fst (hemb_inj p₀ h))
          exact (hacc.2 _ (hg a₁) _ (hg a₂) hpair).2 (by simp [embOf, hEq])
        let σ₀ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        have hμ_eq : Finsupp.mapDomain (embOf p₀) (permFinsupp σ₀) = μ := by
          ext x
          by_cases hxr : x ∈ Set.range (embOf p₀)
          · rcases hxr with ⟨⟨a, b⟩, rfl⟩
            rw [Finsupp.mapDomain_apply_of_injective (hemb_inj p₀), permFinsupp_apply]
            by_cases hb : b = σ₀ a
            · rw [ite_pos hb]
              have hmem_x : embOf p₀ (a, b) ∈ μ.support := by
                have := hg a; change embOf p₀ (a, σ₀ a) ∈ μ.support at this; rwa [hb]
              have hpos : 1 ≤ μ (embOf p₀ (a, b)) :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem_x)
              have hle := hacc.1 (embOf p₀ (a, b))
              omega
            · rw [ite_neg hb]
              symm
              by_contra hnz
              have hmem1 : embOf p₀ (a, b) ∈ μ.support := Finsupp.mem_support_iff.mpr hnz
              have hmem2 : embOf p₀ (a, σ₀ a) ∈ μ.support := hg a
              have hne : embOf p₀ (a, b) ≠ embOf p₀ (a, σ₀ a) := fun h =>
                hb (congrArg Prod.snd (hemb_inj p₀ h))
              exact (hacc.2 _ hmem1 _ hmem2 hne).1 rfl
          · rw [Finsupp.mapDomain_of_notMem_range _ x hxr]
            symm
            by_contra hnz
            have hx_mem : x ∈ μ.support := Finsupp.mem_support_iff.mpr hnz
            have h1 : x.1 ∈ Set.range (p₀.1.1.orderEmbOfFin p₀.2.1) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩
            have h2 : x.2 ∈ Set.range (p₀.1.2.orderEmbOfFin p₀.2.2) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩
            rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
            exact hxr ⟨(a, b), Prod.ext ha hb⟩
        rw [Finset.sum_eq_single p₀]
        · rw [← hμ_eq, MvPolynomial.coeff_rename_mapDomain _ (hemb_inj p₀)]
          simp only [h_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            permMono_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
          rw [Finset.sum_eq_single σ₀]
          · simp
          · intro τ _ hne; rw [ite_neg (fun h => hne (permFinsupp_injective h)), mul_zero]
          · intro habs; exact absurd (Finset.mem_univ σ₀) habs
        · intro p _ hne
          by_contra hnz
          have hp_proj := hsub_proj p μ (MvPolynomial.mem_support_iff.mpr hnz)
          exact hne (Subtype.ext (Prod.ext hp_proj.1.symm hp_proj.2.symm))
        · intro habs; exact absurd (Finset.mem_univ p₀) habs
      · have hz : h.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [hz]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [map_smul, MvPolynomial.coeff_smul, permMono_eq_monomial, MvPolynomial.rename_monomial,
          MvPolynomial.coeff_monomial, smul_eq_mul]
        by_cases hEq : Finsupp.mapDomain (embOf p) (permFinsupp σ) = μ
        · rw [hEq, hz, zero_mul]
        · rw [ite_neg hEq, mul_zero]
    · have hsum0 : (∑ p : RectPair, (MvPolynomial.rename (embOf p) (h_sub p)).coeff μ) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [map_smul, MvPolynomial.coeff_smul, permMono_eq_monomial, MvPolynomial.rename_monomial,
          MvPolynomial.coeff_monomial, smul_eq_mul]
        have hne : Finsupp.mapDomain (embOf p) (permFinsupp σ) ≠ μ := fun hEq =>
          hacc (hEq ▸ hsub_acc p σ)
        rw [ite_neg hne, mul_zero]
      have hsum0' : (∑ p : RectPair, MvPolynomial.rename (embOf p) (h_sub p)).coeff μ = 0 := by
        rw [MvPolynomial.coeff_sum]; exact hsum0
      rw [hsum0', add_zero]
      by_cases hmem : μ ∈ h.support
      · have hfilt : μ ∈ h.support.filter (fun μ => ¬ IsAccRect μ) :=
          Finset.mem_filter.mpr ⟨hmem, hacc⟩
        simp only [h_unacc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hne; rw [ite_neg hne]
        · intro habs; exact absurd hfilt habs
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        symm
        simp only [h_unacc, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun ν hν =>
          ite_neg (fun hEq => hmem (hEq ▸ (Finset.mem_filter.mp hν).1))
  refine ⟨h_unacc, h_sub, hunacc_mem, hsub_hom, hrecon, ?_⟩
  intro p q hpq f hf hf_proj
  ext γ
  rw [coeff_contract, coeff_zero']
  refine Finset.sum_eq_zero fun α hα => ?_
  have hα_deg : α.degree = k :=
    (weight_one_eq_degree α).symm.trans
      (isHomogeneous_rename (embOf q) (hsub_hom q) (MvPolynomial.mem_support_iff.mp hα))
  have hα_proj := hsub_proj q α hα
  have hf_zero : (MvPolynomial.rename (embOf p) f).coeff (α + γ) = 0 := by
    by_contra hnz
    have hαγ_deg : (α + γ).degree = k :=
      (weight_one_eq_degree (α + γ)).symm.trans (isHomogeneous_rename (embOf p) hf hnz)
    rw [finsupp_degree_add, hα_deg] at hαγ_deg
    have hγ0 : γ = 0 := by
      ext x
      by_contra hx
      have hpos : 1 ≤ γ x := Nat.pos_of_ne_zero hx
      have hle := Finset.single_le_sum (f := fun y => γ y) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hx)
      change γ x ≤ γ.degree at hle
      omega
    rw [hγ0, add_zero] at hnz
    by_cases hdom : ∃ δ : (Fin k × Fin k) →₀ ℕ, Finsupp.mapDomain (embOf p) δ = α
    · rcases hdom with ⟨δ, rfl⟩
      rw [MvPolynomial.coeff_rename_mapDomain _ (hemb_inj p)] at hnz
      have hδ_proj := hf_proj δ (MvPolynomial.mem_support_iff.mpr hnz)
      have hrow_eq : (Finsupp.mapDomain (embOf p) δ).support.image Prod.fst = p.1.1 := by
        rw [support_mapDomain_of_injective (hemb_inj p), Finset.image_image]
        ext r
        simp only [Finset.mem_image, Function.comp_apply, embOf]
        constructor
        · rintro ⟨x, _, rfl⟩; exact Finset.orderEmbOfFin_mem p.1.1 p.2.1 x.1
        · intro hr
          have hrange : r ∈ Set.range (p.1.1.orderEmbOfFin p.2.1) := by
            rw [Finset.range_orderEmbOfFin]; exact hr
          rcases hrange with ⟨a, rfl⟩
          have ha : a ∈ δ.support.image Prod.fst := by rw [hδ_proj.1]; exact Finset.mem_univ a
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
      have hcol_eq : (Finsupp.mapDomain (embOf p) δ).support.image Prod.snd = p.1.2 := by
        rw [support_mapDomain_of_injective (hemb_inj p), Finset.image_image]
        ext c
        simp only [Finset.mem_image, Function.comp_apply, embOf]
        constructor
        · rintro ⟨x, _, rfl⟩; exact Finset.orderEmbOfFin_mem p.1.2 p.2.2 x.2
        · intro hc
          have hrange : c ∈ Set.range (p.1.2.orderEmbOfFin p.2.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hc
          rcases hrange with ⟨b, rfl⟩
          have hb : b ∈ δ.support.image Prod.snd := by rw [hδ_proj.2]; exact Finset.mem_univ b
          rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
      exact hpq (Subtype.ext (Prod.ext (hrow_eq.symm.trans hα_proj.1) (hcol_eq.symm.trans hα_proj.2)))
    · push Not at hdom
      apply hnz
      apply MvPolynomial.coeff_rename_eq_zero
      intro δ hδ
      exact absurd hδ (hdom δ)
  rw [hf_zero, mul_zero]

/-- Helper: every monomial in `detPoly F k` (resp. `permPoly F k`) covers all rows and columns. -/
private theorem detPoly_support_proj_univ (F : Type*) [Field F] {k : ℕ}
    {μ : (Fin k × Fin k) →₀ ℕ} (hμ : μ ∈ (detPoly F k).support) :
    μ.support.image Prod.fst = Finset.univ ∧ μ.support.image Prod.snd = Finset.univ := by
  by_cases hex : ∃ σ : Equiv.Perm (Fin k), permFinsupp σ = μ
  · rcases hex with ⟨σ, rfl⟩
    constructor
    · ext i; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact ⟨(i, σ i), (mem_support_permFinsupp σ (i, σ i)).mpr rfl, rfl⟩
    · ext j; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact ⟨(σ.symm j, j), (mem_support_permFinsupp σ (σ.symm j, j)).mpr (by simp), rfl⟩
  · push Not at hex
    exact absurd (coeff_detPoly_eq_zero_of_not_perm F hex) (MvPolynomial.mem_support_iff.mp hμ)

/-- Helper: every monomial in `permPoly F k` covers all rows and columns. -/
private theorem permPoly_support_proj_univ (F : Type*) [Field F] {k : ℕ}
    {μ : (Fin k × Fin k) →₀ ℕ} (hμ : μ ∈ (permPoly F k).support) :
    μ.support.image Prod.fst = Finset.univ ∧ μ.support.image Prod.snd = Finset.univ := by
  by_cases hex : ∃ σ : Equiv.Perm (Fin k), permFinsupp σ = μ
  · rcases hex with ⟨σ, rfl⟩
    constructor
    · ext i; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact ⟨(i, σ i), (mem_support_permFinsupp σ (i, σ i)).mpr rfl, rfl⟩
    · ext j; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      exact ⟨(σ.symm j, j), (mem_support_permFinsupp σ (σ.symm j, j)).mpr (by simp), rfl⟩
  · push Not at hex
    exact absurd (coeff_permPoly_eq_zero_of_not_perm F hex) (MvPolynomial.mem_support_iff.mp hμ)

/-- **Repaired Corollary 2.11 (Determinant, `[SH12-E3]`, arbitrary `[Field F]`):**
For every `k ≤ n` and homogeneous degree-`k` polynomial `h`,
`h ∈ apolarIdeal (detPoly F n) ↔ h ∈ idealPDUD F n`. -/
theorem cor2_11_det (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n)
    {h : MvPolynomial (Fin n × Fin n) F} (hh : h.IsHomogeneous k) :
    h ∈ apolarIdeal (detPoly F n) ↔ h ∈ idealPDUD F n := by
  constructor
  · intro hann
    obtain ⟨h_unacc, h_sub, hunacc, hsub_hom, hrecon, horth⟩ := rect_support_decomp F hh
    rw [hrecon]
    refine (idealPDUD F n).add_mem (Ideal.span_mono Set.subset_union_right hunacc) ?_
    refine Ideal.sum_mem _ fun p _ => ?_
    let emb : Fin k × Fin k → Fin n × Fin n :=
      fun q => (p.1.1.orderEmbOfFin p.2.1 q.1, p.1.2.orderEmbOfFin p.2.2 q.2)
    have hemb : Function.Injective emb := fun q₁ q₂ hEq =>
      Prod.ext ((p.1.1.orderEmbOfFin p.2.1).injective (congrArg Prod.fst hEq))
        ((p.1.2.orderEmbOfFin p.2.2).injective (congrArg Prod.snd hEq))
    -- `h` annihilates `detMinor F p.2.1 p.2.2` by Lemma 1.3 + Remark 1.4
    have hh_minor : contract h (detMinor F p.2.1 p.2.2) = 0 := by
      have hmem : detMinor F p.2.1 p.2.2 ∈ contractSpace F (n - k) (detPoly F n) := by
        rw [contractSpace_detPoly_eq_minorSpace F (Nat.sub_le n k), Nat.sub_sub_self hk]
        exact Submodule.subset_span ⟨p, rfl⟩
      rcases mem_contractSpace_iff.mp hmem with ⟨g, _, hg⟩
      rw [← hg, ← contract_mul, mul_comm, contract_mul, mem_apolarIdeal.mp hann, contract_zero_right]
    -- `h_unacc` also annihilates `detMinor F p.2.1 p.2.2`
    have hu_minor : contract h_unacc (detMinor F p.2.1 p.2.2) = 0 :=
      lem2_9_idealPDUD_contract_minorSpace F hk
        (Ideal.span_mono Set.subset_union_right hunacc) (Submodule.subset_span ⟨p, rfl⟩)
    -- Only the `p`-summand survives contraction against `detMinor F p.2.1 p.2.2`
    have hp_minor : contract (MvPolynomial.rename emb (h_sub p)) (detMinor F p.2.1 p.2.2) = 0 := by
      rw [hrecon, contract_add_left, hu_minor, zero_add, contract_sum_left] at hh_minor
      rw [Finset.sum_eq_single p] at hh_minor
      · exact hh_minor
      · intro q _ hqp
        exact horth p q hqp.symm (detPoly F k) (detPoly_isHomogeneous F k)
          (fun _ hμ => detPoly_support_proj_univ F hμ)
      · intro habs; exact absurd (Finset.mem_univ p) habs
    have hsub_ann : h_sub p ∈ apolarIdeal (detPoly F k) := by
      rw [mem_apolarIdeal]
      have hren : MvPolynomial.rename emb (contract (h_sub p) (detPoly F k)) = 0 := by
        rw [← contract_rename_inj hemb]
        exact hp_minor
      exact MvPolynomial.rename_injective emb hemb (hren.trans (map_zero _).symm)
    have hsub_mem : h_sub p ∈ idealPDUD F k := (prop2_10_det F (hsub_hom p)).mp hsub_ann
    exact rename_mem_idealPDUDRect_of_mem_idealPDUD F
      (p.1.1.orderEmbOfFin p.2.1) (p.1.2.orderEmbOfFin p.2.2) hsub_mem
  · exact fun hmem => idealPDUD_le_apolarIdeal_detPoly F n hmem

/-- **Repaired Corollary 2.11 (Permanent Dual, `[SH12-E3]`, arbitrary `[Field F]`):**
For every `k ≤ n` and homogeneous degree-`k` polynomial `h`,
`h ∈ apolarIdeal (permPoly F n) ↔ h ∈ idealMDUD F n`. -/
theorem cor2_11_perm (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n)
    {h : MvPolynomial (Fin n × Fin n) F} (hh : h.IsHomogeneous k) :
    h ∈ apolarIdeal (permPoly F n) ↔ h ∈ idealMDUD F n := by
  constructor
  · intro hann
    obtain ⟨h_unacc, h_sub, hunacc, hsub_hom, hrecon, horth⟩ := rect_support_decomp F hh
    rw [hrecon]
    refine (idealMDUD F n).add_mem (Ideal.span_mono Set.subset_union_right hunacc) ?_
    refine Ideal.sum_mem _ fun p _ => ?_
    let emb : Fin k × Fin k → Fin n × Fin n :=
      fun q => (p.1.1.orderEmbOfFin p.2.1 q.1, p.1.2.orderEmbOfFin p.2.2 q.2)
    have hemb : Function.Injective emb := fun q₁ q₂ hEq =>
      Prod.ext ((p.1.1.orderEmbOfFin p.2.1).injective (congrArg Prod.fst hEq))
        ((p.1.2.orderEmbOfFin p.2.2).injective (congrArg Prod.snd hEq))
    have hh_minor : contract h (permMinor F p.2.1 p.2.2) = 0 := by
      have hmem : permMinor F p.2.1 p.2.2 ∈ contractSpace F (n - k) (permPoly F n) := by
        rw [contractSpace_permPoly_eq_permMinorSpace F (Nat.sub_le n k), Nat.sub_sub_self hk]
        exact Submodule.subset_span ⟨p, rfl⟩
      rcases mem_contractSpace_iff.mp hmem with ⟨g, _, hg⟩
      rw [← hg, ← contract_mul, mul_comm, contract_mul, mem_apolarIdeal.mp hann, contract_zero_right]
    have hu_minor : contract h_unacc (permMinor F p.2.1 p.2.2) = 0 :=
      lem2_9_idealMDUD_contract_permMinorSpace F hk
        (Ideal.span_mono Set.subset_union_right hunacc) (Submodule.subset_span ⟨p, rfl⟩)
    have hp_minor : contract (MvPolynomial.rename emb (h_sub p)) (permMinor F p.2.1 p.2.2) = 0 := by
      rw [hrecon, contract_add_left, hu_minor, zero_add, contract_sum_left] at hh_minor
      rw [Finset.sum_eq_single p] at hh_minor
      · exact hh_minor
      · intro q _ hqp
        exact horth p q hqp.symm (permPoly F k) (Shafiei12ApolarIdealCore.permPoly_isHomogeneous F k)
          (fun _ hμ => permPoly_support_proj_univ F hμ)
      · intro habs; exact absurd (Finset.mem_univ p) habs
    have hsub_ann : h_sub p ∈ apolarIdeal (permPoly F k) := by
      rw [mem_apolarIdeal]
      have hren : MvPolynomial.rename emb (contract (h_sub p) (permPoly F k)) = 0 := by
        rw [← contract_rename_inj hemb]
        exact hp_minor
      exact MvPolynomial.rename_injective emb hemb (hren.trans (map_zero _).symm)
    have hsub_mem : h_sub p ∈ idealMDUD F k := (prop2_10_perm F (hsub_hom p)).mp hsub_ann
    exact rename_mem_idealMDUDRect_of_mem_idealMDUD F
      (p.1.1.orderEmbOfFin p.2.1) (p.1.2.orderEmbOfFin p.2.2) hsub_mem
  · exact fun hmem => idealMDUD_le_apolarIdeal_permPoly F n hmem

/-- **Homogeneous Ideal-to-Span Projection (`mem_span_of_mem_ideal_span_homogeneous`):**
If every generator `g ∈ S` is homogeneous of degree `d`, then for any polynomial `r`,
`homogeneousComponent d (r * g) = r.coeff 0 • g`; consequently, every homogeneous degree-`d`
element of `Ideal.span S` already lies in the `F`-linear span `Submodule.span F S`. -/
theorem mem_span_of_mem_ideal_span_homogeneous {σ F : Type*} [Field F] {d : ℕ}
    {S : Set (MvPolynomial σ F)} (hS : ∀ g ∈ S, g.IsHomogeneous d)
    {h : MvPolynomial σ F} (hh : h.IsHomogeneous d) (hmem : h ∈ Ideal.span S) :
    h ∈ Submodule.span F S := by
  classical
  have hmul_comp : ∀ (r g : MvPolynomial σ F), g.IsHomogeneous d →
      MvPolynomial.homogeneousComponent d (r * g) = r.coeff 0 • g := by
    intro r g hg
    ext μ
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hdeg : μ.degree = d
    · rw [ite_pos hdeg, MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (0, μ)]
      · intro p hp hne
        have hsum : p.1 + p.2 = μ := Finset.mem_antidiagonal.mp hp
        by_cases hg0 : g.coeff p.2 = 0
        · rw [hg0, mul_zero]
        · exfalso
          have hp2 : p.2.degree = d := (weight_one_eq_degree p.2).symm.trans (hg hg0)
          have hadd := congrArg Finsupp.degree hsum
          rw [finsupp_degree_add, hp2, hdeg] at hadd
          have hp1 : p.1 = 0 := by
            ext x
            by_contra hx
            have hpos : 1 ≤ p.1 x := Nat.pos_of_ne_zero hx
            have hle := Finset.single_le_sum (f := fun y => p.1 y) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hx)
            change p.1 x ≤ p.1.degree at hle
            omega
          rw [hp1, zero_add] at hsum
          exact hne (Prod.ext hp1 hsum)
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add μ)) hnot
    · rw [ite_neg hdeg]
      symm
      refine mul_eq_zero_of_right _ ?_
      by_contra hne
      exact hdeg ((weight_one_eq_degree μ).symm.trans (hg hne))
  have hgen : ∀ p ∈ Ideal.span S, MvPolynomial.homogeneousComponent d p ∈ Submodule.span F S := by
    intro p hp
    rw [Ideal.span, Submodule.mem_span_set] at hp
    rcases hp with ⟨c, hc_supp, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun g hg => ?_
    have hgS : g ∈ S := hc_supp hg
    rw [smul_eq_mul, hmul_comp (c g) g (hS g hgS)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hgS)
  have hself : MvPolynomial.homogeneousComponent d h = h :=
    MvPolynomial.homogeneousComponent_eq_self hh
  rw [← hself]
  exact hgen h hmem

/-- **Theorem 2.12 (Shafiei 2015, arbitrary `[Field F]`):**
The apolar ideal `Ann(det_n)` of the determinant of a generic `n × n` matrix equals `(P_D + U_D)`
and is generated in degree `2` over every `[Field F]` (including characteristic `2`). -/
theorem thm2_12_apolarIdeal_detPoly (F : Type*) [Field F] (n : ℕ) :
    apolarIdeal (detPoly F n) = idealPDUD F n := by
  refine apolarIdeal_eq_of_homogeneous (detPoly_isHomogeneous F n) (idealPDUD F n)
    (idealPDUD_le_apolarIdeal_detPoly F n) fun k h hh hann => ?_
  by_cases hk : k ≤ n
  · exact (cor2_11_det F hk hh).mp hann
  · exact Ideal.span_mono Set.subset_union_right (mem_idealUD_of_isHomogeneous_gt F (by omega) hh)

/-- **Theorem 2.13 (Shafiei 2015, arbitrary `[Field F]`):**
The apolar ideal `Ann(perm_n)` of the permanent of a generic `n × n` matrix equals `(M_D + U_D)`
and is generated in degree `2` over every `[Field F]` (including characteristic `2`). -/
theorem thm2_13_apolarIdeal_permPoly (F : Type*) [Field F] (n : ℕ) :
    apolarIdeal (permPoly F n) = idealMDUD F n := by
  refine apolarIdeal_eq_of_homogeneous (Shafiei12ApolarIdealCore.permPoly_isHomogeneous F n)
    (idealMDUD F n)
    (idealMDUD_le_apolarIdeal_permPoly F n) fun k h hh hann => ?_
  by_cases hk : k ≤ n
  · exact (cor2_11_perm F hk hh).mp hann
  · exact Ideal.span_mono Set.subset_union_right (mem_idealUD_of_isHomogeneous_gt F (by omega) hh)

/-- **Lemma 2.7 (Characteristic-Free Degree-2 Annihilator):**
For every `[Field F]` and `n`, a homogeneous degree-2 polynomial `h` annihilates `detPoly F n`
iff `h ∈ spacePD F n ⊔ spaceUD F n`. -/
theorem lem2_7_det_deg2 (F : Type*) [Field F] (n : ℕ)
    {h : MvPolynomial (Fin n × Fin n) F} (hh : h.IsHomogeneous 2) :
    h ∈ apolarIdeal (detPoly F n) ↔ h ∈ spacePD F n ⊔ spaceUD F n := by
  have hXhom : ∀ p q : Fin n × Fin n,
      (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin n × Fin n) F).IsHomogeneous 2 :=
    fun p q => by simpa using (MvPolynomial.isHomogeneous_X F p).mul (MvPolynomial.isHomogeneous_X F q)
  have hS : ∀ g ∈ perm2x2GenSet F n ∪ unacceptableGenSet F n, g.IsHomogeneous 2 := by
    rintro g (⟨i, k, j, l, _, _, rfl⟩ | ⟨p, q, _, rfl⟩)
    · exact (hXhom (i, j) (k, l)).add (hXhom (i, l) (k, j))
    · exact hXhom p q
  rw [thm2_12_apolarIdeal_detPoly, spacePD, spaceUD, ← Submodule.span_union]
  constructor
  · exact mem_span_of_mem_ideal_span_homogeneous hS hh
  · intro hmem
    have hle : Submodule.span F (perm2x2GenSet F n ∪ unacceptableGenSet F n) ≤
        (idealPDUD F n).restrictScalars F := by
      rw [Submodule.span_le]
      exact fun g hg => Ideal.subset_span hg
    exact hle hmem

/-! ## Section 4: Rectangular `m × n` Matrix Minors (`Corollary 2.14` & Dual) -/

/-- Subsets `J ⊆ Fin n` of cardinality `m`, indexing all `m × m` maximal minors of an `m × n`
matrix. -/
abbrev ColSubset (m n : ℕ) : Type := { J : Finset (Fin n) // J.card = m }

/-- The maximal `m × m` determinant minor on columns `J` (`|J| = m`) of a generic `m × n` matrix. -/
noncomputable def rectDetMinor (R : Type*) [CommRing R] {m n : ℕ}
    {J : Finset (Fin n)} (hJ : J.card = m) : MvPolynomial (Fin m × Fin n) R :=
  MvPolynomial.rename (fun p : Fin m × Fin m => (p.1, J.orderEmbOfFin hJ p.2)) (detPoly R m)

/-- The maximal `m × m` permanent minor on columns `J` (`|J| = m`) of a generic `m × n` matrix. -/
noncomputable def rectPermMinor (R : Type*) [CommRing R] {m n : ℕ}
    {J : Finset (Fin n)} (hJ : J.card = m) : MvPolynomial (Fin m × Fin n) R :=
  MvPolynomial.rename (fun p : Fin m × Fin m => (p.1, J.orderEmbOfFin hJ p.2)) (permPoly R m)

/-- Helper: every `g ∈ idealPDUDRect R m n` annihilates `rectDetMinor R hJ`. -/
theorem idealPDUDRect_le_apolarIdeal_rectDetMinor (R : Type*) [CommRing R] {m n : ℕ}
    {J : Finset (Fin n)} (hJ : J.card = m) :
    idealPDUDRect R m n ≤ apolarIdeal (rectDetMinor R hJ) := by
  let emb : Fin m × Fin m → Fin m × Fin n := fun p => (p.1, J.orderEmbOfFin hJ p.2)
  have hemb : Function.Injective emb := fun p q h => by
    dsimp only [emb] at h
    exact Prod.ext (Prod.mk.inj h).1 ((J.orderEmbOfFin hJ).injective (Prod.mk.inj h).2)
  rw [idealPDUDRect, Ideal.span_le]
  rintro g (⟨i, k, j, l, hik, hjl, rfl⟩ | ⟨p, q, hpq, rfl⟩)
  · rw [SetLike.mem_coe, mem_apolarIdeal, rectDetMinor]
    by_cases hj : j ∈ J
    · by_cases hl : l ∈ J
      · rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hj : j ∈ Set.range _) with ⟨j', rfl⟩
        rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hl : l ∈ Set.range _) with ⟨l', rfl⟩
        have hEq : perm2x2 R i k (J.orderEmbOfFin hJ j') (J.orderEmbOfFin hJ l') =
            MvPolynomial.rename emb (perm2x2 R i k j' l') := by
          simp [perm2x2, emb]
        rw [hEq, contract_rename_inj hemb,
          perm2x2_contract_detPoly R (ne_of_lt hik) (fun h => ne_of_lt hjl (congrArg _ h)),
          map_zero]
      · -- `l ∉ J`, so every term of `perm2x2` contains a variable outside `Set.range emb`
        ext γ
        rw [perm2x2, contract_add_left, coeff_add', coeff_zero']
        have hzero : ∀ u v : Fin m × Fin n, u.2 ∉ J →
            (contract (MvPolynomial.X u * MvPolynomial.X v)
              (MvPolynomial.rename emb (detPoly R m))).coeff γ = 0 := by
          intro u v hu
          have hX : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin m × Fin n) R) =
              MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
            simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
          rw [hX, coeff_contract_monomial, one_mul]
          apply MvPolynomial.coeff_rename_eq_zero
          intro δ hδ
          exfalso
          have hpos : 0 < (Finsupp.mapDomain emb δ) u := by
            rw [hδ, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
          have hnr : u ∉ Set.range emb := by
            rintro ⟨q, hq⟩
            exact hu ((congrArg Prod.snd hq) ▸ Finset.orderEmbOfFin_mem J hJ q.2)
          rw [Finsupp.mapDomain_of_notMem_range δ u hnr] at hpos
          omega
        rw [mul_comm (MvPolynomial.X (i, j)), hzero (k, l) (i, j) hl,
          hzero (i, l) (k, j) hl, add_zero]
    · ext γ
      rw [perm2x2, contract_add_left, coeff_add', coeff_zero']
      have hzero : ∀ u v : Fin m × Fin n, u.2 ∉ J →
          (contract (MvPolynomial.X u * MvPolynomial.X v)
            (MvPolynomial.rename emb (detPoly R m))).coeff γ = 0 := by
        intro u v hu
        have hX : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin m × Fin n) R) =
            MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
          simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        rw [hX, coeff_contract_monomial, one_mul]
        apply MvPolynomial.coeff_rename_eq_zero
        intro δ hδ
        exfalso
        have hpos : 0 < (Finsupp.mapDomain emb δ) u := by
          rw [hδ, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        have hnr : u ∉ Set.range emb := by
          rintro ⟨q, hq⟩
          exact hu ((congrArg Prod.snd hq) ▸ Finset.orderEmbOfFin_mem J hJ q.2)
        rw [Finsupp.mapDomain_of_notMem_range δ u hnr] at hpos
        omega
      rw [hzero (i, j) (k, l) hj, mul_comm (MvPolynomial.X (i, l)), hzero (k, j) (i, l) hj,
        add_zero]
  · rw [SetLike.mem_coe, mem_apolarIdeal, rectDetMinor]
    by_cases hp : p.2 ∈ J
    · by_cases hq : q.2 ∈ J
      · rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hp : p.2 ∈ Set.range _) with ⟨p2, hp2⟩
        rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hq : q.2 ∈ Set.range _) with ⟨q2, hq2⟩
        have hEq : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin m × Fin n) R) =
            MvPolynomial.rename emb (MvPolynomial.X (p.1, p2) * MvPolynomial.X (q.1, q2)) := by
          simp [emb, hp2, hq2]
        have hrc : p.1 = q.1 ∨ p2 = q2 := by
          rcases hpq with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ((J.orderEmbOfFin hJ).injective (hp2.trans (h2.trans hq2.symm)))
        rw [hEq, contract_rename_inj hemb,
          mem_apolarIdeal.mp (idealUD_le_apolarIdeal_detPoly R m
            (Ideal.subset_span ⟨(p.1, p2), (q.1, q2), hrc, rfl⟩)), map_zero]
      · ext γ
        have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin m × Fin n) R) =
            MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
          simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        rw [hX, coeff_contract_monomial, one_mul, coeff_zero']
        apply MvPolynomial.coeff_rename_eq_zero
        intro δ hδ; exfalso
        have hpos : 0 < (Finsupp.mapDomain emb δ) q := by
          rw [hδ, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        have hnr : q ∉ Set.range emb := by
          rintro ⟨x, hx⟩; exact hq ((congrArg Prod.snd hx) ▸ Finset.orderEmbOfFin_mem J hJ x.2)
        rw [Finsupp.mapDomain_of_notMem_range δ q hnr] at hpos; omega
    · ext γ
      have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin m × Fin n) R) =
          MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, coeff_contract_monomial, one_mul, coeff_zero']
      apply MvPolynomial.coeff_rename_eq_zero
      intro δ hδ; exfalso
      have hpos : 0 < (Finsupp.mapDomain emb δ) p := by
        rw [hδ, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      have hnr : p ∉ Set.range emb := by
        rintro ⟨x, hx⟩; exact hp ((congrArg Prod.snd hx) ▸ Finset.orderEmbOfFin_mem J hJ x.2)
      rw [Finsupp.mapDomain_of_notMem_range δ p hnr] at hpos; omega

/-- Helper: every `g ∈ idealMDUDRect R m n` annihilates `rectPermMinor R hJ`. -/
theorem idealMDUDRect_le_apolarIdeal_rectPermMinor (R : Type*) [CommRing R] {m n : ℕ}
    {J : Finset (Fin n)} (hJ : J.card = m) :
    idealMDUDRect R m n ≤ apolarIdeal (rectPermMinor R hJ) := by
  let emb : Fin m × Fin m → Fin m × Fin n := fun p => (p.1, J.orderEmbOfFin hJ p.2)
  have hemb : Function.Injective emb := fun p q h => by
    dsimp only [emb] at h
    exact Prod.ext (Prod.mk.inj h).1 ((J.orderEmbOfFin hJ).injective (Prod.mk.inj h).2)
  have hzero_out : ∀ (u v : Fin m × Fin n) (γ : (Fin m × Fin n) →₀ ℕ), u.2 ∉ J →
      (contract (MvPolynomial.X u * MvPolynomial.X v)
        (MvPolynomial.rename emb (permPoly R m))).coeff γ = 0 := by
    intro u v γ hu
    have hX : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin m × Fin n) R) =
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [hX, coeff_contract_monomial, one_mul]
    apply MvPolynomial.coeff_rename_eq_zero
    intro δ hδ; exfalso
    have hpos : 0 < (Finsupp.mapDomain emb δ) u := by
      rw [hδ, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hnr : u ∉ Set.range emb := by
      rintro ⟨x, hx⟩; exact hu ((congrArg Prod.snd hx) ▸ Finset.orderEmbOfFin_mem J hJ x.2)
    rw [Finsupp.mapDomain_of_notMem_range δ u hnr] at hpos; omega
  rw [idealMDUDRect, Ideal.span_le]
  rintro g (⟨i, k, j, l, hik, hjl, rfl⟩ | ⟨p, q, hpq, rfl⟩)
  · rw [SetLike.mem_coe, mem_apolarIdeal, rectPermMinor]
    by_cases hj : j ∈ J
    · by_cases hl : l ∈ J
      · rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hj : j ∈ Set.range _) with ⟨j', rfl⟩
        rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hl : l ∈ Set.range _) with ⟨l', rfl⟩
        have hEq : det2x2 R i k (J.orderEmbOfFin hJ j') (J.orderEmbOfFin hJ l') =
            MvPolynomial.rename emb (det2x2 R i k j' l') := by
          simp [det2x2, emb]
        rw [hEq, contract_rename_inj hemb,
          det2x2_contract_permPoly R (ne_of_lt hik) (fun h => ne_of_lt hjl (congrArg _ h)),
          map_zero]
      · ext γ
        rw [det2x2, contract_sub_left, coeff_sub', coeff_zero', mul_comm (MvPolynomial.X (i, j)),
          hzero_out (k, l) (i, j) γ hl, hzero_out (i, l) (k, j) γ hl, sub_self]
    · ext γ
      rw [det2x2, contract_sub_left, coeff_sub', coeff_zero', hzero_out (i, j) (k, l) γ hj,
        mul_comm (MvPolynomial.X (i, l)), hzero_out (k, j) (i, l) γ hj, sub_self]
  · rw [SetLike.mem_coe, mem_apolarIdeal, rectPermMinor]
    by_cases hp : p.2 ∈ J
    · by_cases hq : q.2 ∈ J
      · rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hp : p.2 ∈ Set.range _) with ⟨p2, hp2⟩
        rcases (by rw [Finset.range_orderEmbOfFin J hJ]; exact hq : q.2 ∈ Set.range _) with ⟨q2, hq2⟩
        have hEq : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin m × Fin n) R) =
            MvPolynomial.rename emb (MvPolynomial.X (p.1, p2) * MvPolynomial.X (q.1, q2)) := by
          simp [emb, hp2, hq2]
        have hrc : p.1 = q.1 ∨ p2 = q2 := by
          rcases hpq with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ((J.orderEmbOfFin hJ).injective (hp2.trans (h2.trans hq2.symm)))
        rw [hEq, contract_rename_inj hemb,
          mem_apolarIdeal.mp (idealUD_le_apolarIdeal_permPoly R m
            (Ideal.subset_span ⟨(p.1, p2), (q.1, q2), hrc, rfl⟩)), map_zero]
      · ext γ; rw [coeff_zero', mul_comm]; exact hzero_out q p γ hq
    · ext γ; rw [coeff_zero']; exact hzero_out p q γ hp

/-- Helper: extending any `k`-subset `J₀ ⊆ Fin n` (`k ≤ m ≤ n`) to an `m`-subset `J ⊇ J₀`. -/
private theorem exists_superset_card {n k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {J₀ : Finset (Fin n)} (hJ₀ : J₀.card = k) :
    ∃ J : Finset (Fin n), J₀ ⊆ J ∧ J.card = m := by
  have hcompl : m - k ≤ J₀ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hJ₀]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint J₀ S := Finset.disjoint_left.mpr fun x hx hS =>
    (Finset.mem_compl.mp (hSsub hS)) hx
  refine ⟨J₀ ∪ S, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hJ₀, hScard]
  omega

/-- Helper: every homogeneous polynomial of degree `> m` on an `m × n` matrix belongs to
`idealUDRect R m n`. -/
theorem mem_idealUDRect_of_isHomogeneous_gt (R : Type*) [CommRing R] {m n k : ℕ} (hk : m < k)
    {h : MvPolynomial (Fin m × Fin n) R} (hh : h.IsHomogeneous k) :
    h ∈ idealUDRect R m n := by
  classical
  rw [MvPolynomial.as_sum h]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have hdeg : μ.degree = k :=
    (weight_one_eq_degree μ).symm.trans (hh (MvPolynomial.mem_support_iff.mp hμ))
  have hcases : (∃ p : Fin m × Fin n, 2 ≤ μ p) ∨
      (∃ p ∈ μ.support, ∃ q ∈ μ.support, p ≠ q ∧ p.1 = q.1) := by
    by_contra hnot; push Not at hnot
    have hcard : μ.support.card = k := by
      have hsum : ∑ p ∈ μ.support, μ p = ∑ _p ∈ μ.support, 1 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpos : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hle := hnot.1 p; omega
      rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum; exact hsum.symm.trans hdeg
    have hrow : (μ.support.image Prod.fst).card = k := by
      rw [← hcard]
      exact Finset.card_image_of_injOn fun p hp q hq hEq => by
        by_contra hne; exact hnot.2 p hp q hq hne hEq
    have hle : (μ.support.image Prod.fst).card ≤ m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (μ.support.image Prod.fst)
    omega
  rcases hcases with ⟨p, hp⟩ | ⟨p, hp, q, hq, hpq, hrow⟩
  · let ν : (Fin m × Fin n) →₀ ℕ := μ - Finsupp.single p 2
    have hadd : ν + (Finsupp.single p 1 + Finsupp.single p 1) = μ := by
      ext r; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hr : r = p
      · subst hr; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hr]
    have hfac : MvPolynomial.monomial μ (h.coeff μ) =
        MvPolynomial.monomial ν (h.coeff μ) * (MvPolynomial.X p * MvPolynomial.X p) := by
      have hX : (MvPolynomial.X p * MvPolynomial.X p : MvPolynomial (Fin m × Fin n) R) =
          MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single p 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
    rw [hfac]
    exact (idealUDRect R m n).mul_mem_left _ (Ideal.subset_span ⟨p, p, Or.inl rfl, rfl⟩)
  · let ν : (Fin m × Fin n) →₀ ℕ := μ - (Finsupp.single p 1 + Finsupp.single q 1)
    have hp1 : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hq1 : 1 ≤ μ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
    have hadd : ν + (Finsupp.single p 1 + Finsupp.single q 1) = μ := by
      ext r; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hrp : r = p
      · subst hrp; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq]; omega
      · by_cases hrq : r = q
        · subst hrq; rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq]; omega
    have hfac : MvPolynomial.monomial μ (h.coeff μ) =
        MvPolynomial.monomial ν (h.coeff μ) * (MvPolynomial.X p * MvPolynomial.X q) := by
      have hX : (MvPolynomial.X p * MvPolynomial.X q : MvPolynomial (Fin m × Fin n) R) =
          MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hX, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
    rw [hfac]
    exact (idealUDRect R m n).mul_mem_left _ (Ideal.subset_span ⟨p, q, Or.inl hrow, rfl⟩)

/-- **Corollary 2.14 (Shafiei 2015, Rectangular `m × n` Matrix Minors, arbitrary `[Field F]`):**
For `m ≤ n`, the apolar ideal of the space `N` of all `m × m` minors of a generic `m × n` matrix
equals `idealPDUDRect F m n`, generated in degree `2` by all `2 × 2` permanents and degree-2
unacceptable monomials. -/
theorem cor2_14_rect_det_minors (F : Type*) [Field F] {m n : ℕ} (hmn : m ≤ n) :
    (⨅ J : ColSubset m n, apolarIdeal (rectDetMinor F J.2)) = idealPDUDRect F m n := by
  classical
  apply le_antisymm
  · intro g hg
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine Ideal.sum_mem _ fun k _ => ?_
    set h := MvPolynomial.homogeneousComponent k g
    have hh : h.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k g
    have hh_ann : ∀ J : ColSubset m n, h ∈ apolarIdeal (rectDetMinor F J.2) := fun J =>
      (mem_apolarIdeal_iff_homogeneousComponent
        (isHomogeneous_rename _ (detPoly_isHomogeneous F m)) g).mp
        (Ideal.mem_iInf.mp hg J) k
    by_cases hkm : k ≤ m
    · obtain ⟨h_unacc, h_sub, hunacc, hsub_hom, hrecon, horth⟩ := rect_support_decomp F hh
      rw [hrecon]
      refine (idealPDUDRect F m n).add_mem (Ideal.span_mono Set.subset_union_right hunacc) ?_
      refine Ideal.sum_mem _ fun p _ => ?_
      -- Extend `p.1.2` (card `k`) to an `m`-subset `J_ext ⊇ p.1.2` of `Fin n`
      obtain ⟨J_ext, hJsub, hJcard⟩ := exists_superset_card hkm hmn p.2.2
      let embJ : Fin m × Fin m → Fin m × Fin n := fun q => (q.1, J_ext.orderEmbOfFin hJcard q.2)
      have hembJ : Function.Injective embJ := fun q₁ q₂ hEq => by
        dsimp only [embJ] at hEq
        exact Prod.ext (Prod.mk.inj hEq).1
          ((J_ext.orderEmbOfFin hJcard).injective (Prod.mk.inj hEq).2)
      -- Locate `p.1.2` as a `k`-subset `J' ⊆ Fin m` inside `J_ext`
      let J' : Finset (Fin m) := Finset.univ.filter (fun b : Fin m => J_ext.orderEmbOfFin hJcard b ∈ p.1.2)
      have hJ'_img : J'.image (J_ext.orderEmbOfFin hJcard) = p.1.2 := by
        ext c
        simp only [Finset.mem_image, J', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hc
          have hmem : c ∈ Set.range (J_ext.orderEmbOfFin hJcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hJsub hc
          rcases hmem with ⟨b, rfl⟩
          exact ⟨b, hc, rfl⟩
      have hJ'_card : J'.card = k := by
        rw [← p.2.2, ← hJ'_img, Finset.card_image_of_injective _ (J_ext.orderEmbOfFin hJcard).injective]
      have hord_comp : ∀ r : Fin k,
          J_ext.orderEmbOfFin hJcard (J'.orderEmbOfFin hJ'_card r) = p.1.2.orderEmbOfFin p.2.2 r := by
        have hcomp_emb : (J'.orderEmbOfFin hJ'_card).trans (J_ext.orderEmbOfFin hJcard) =
            p.1.2.orderEmbOfFin p.2.2 := by
          ext r
          have h1 := Finset.orderEmbOfFin_unique (s := p.1.2) p.2.2
            (f := (J'.orderEmbOfFin hJ'_card).trans (J_ext.orderEmbOfFin hJcard))
            (fun x => by
              rw [← hJ'_img]
              exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem J' hJ'_card x))
            (fun _ _ hlt =>
              (J_ext.orderEmbOfFin hJcard).strictMono ((J'.orderEmbOfFin hJ'_card).strictMono hlt))
          exact congrArg Fin.val (congrFun h1 r)
        intro r
        exact congrArg (fun e : Fin k ↪o Fin n => e r) hcomp_emb
      -- The `k × k` minor on `p` equals `rename embJ (detMinor F p.2.1 hJ'_card)`
      let embP : Fin k × Fin k → Fin m × Fin n :=
        fun q => (p.1.1.orderEmbOfFin p.2.1 q.1, p.1.2.orderEmbOfFin p.2.2 q.2)
      have hembP : Function.Injective embP := fun q₁ q₂ hEq =>
        Prod.ext ((p.1.1.orderEmbOfFin p.2.1).injective (congrArg Prod.fst hEq))
          ((p.1.2.orderEmbOfFin p.2.2).injective (congrArg Prod.snd hEq))
      have hminor_eq : MvPolynomial.rename embP (detPoly F k) =
          MvPolynomial.rename embJ (detMinor F p.2.1 hJ'_card) := by
        rw [detMinor, MvPolynomial.rename_rename]
        have hfn : embP = embJ ∘ (fun q : Fin k × Fin k =>
            (p.1.1.orderEmbOfFin p.2.1 q.1, J'.orderEmbOfFin hJ'_card q.2)) := by
          funext q; simp [embP, embJ, hord_comp]
        rw [hfn]
      -- Since `detMinor F p.2.1 hJ'_card ∈ contractSpace F (m - k) (detPoly F m)`,
      -- `rename embP (detPoly F k)` is a contraction of `rectDetMinor F hJcard`!
      have hmem_cs : detMinor F p.2.1 hJ'_card ∈ contractSpace F (m - k) (detPoly F m) := by
        rw [contractSpace_detPoly_eq_minorSpace F (Nat.sub_le m k), Nat.sub_sub_self hkm]
        exact Submodule.subset_span ⟨⟨(p.1.1, J'), p.2.1, hJ'_card⟩, rfl⟩
      rcases mem_contractSpace_iff.mp hmem_cs with ⟨q0, _, hq0⟩
      have hh_minor : contract h (MvPolynomial.rename embP (detPoly F k)) = 0 := by
        rw [hminor_eq, ← hq0, ← contract_rename_inj hembJ, ← contract_mul, mul_comm, contract_mul]
        have hJann : contract h (rectDetMinor F hJcard) = 0 :=
          mem_apolarIdeal.mp (hh_ann ⟨J_ext, hJcard⟩)
        rw [rectDetMinor] at hJann
        rw [hJann, contract_zero_right]
      have hu_minor : contract h_unacc (MvPolynomial.rename embP (detPoly F k)) = 0 := by
        rw [hminor_eq, ← hq0, ← contract_rename_inj hembJ, ← contract_mul, mul_comm, contract_mul]
        have huann : contract h_unacc (rectDetMinor F hJcard) = 0 :=
          mem_apolarIdeal.mp (idealPDUDRect_le_apolarIdeal_rectDetMinor F hJcard
            (Ideal.span_mono Set.subset_union_right hunacc))
        rw [rectDetMinor] at huann
        rw [huann, contract_zero_right]
      have hp_minor : contract (MvPolynomial.rename embP (h_sub p))
          (MvPolynomial.rename embP (detPoly F k)) = 0 := by
        rw [hrecon, contract_add_left, hu_minor, zero_add, contract_sum_left] at hh_minor
        rw [Finset.sum_eq_single p] at hh_minor
        · exact hh_minor
        · intro q _ hqp
          exact horth p q hqp.symm (detPoly F k) (detPoly_isHomogeneous F k)
            (fun _ hμ => detPoly_support_proj_univ F hμ)
        · intro habs; exact absurd (Finset.mem_univ p) habs
      have hsub_ann : h_sub p ∈ apolarIdeal (detPoly F k) := by
        rw [mem_apolarIdeal]
        rw [contract_rename_inj hembP] at hp_minor
        exact MvPolynomial.rename_injective embP hembP (hp_minor.trans (map_zero _).symm)
      have hsub_mem : h_sub p ∈ idealPDUD F k := (prop2_10_det F (hsub_hom p)).mp hsub_ann
      exact rename_mem_idealPDUDRect_of_mem_idealPDUD F
        (p.1.1.orderEmbOfFin p.2.1) (p.1.2.orderEmbOfFin p.2.2) hsub_mem
    · exact Ideal.span_mono Set.subset_union_right
        (mem_idealUDRect_of_isHomogeneous_gt F (by omega) hh)
  · refine le_iInf fun J => idealPDUDRect_le_apolarIdeal_rectDetMinor F J.2

/-- **Corollary 2.14 (Permanent Dual, arbitrary `[Field F]`):**
For `m ≤ n`, the apolar ideal of the space of all `m × m` permanents of a generic `m × n` matrix
equals `idealMDUDRect F m n`, generated in degree `2` by all `2 × 2` minors and degree-2
unacceptable monomials. -/
theorem cor2_14_rect_perm_minors (F : Type*) [Field F] {m n : ℕ} (hmn : m ≤ n) :
    (⨅ J : ColSubset m n, apolarIdeal (rectPermMinor F J.2)) = idealMDUDRect F m n := by
  classical
  apply le_antisymm
  · intro g hg
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine Ideal.sum_mem _ fun k _ => ?_
    set h := MvPolynomial.homogeneousComponent k g
    have hh : h.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k g
    have hh_ann : ∀ J : ColSubset m n, h ∈ apolarIdeal (rectPermMinor F J.2) := fun J =>
      (mem_apolarIdeal_iff_homogeneousComponent
        (isHomogeneous_rename _ (Shafiei12ApolarIdealCore.permPoly_isHomogeneous F m)) g).mp
        (Ideal.mem_iInf.mp hg J) k
    by_cases hkm : k ≤ m
    · obtain ⟨h_unacc, h_sub, hunacc, hsub_hom, hrecon, horth⟩ := rect_support_decomp F hh
      rw [hrecon]
      refine (idealMDUDRect F m n).add_mem (Ideal.span_mono Set.subset_union_right hunacc) ?_
      refine Ideal.sum_mem _ fun p _ => ?_
      obtain ⟨J_ext, hJsub, hJcard⟩ := exists_superset_card hkm hmn p.2.2
      let embJ : Fin m × Fin m → Fin m × Fin n := fun q => (q.1, J_ext.orderEmbOfFin hJcard q.2)
      have hembJ : Function.Injective embJ := fun q₁ q₂ hEq => by
        dsimp only [embJ] at hEq
        exact Prod.ext (Prod.mk.inj hEq).1
          ((J_ext.orderEmbOfFin hJcard).injective (Prod.mk.inj hEq).2)
      let J' : Finset (Fin m) :=
        Finset.univ.filter (fun b : Fin m => J_ext.orderEmbOfFin hJcard b ∈ p.1.2)
      have hJ'_img : J'.image (J_ext.orderEmbOfFin hJcard) = p.1.2 := by
        ext c
        simp only [Finset.mem_image, J', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hc
          have hmem : c ∈ Set.range (J_ext.orderEmbOfFin hJcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hJsub hc
          rcases hmem with ⟨b, rfl⟩
          exact ⟨b, hc, rfl⟩
      have hJ'_card : J'.card = k := by
        rw [← p.2.2, ← hJ'_img,
          Finset.card_image_of_injective _ (J_ext.orderEmbOfFin hJcard).injective]
      have hord_comp : ∀ r : Fin k,
          J_ext.orderEmbOfFin hJcard (J'.orderEmbOfFin hJ'_card r) = p.1.2.orderEmbOfFin p.2.2 r := by
        have hcomp_emb : (J'.orderEmbOfFin hJ'_card).trans (J_ext.orderEmbOfFin hJcard) =
            p.1.2.orderEmbOfFin p.2.2 := by
          ext r
          have h1 := Finset.orderEmbOfFin_unique (s := p.1.2) p.2.2
            (f := (J'.orderEmbOfFin hJ'_card).trans (J_ext.orderEmbOfFin hJcard))
            (fun x => by
              rw [← hJ'_img]
              exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem J' hJ'_card x))
            (fun _ _ hlt =>
              (J_ext.orderEmbOfFin hJcard).strictMono ((J'.orderEmbOfFin hJ'_card).strictMono hlt))
          exact congrArg Fin.val (congrFun h1 r)
        intro r
        exact congrArg (fun e : Fin k ↪o Fin n => e r) hcomp_emb
      let embP : Fin k × Fin k → Fin m × Fin n :=
        fun q => (p.1.1.orderEmbOfFin p.2.1 q.1, p.1.2.orderEmbOfFin p.2.2 q.2)
      have hembP : Function.Injective embP := fun q₁ q₂ hEq =>
        Prod.ext ((p.1.1.orderEmbOfFin p.2.1).injective (congrArg Prod.fst hEq))
          ((p.1.2.orderEmbOfFin p.2.2).injective (congrArg Prod.snd hEq))
      have hminor_eq : MvPolynomial.rename embP (permPoly F k) =
          MvPolynomial.rename embJ (permMinor F p.2.1 hJ'_card) := by
        rw [permMinor, MvPolynomial.rename_rename]
        have hfn : embP = embJ ∘ (fun q : Fin k × Fin k =>
            (p.1.1.orderEmbOfFin p.2.1 q.1, J'.orderEmbOfFin hJ'_card q.2)) := by
          funext q; simp [embP, embJ, hord_comp]
        rw [hfn]
      have hmem_cs : permMinor F p.2.1 hJ'_card ∈ contractSpace F (m - k) (permPoly F m) := by
        rw [contractSpace_permPoly_eq_permMinorSpace F (Nat.sub_le m k), Nat.sub_sub_self hkm]
        exact Submodule.subset_span ⟨⟨(p.1.1, J'), p.2.1, hJ'_card⟩, rfl⟩
      rcases mem_contractSpace_iff.mp hmem_cs with ⟨q0, _, hq0⟩
      have hh_minor : contract h (MvPolynomial.rename embP (permPoly F k)) = 0 := by
        rw [hminor_eq, ← hq0, ← contract_rename_inj hembJ, ← contract_mul, mul_comm, contract_mul]
        have hJann : contract h (rectPermMinor F hJcard) = 0 :=
          mem_apolarIdeal.mp (hh_ann ⟨J_ext, hJcard⟩)
        rw [rectPermMinor] at hJann
        rw [hJann, contract_zero_right]
      have hu_minor : contract h_unacc (MvPolynomial.rename embP (permPoly F k)) = 0 := by
        rw [hminor_eq, ← hq0, ← contract_rename_inj hembJ, ← contract_mul, mul_comm, contract_mul]
        have huann : contract h_unacc (rectPermMinor F hJcard) = 0 :=
          mem_apolarIdeal.mp (idealMDUDRect_le_apolarIdeal_rectPermMinor F hJcard
            (Ideal.span_mono Set.subset_union_right hunacc))
        rw [rectPermMinor] at huann
        rw [huann, contract_zero_right]
      have hp_minor : contract (MvPolynomial.rename embP (h_sub p))
          (MvPolynomial.rename embP (permPoly F k)) = 0 := by
        rw [hrecon, contract_add_left, hu_minor, zero_add, contract_sum_left] at hh_minor
        rw [Finset.sum_eq_single p] at hh_minor
        · exact hh_minor
        · intro q _ hqp
          exact horth p q hqp.symm (permPoly F k)
            (Shafiei12ApolarIdealCore.permPoly_isHomogeneous F k)
            (fun _ hμ => permPoly_support_proj_univ F hμ)
        · intro habs; exact absurd (Finset.mem_univ p) habs
      have hsub_ann : h_sub p ∈ apolarIdeal (permPoly F k) := by
        rw [mem_apolarIdeal]
        rw [contract_rename_inj hembP] at hp_minor
        exact MvPolynomial.rename_injective embP hembP (hp_minor.trans (map_zero _).symm)
      have hsub_mem : h_sub p ∈ idealMDUD F k := (prop2_10_perm F (hsub_hom p)).mp hsub_ann
      exact rename_mem_idealMDUDRect_of_mem_idealMDUD F
        (p.1.1.orderEmbOfFin p.2.1) (p.1.2.orderEmbOfFin p.2.2) hsub_mem
    · exact Ideal.span_mono Set.subset_union_right
        (mem_idealUDRect_of_isHomogeneous_gt F (by omega) hh)
  · refine le_iInf fun J => idealMDUDRect_le_apolarIdeal_rectPermMinor F J.2

end PNP.Shafiei12ApolarDetPerm
