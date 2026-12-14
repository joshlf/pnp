/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DT14DetPfaffSymDetBounds
import PNP.HK71BilinearTensorRankCore

/-!
# Section 4 Applications (Part II): Rectangular Minors and Matrix Multiplication

This module completes the formalization of Section 4 (Examples 4.4 and 4.5) of Harm Derksen and
Zach Teitler, *Lower bound for ranks of invariant forms* (*Journal of Pure and Applied Algebra*
**219**(12):5429–5441, 2015, `https://doi.org/10.1016/j.jpaa.2015.05.025`,
`https://arxiv.org/abs/1409.0061`), building on `PNP.DT14DetPfaffSymDetBounds` and
`PNP.HK71BilinearTensorRankCore`.

## Main Contents

1. **Section 1 — Example 4.4 (Rectangular `d`-Minors `W_d`):**
   - Defines `rectMat`, `rectSubDet`, `rectMinor`, and `rectMinorSpace K m n d`.
   - Proves linear independence of all canonical `t × t` minors (`linearIndependent_rectMinors`,
     yielding `dim W_t = m.choose t * n.choose t`), exact differential space
     `diffDegSpace K (rectMinorSpace K m n d) t = rectMinorSpace K m n t`, and Vandermonde
     specialization `dim Diff(W_m) = (m + n).choose m` for maximal minors (`d = m ≤ n`).
   - Proves `GL_m × GL_n` invariance (`actForm_matLRMatrix_mem_rectMinorSpace`), exact `∂_{0,0}`
     image (`diffImage_zero_rectMinorSpace`), and the full cactus/smoothable/Waring lower bounds
     `example4_4_rectMinors_lower_bound` and `example4_4_maximalMinors_lower_bound`.
2. **Section 2 — Example 4.5 (Matrix Multiplication Tensor `T_{p,q,r}`):**
   - Defines `MatMulVar`, `matMulEntryPoly`, and `matMulQuadSpace K p q r` anchored directly to
     `matMulTensor K p q r` and `bilinearRank` (`HK71BilinearTensorRankCore`).
   - Proves the exact rank comparison `waringRank W ≤ 2 * bilinearRank T ≤ 2 * waringRank W`
     (`example4_5_waring_bilinear_rank_comparison`), exact differential dimensions
     `dim Diff(W) = pq + qr + pr + 1` and `dim Diff(D W) = p + r`, `GL_p × GL_q × GL_r` invariance
     with Zariski-open dual orbit span, and the lower bounds `example4_5_matMul_lower_bound` and
     `example4_5_square_matMul_lower_bound` (`3 n^2 - 2 n + 1`).
-/

namespace PNP.DT14DetPfaffSymDetMatMulBounds

open scoped BigOperators
open MvPolynomial
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.Shafiei12ApolarIdealCore
open PNP.HK71BilinearTensorRankCore
open PNP.DT14ApolarColonExactCore
open PNP.DT14InvariantWaringCactusTheorem
open PNP.DT14PfaffSymDetCore
open PNP.DT14DetPfaffSymDetBounds

private theorem ite_pos' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg' {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp => absurd hp h

private theorem coeff_add' {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_zero' {σ R : Type*} [CommSemiring R] (μ : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by
  rw [AddMonoidAlgebra.coeff_zero]
  rfl

private theorem coeff_X_mul_X' {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (u v : σ) (μ : σ →₀ ℕ) :
    (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial σ R).coeff μ =
      if Finsupp.single u 1 + Finsupp.single v 1 = μ then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]

private theorem homogeneousComponent_eq_self' {σ R : Type*} [CommSemiring R] {t : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous t) :
    MvPolynomial.homogeneousComponent t p = p := by
  ext γ
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hγ : γ.degree = t
  · rw [ite_pos' hγ]
  · rw [ite_neg' hγ]
    symm
    by_contra hne
    exact hγ ((weight_one_eq_degree γ).symm.trans (hp hne))

/-! ## Section 4: Example 4.4 — Rectangular `d`-Minors (`W_d`) -/

/-- Generic `m × n` matrix of polynomial indeterminates `X (i, j)`. -/
noncomputable def rectMat (R : Type*) [CommRing R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) R) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- Determinant of the `t × t` submatrix of `rectMat R m n` indexed by `f : Fin t → Fin m` and
`g : Fin t → Fin n`. -/
noncomputable def rectSubDet (R : Type*) [CommRing R] {m n t : ℕ}
    (f : Fin t → Fin m) (g : Fin t → Fin n) : MvPolynomial (Fin m × Fin n) R :=
  ((rectMat R m n).submatrix f g).det

/-- Canonical `t × t` minor of `rectMat R m n` on `t`-element subsets `I ⊆ Fin m`, `J ⊆ Fin n`. -/
noncomputable def rectMinor (R : Type*) [CommRing R] {m n t : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hI : I.card = t) (hJ : J.card = t) :
    MvPolynomial (Fin m × Fin n) R :=
  rectSubDet R (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)

/-- Submodule `W_t` spanned by all `t × t` minors of the generic `m × n` matrix `rectMat K m n`. -/
noncomputable def rectMinorSpace (K : Type*) [Field K] (m n t : ℕ) :
    Submodule K (MvPolynomial (Fin m × Fin n) K) :=
  Submodule.span K { p | ∃ (I : Finset (Fin m)) (J : Finset (Fin n))
    (hI : I.card = t) (hJ : J.card = t), p = rectMinor K I J hI hJ }

/-- Every `rectSubDet R f g` is homogeneous of degree `t`. -/
theorem rectSubDet_isHomogeneous (R : Type*) [CommRing R] {m n t : ℕ}
    (f : Fin t → Fin m) (g : Fin t → Fin n) :
    (rectSubDet R f g).IsHomogeneous t := by
  unfold rectSubDet
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : (∏ i : Fin t, ((rectMat R m n).submatrix f g) (σ i) i).IsHomogeneous t := by
    have hgen : ∀ s : Finset (Fin t),
        (∏ i ∈ s, (MvPolynomial.X (f (σ i), g i) : MvPolynomial (Fin m × Fin n) R)).IsHomogeneous
          s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hm := (MvPolynomial.isHomogeneous_X R (f (σ a), g a)).mul ih
          rwa [add_comm] at hm
    simpa [rectMat] using hgen Finset.univ
  rw [Units.smul_def, zsmul_eq_mul,
    ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin m × Fin n) R)]
  have hm := (MvPolynomial.isHomogeneous_C (Fin m × Fin n) ((Equiv.Perm.sign σ : ℤ) : R)).mul hprod
  rwa [zero_add] at hm

/-- `rectMinorSpace K m n t` lies inside `homogeneousSubmodule (Fin m × Fin n) K t`. -/
theorem rectMinorSpace_le_homogeneousSubmodule (K : Type*) [Field K] (m n t : ℕ) :
    rectMinorSpace K m n t ≤ MvPolynomial.homogeneousSubmodule (Fin m × Fin n) K t := by
  rw [rectMinorSpace, Submodule.span_le]
  rintro _ ⟨I, J, hI, hJ, rfl⟩
  exact rectSubDet_isHomogeneous K _ _

/-- Every arbitrary-index submatrix determinant `rectSubDet K f g` lies in `rectMinorSpace K m n t`. -/
theorem rectSubDet_mem_rectMinorSpace (K : Type*) [Field K] {m n t : ℕ}
    (f : Fin t → Fin m) (g : Fin t → Fin n) :
    rectSubDet K f g ∈ rectMinorSpace K m n t := by
  classical
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · let I : Finset (Fin m) := Finset.univ.image f
      let J : Finset (Fin n) := Finset.univ.image g
      have hI : I.card = t := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hJ : J.card = t := by
        rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
      have hbijI : ∀ k : Fin t, ∃! j : Fin t, f j = I.orderEmbOfFin hI k := fun k => by
        have hmem : I.orderEmbOfFin hI k ∈ I := Finset.orderEmbOfFin_mem I hI k
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj, fun j' hj' => hf (hj'.trans hj.symm)⟩
      have hbijJ : ∀ k : Fin t, ∃! j : Fin t, g j = J.orderEmbOfFin hJ k := fun k => by
        have hmem : J.orderEmbOfFin hJ k ∈ J := Finset.orderEmbOfFin_mem J hJ k
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj, fun j' hj' => hg (hj'.trans hj.symm)⟩
      let π₁Fun : Fin t → Fin t := fun k => (hbijI k).choose
      have hπ₁_spec : ∀ k, f (π₁Fun k) = I.orderEmbOfFin hI k := fun k => (hbijI k).choose_spec.1
      have hπ₁_inj : Function.Injective π₁Fun := fun k₁ k₂ h =>
        (I.orderEmbOfFin hI).injective (by rw [← hπ₁_spec k₁, ← hπ₁_spec k₂, h])
      let π₁ : Equiv.Perm (Fin t) :=
        Equiv.ofBijective π₁Fun (Finite.injective_iff_bijective.mp hπ₁_inj)
      let π₂Fun : Fin t → Fin t := fun k => (hbijJ k).choose
      have hπ₂_spec : ∀ k, g (π₂Fun k) = J.orderEmbOfFin hJ k := fun k => (hbijJ k).choose_spec.1
      have hπ₂_inj : Function.Injective π₂Fun := fun k₁ k₂ h =>
        (J.orderEmbOfFin hJ).injective (by rw [← hπ₂_spec k₁, ← hπ₂_spec k₂, h])
      let π₂ : Equiv.Perm (Fin t) :=
        Equiv.ofBijective π₂Fun (Finite.injective_iff_bijective.mp hπ₂_inj)
      have hsub : ((rectMat K m n).submatrix f g).submatrix π₁ π₂ =
          (rectMat K m n).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) := by
        apply Matrix.ext; intro r c
        simp only [Matrix.submatrix_apply]
        rw [show f (π₁ r) = I.orderEmbOfFin hI r from hπ₁_spec r,
          show g (π₂ c) = J.orderEmbOfFin hJ c from hπ₂_spec c]
      have hdet : rectMinor K I J hI hJ =
          ((Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ : ℤ) : K) • rectSubDet K f g := by
        unfold rectMinor rectSubDet
        have hstep : ((rectMat K m n).submatrix f g).submatrix π₁ π₂ =
            (((rectMat K m n).submatrix f g).submatrix π₁ id).submatrix id π₂ := by
          apply Matrix.ext; intro r c; rfl
        rw [← hsub, hstep, Matrix.det_permute', Matrix.det_permute, MvPolynomial.smul_eq_C_mul,
          Int.cast_mul, MvPolynomial.C_mul, map_intCast, map_intCast]
        ring
      have hunit : (((Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ : ℤ) : K)) *
          (((Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ : ℤ) : K)) = 1 := by
        rw [← Int.cast_mul, mul_mul_mul_comm]
        have h1 : (Equiv.Perm.sign π₁ : ℤ) * (Equiv.Perm.sign π₁ : ℤ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h | h <;> simp [h]
        have h2 : (Equiv.Perm.sign π₂ : ℤ) * (Equiv.Perm.sign π₂ : ℤ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h | h <;> simp [h]
        rw [h1, h2, mul_one, Int.cast_one]
      have hEq : rectSubDet K f g =
          (((Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ : ℤ) : K)) • rectMinor K I J hI hJ := by
        rw [hdet, smul_smul, hunit, one_smul]
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, J, hI, hJ, rfl⟩)
    · have h0 : rectSubDet K f g = 0 := by
        unfold rectSubDet
        have ⟨j₁, j₂, hgj, hne⟩ : ∃ j₁ j₂, g j₁ = g j₂ ∧ j₁ ≠ j₂ := by
          by_contra hall; push Not at hall; exact hg fun a b h => hall a b h
        exact Matrix.det_zero_of_column_eq hne fun i => by simp [hgj]
      rw [h0]; exact Submodule.zero_mem _
  · have h0 : rectSubDet K f g = 0 := by
      unfold rectSubDet
      have ⟨i₁, i₂, hfi, hne⟩ : ∃ i₁ i₂, f i₁ = f i₂ ∧ i₁ ≠ i₂ := by
        by_contra hall; push Not at hall; exact hf fun a b h => hall a b h
      exact Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hfi])
    rw [h0]; exact Submodule.zero_mem _

/-- **Linear Independence of Rectangular `t`-Minors (`linearIndependent_rectMinors`):**
Over every field `K`, all `C(m, t) * C(n, t)` canonical `t × t` minors of `rectMat K m n` are
linearly independent. -/
theorem linearIndependent_rectMinors (K : Type*) [Field K] (m n t : ℕ) :
    LinearIndependent K
      (fun p : ↥(Finset.univ.powersetCard t : Finset (Finset (Fin m))) ×
          ↥(Finset.univ.powersetCard t : Finset (Finset (Fin n))) =>
        rectMinor K p.1.1 p.2.1 (Finset.mem_powersetCard.mp p.1.2).2
          (Finset.mem_powersetCard.mp p.2.2).2) := by
  classical
  let idxType := ↥(Finset.univ.powersetCard t : Finset (Finset (Fin m))) ×
    ↥(Finset.univ.powersetCard t : Finset (Finset (Fin n)))
  let diagM : idxType → (Fin m × Fin n →₀ ℕ) := fun p =>
    ∑ k : Fin t, Finsupp.single
      ((p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2 k),
       (p.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2.2).2 k)) 1
  have hcoeff : ∀ p q : idxType,
      (rectMinor K q.1.1 q.2.1 (Finset.mem_powersetCard.mp q.1.2).2
        (Finset.mem_powersetCard.mp q.2.2).2).coeff (diagM p) =
      if q = p then 1 else 0 := by
    intro p q
    let eIp := p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2
    let eJp := p.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2.2).2
    let eIq := q.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp q.1.2).2
    let eJq := q.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp q.2.2).2
    unfold rectMinor rectSubDet
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin t),
        ((Equiv.Perm.sign σ : ℤ) •
          ∏ k : Fin t, ((rectMat K m n).submatrix eIq eJq) (σ k) k).coeff (diagM p) =
        if (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) = diagM p then
          ((Equiv.Perm.sign σ : ℤ) : K) else 0 := by
      intro σ
      have hprod : (∏ k : Fin t, ((rectMat K m n).submatrix eIq eJq) (σ k) k) =
          MvPolynomial.monomial (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) (1 : K) := by
        have hgen : ∀ s : Finset (Fin t),
            (∏ k ∈ s, (MvPolynomial.X (eIq (σ k), eJq k) : MvPolynomial (Fin m × Fin n) K)) =
              MvPolynomial.monomial (∑ k ∈ s, Finsupp.single (eIq (σ k), eJq k) 1) (1 : K) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
                MvPolynomial.monomial_mul_monomial, one_mul]
        simpa [Matrix.submatrix_apply, rectMat, Matrix.of_apply] using hgen Finset.univ
      rw [hprod, zsmul_eq_mul,
        ← map_intCast (MvPolynomial.C : K →+* MvPolynomial (Fin m × Fin n) K),
        ← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul]
      split_ifs <;> simp
    have hsum : ∑ σ : Equiv.Perm (Fin t),
          (Equiv.Perm.sign σ • ∏ k : Fin t, ((rectMat K m n).submatrix eIq eJq) (σ k) k).coeff
            (diagM p) =
        ∑ σ : Equiv.Perm (Fin t),
          if (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) = diagM p then
            ((Equiv.Perm.sign σ : ℤ) : K) else 0 :=
      Finset.sum_congr rfl fun σ _ => by simpa [Units.smul_def] using hterm σ
    rw [hsum]
    have hmatch : ∀ σ : Equiv.Perm (Fin t),
        (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) = diagM p ↔ q = p ∧ σ = 1 := by
      intro σ
      constructor
      · intro heq
        -- Compare row marginals and column marginals to recover `q.1 = p.1` and `q.2 = p.2`
        have hrow : q.1.1 = p.1.1 := by
          ext r
          have hm : (∑ c : Fin n, (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) (r, c)) =
              ∑ c : Fin n, diagM p (r, c) :=
            Finset.sum_congr rfl fun c _ => congrArg (fun f : Fin m × Fin n →₀ ℕ => f (r, c)) heq
          have hL : (∑ c : Fin n, (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) (r, c)) =
              if r ∈ q.1.1 then 1 else 0 := by
            simp_rw [Finsupp.finsetSum_apply]
            rw [Finset.sum_comm]
            have hinner : ∀ k : Fin t,
                (∑ c : Fin n, Finsupp.single (eIq (σ k), eJq k) (1 : ℕ) (r, c)) =
                  if eIq (σ k) = r then 1 else 0 := by
              intro k
              rw [Finset.sum_eq_single (eJq k)]
              · simp [Finsupp.single_apply]
              · intro c _ hc; simp [hc.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hinner]
            by_cases hr : r ∈ q.1.1
            · rw [ite_pos' hr]
              obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin t, eIq (σ k₀) = r := by
                have hmem : r ∈ Set.range eIq := by
                  rw [Finset.range_orderEmbOfFin]; exact hr
                rcases hmem with ⟨j, hj⟩
                exact ⟨σ.symm j, by simpa using hj⟩
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k _ hk
                have hne : eIq (σ k) ≠ r := fun h =>
                  hk (σ.injective (eIq.injective (h.trans hk₀.symm)))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ k₀) h
            · rw [ite_neg' hr]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : eIq (σ k) ≠ r := fun h =>
                hr (h ▸ Finset.orderEmbOfFin_mem q.1.1 _ (σ k))
              simp [hne]
          have hR : (∑ c : Fin n, diagM p (r, c)) = if r ∈ p.1.1 then 1 else 0 := by
            dsimp only [diagM]
            simp_rw [Finsupp.finsetSum_apply]
            rw [Finset.sum_comm]
            have hinner : ∀ k : Fin t,
                (∑ c : Fin n, Finsupp.single (eIp k, eJp k) (1 : ℕ) (r, c)) =
                  if eIp k = r then 1 else 0 := by
              intro k
              rw [Finset.sum_eq_single (eJp k)]
              · simp [Finsupp.single_apply]
              · intro c _ hc; simp [hc.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            change (∑ k : Fin t, ∑ c : Fin n, Finsupp.single (eIp k, eJp k) (1 : ℕ) (r, c)) = _
            simp_rw [hinner]
            by_cases hr : r ∈ p.1.1
            · rw [ite_pos' hr]
              have hmem : r ∈ Set.range eIp := by rw [Finset.range_orderEmbOfFin]; exact hr
              rcases hmem with ⟨k₀, hk₀⟩
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k _ hk
                have hne : eIp k ≠ r := fun h => hk (eIp.injective (h.trans hk₀.symm))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ k₀) h
            · rw [ite_neg' hr]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : eIp k ≠ r := fun h => hr (h ▸ Finset.orderEmbOfFin_mem p.1.1 _ k)
              simp [hne]
          rw [hL, hR] at hm
          by_cases h1 : r ∈ q.1.1 <;> by_cases h2 : r ∈ p.1.1 <;> simp_all
        have hcol : q.2.1 = p.2.1 := by
          ext c
          have hm : (∑ r : Fin m, (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) (r, c)) =
              ∑ r : Fin m, diagM p (r, c) :=
            Finset.sum_congr rfl fun r _ => congrArg (fun f : Fin m × Fin n →₀ ℕ => f (r, c)) heq
          have hL : (∑ r : Fin m, (∑ k : Fin t, Finsupp.single (eIq (σ k), eJq k) 1) (r, c)) =
              if c ∈ q.2.1 then 1 else 0 := by
            simp_rw [Finsupp.finsetSum_apply]
            rw [Finset.sum_comm]
            have hinner : ∀ k : Fin t,
                (∑ r : Fin m, Finsupp.single (eIq (σ k), eJq k) (1 : ℕ) (r, c)) =
                  if eJq k = c then 1 else 0 := by
              intro k
              rw [Finset.sum_eq_single (eIq (σ k))]
              · simp [Finsupp.single_apply]
              · intro r _ hr; simp [hr.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hinner]
            by_cases hc : c ∈ q.2.1
            · rw [ite_pos' hc]
              have hmem : c ∈ Set.range eJq := by rw [Finset.range_orderEmbOfFin]; exact hc
              rcases hmem with ⟨k₀, hk₀⟩
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k _ hk
                have hne : eJq k ≠ c := fun h => hk (eJq.injective (h.trans hk₀.symm))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ k₀) h
            · rw [ite_neg' hc]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : eJq k ≠ c := fun h => hc (h ▸ Finset.orderEmbOfFin_mem q.2.1 _ k)
              simp [hne]
          have hR : (∑ r : Fin m, diagM p (r, c)) = if c ∈ p.2.1 then 1 else 0 := by
            dsimp only [diagM]
            simp_rw [Finsupp.finsetSum_apply]
            rw [Finset.sum_comm]
            have hinner : ∀ k : Fin t,
                (∑ r : Fin m, Finsupp.single (eIp k, eJp k) (1 : ℕ) (r, c)) =
                  if eJp k = c then 1 else 0 := by
              intro k
              rw [Finset.sum_eq_single (eIp k)]
              · simp [Finsupp.single_apply]
              · intro r _ hr; simp [hr.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            change (∑ k : Fin t, ∑ r : Fin m, Finsupp.single (eIp k, eJp k) (1 : ℕ) (r, c)) = _
            simp_rw [hinner]
            by_cases hc : c ∈ p.2.1
            · rw [ite_pos' hc]
              have hmem : c ∈ Set.range eJp := by rw [Finset.range_orderEmbOfFin]; exact hc
              rcases hmem with ⟨k₀, hk₀⟩
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k _ hk
                have hne : eJp k ≠ c := fun h => hk (eJp.injective (h.trans hk₀.symm))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ k₀) h
            · rw [ite_neg' hc]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : eJp k ≠ c := fun h => hc (h ▸ Finset.orderEmbOfFin_mem p.2.1 _ k)
              simp [hne]
          rw [hL, hR] at hm
          by_cases h1 : c ∈ q.2.1 <;> by_cases h2 : c ∈ p.2.1 <;> simp_all
        have hqp : q = p := Prod.ext (Subtype.ext hrow) (Subtype.ext hcol)
        refine ⟨hqp, ?_⟩
        subst hqp
        ext k
        have hv := congrArg (fun f : Fin m × Fin n →₀ ℕ => f (eIp (σ k), eJp k)) heq
        simp only [Finsupp.finsetSum_apply, diagM] at hv
        have hpos : 0 < ∑ j : Fin t, Finsupp.single (eIp (σ j), eJp j) (1 : ℕ) (eIp (σ k), eJp k) := by
          refine lt_of_lt_of_le Nat.zero_lt_one ?_
          calc (1 : ℕ) = Finsupp.single (eIp (σ k), eJp k) (1 : ℕ) (eIp (σ k), eJp k) := by simp
            _ ≤ ∑ j : Fin t, Finsupp.single (eIp (σ j), eJp j) (1 : ℕ) (eIp (σ k), eJp k) :=
                Finset.single_le_sum (f := fun j => Finsupp.single (eIp (σ j), eJp j) (1 : ℕ)
                  (eIp (σ k), eJp k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        rw [hv] at hpos
        obtain ⟨k', _, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        have hpair : (eIp k', eJp k') = (eIp (σ k), eJp k) := by
          by_contra hne
          exact hk' (Finsupp.single_eq_of_ne (Ne.symm hne))
        have hk'_eq : k' = k := eJp.injective (congrArg Prod.snd hpair)
        have hσk : σ k = k := eIp.injective ((congrArg Prod.fst hpair).symm.trans (by rw [hk'_eq]))
        exact congrArg Fin.val hσk
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hqp : q = p
    · subst hqp
      rw [ite_pos' rfl, Finset.sum_eq_single (1 : Equiv.Perm (Fin t))]
      · rw [ite_pos' ((hmatch 1).mpr ⟨rfl, rfl⟩)]; simp
      · intro σ _ hσ1
        rw [ite_neg' (fun h => hσ1 ((hmatch σ).mp h).2)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_neg' hqp]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [ite_neg' (fun h => hqp ((hmatch σ).mp h).1)]
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h := congrArg (fun f : MvPolynomial (Fin m × Fin n) K => f.coeff (diagM p)) hc
  rw [MvPolynomial.coeff_sum, coeff_zero'] at h
  have h0 : ∑ q : idxType, c q * (if q = p then (1 : K) else 0) = 0 := by
    have hsum : ∑ q : idxType, c q * (if q = p then (1 : K) else 0) =
        ∑ q : idxType, (c q • rectMinor K q.1.1 q.2.1
          (Finset.mem_powersetCard.mp q.1.2).2 (Finset.mem_powersetCard.mp q.2.2).2).coeff
            (diagM p) :=
      Finset.sum_congr rfl fun q _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, hcoeff p q]
    exact hsum.trans h
  rw [Finset.sum_eq_single p] at h0
  · simpa using h0
  · intro q _ hqp; simp [hqp]
  · intro hm; exact absurd (Finset.mem_univ p) hm

/-- **Dimension of `rectMinorSpace K m n t`:** `dim W_t = m.choose t * n.choose t`. -/
theorem finrank_rectMinorSpace (K : Type*) [Field K] (m n t : ℕ) :
    Module.finrank K (rectMinorSpace K m n t) = m.choose t * n.choose t := by
  have hspan : rectMinorSpace K m n t =
      Submodule.span K (Set.range
        (fun p : ↥(Finset.univ.powersetCard t : Finset (Finset (Fin m))) ×
            ↥(Finset.univ.powersetCard t : Finset (Finset (Fin n))) =>
          rectMinor K p.1.1 p.2.1 (Finset.mem_powersetCard.mp p.1.2).2
            (Finset.mem_powersetCard.mp p.2.2).2)) := by
    unfold rectMinorSpace
    congr 1; ext x
    constructor
    · rintro ⟨I, J, hI, hJ, rfl⟩
      exact ⟨(⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩⟩,
              ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩⟩), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.1, p.2.1, (Finset.mem_powersetCard.mp p.1.2).2,
        (Finset.mem_powersetCard.mp p.2.2).2, rfl⟩
  rw [hspan, finrank_span_eq_card (linearIndependent_rectMinors K m n t)]
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Partial derivative of any `(t + 1) × (t + 1)` rectangular minor lies in `rectMinorSpace K m n t`. -/
theorem pderiv_rectSubDet_mem_rectMinorSpace (K : Type*) [Field K] {m n t : ℕ}
    (e : Fin m × Fin n) (f : Fin (t + 1) → Fin m) (g : Fin (t + 1) → Fin n) :
    MvPolynomial.pderiv e (rectSubDet K f g) ∈ rectMinorSpace K m n t := by
  unfold rectSubDet
  rw [pderiv_matrix_det]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun c _ => ?_
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply]
  by_cases hrc : (f r, g c) = e
  · subst hrc
    rw [MvPolynomial.pderiv_X_self, one_mul]
    exact rectSubDet_mem_rectMinorSpace K (f ∘ r.succAbove) (g ∘ c.succAbove)
  · rw [MvPolynomial.pderiv_X_of_ne hrc, zero_mul]
    exact Submodule.zero_mem _

/-- **Exact Graded Differential Space of Rectangular `d`-Minors (`diffDegSpace_rectMinorSpace`):**
For `t ≤ d ≤ m` and `d ≤ n`, `diffDegSpace K (rectMinorSpace K m n d) t = rectMinorSpace K m n t`. -/
theorem diffDegSpace_rectMinorSpace (K : Type*) [Field K] {m n d t : ℕ}
    (htd : t ≤ d) (hdm : d ≤ m) (hdn : d ≤ n) :
    diffDegSpace K (rectMinorSpace K m n d) t = rectMinorSpace K m n t := by
  apply le_antisymm
  · -- Upper inclusion: order-`k` derivatives of `d`-minors land in `(d - k)`-minors
    have hdiff_mem : ∀ k : ℕ, k ≤ d → ∀ g : MvPolynomial (Fin m × Fin n) K,
        g.IsHomogeneous k → ∀ p ∈ rectMinorSpace K m n d,
          diffAction g p ∈ rectMinorSpace K m n (d - k) := by
      intro k
      induction k with
      | zero =>
          intro _ g hg p hp
          have hgC : g = MvPolynomial.C (g.coeff 0) := by
            ext μ
            by_cases hμ : μ = 0
            · subst hμ; simp
            · rw [MvPolynomial.coeff_C, ite_neg' (Ne.symm hμ)]
              by_contra hne
              have hdeg : μ.degree = 0 := (weight_one_eq_degree μ).symm.trans (hg hne)
              apply hμ; ext x
              by_contra hx0
              have hxpos : 1 ≤ μ x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
              have hle := Finset.single_le_sum (f := fun y => μ y) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hx0)
              change ∑ y ∈ μ.support, μ y = 0 at hdeg
              omega
          rw [hgC, diffAction_C_left, Nat.sub_zero]
          exact Submodule.smul_mem _ _ hp
      | succ k ih =>
          intro hk g hg p hp
          rw [g.as_sum, diffAction_sum_left]
          refine Submodule.sum_mem _ fun μ hμ => ?_
          have hdeg : μ.degree = k + 1 :=
            (weight_one_eq_degree μ).symm.trans (hg (MvPolynomial.mem_support_iff.mp hμ))
          have hne : μ.support.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have : μ.degree = 0 := by change ∑ q ∈ μ.support, μ q = 0; simp [hemp]
            omega
          obtain ⟨e, he⟩ := hne
          let μ' : Fin m × Fin n →₀ ℕ := μ - Finsupp.single e 1
          have hμ_eq : μ = Finsupp.single e 1 + μ' := by
            ext x
            by_cases hxe : x = e
            · subst hxe
              have hpos : 1 ≤ μ x := Nat.succ_le_of_lt
                (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
              simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
              omega
            · simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne hxe, Nat.sub_zero, zero_add]
          have hdeg' : μ'.degree = k := by
            have := finsupp_degree_add (Finsupp.single e 1) μ'
            rw [← hμ_eq, hdeg, finsupp_degree_single] at this
            omega
          have hmon : MvPolynomial.monomial μ (g.coeff μ) =
              MvPolynomial.X e * MvPolynomial.monomial μ' (g.coeff μ) := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hμ_eq]
          rw [hmon, diffAction_mul, diffAction_X_eq_pderiv]
          have hhom' : (MvPolynomial.monomial μ' (g.coeff μ)).IsHomogeneous k := by
            rw [← hdeg']; exact isHomogeneous_monomial_degree μ' (g.coeff μ)
          have hinner : diffAction (MvPolynomial.monomial μ' (g.coeff μ)) p ∈
              rectMinorSpace K m n (d - k) := ih (by omega) _ hhom' p hp
          have hdk : d - k = (d - (k + 1)) + 1 := by omega
          rw [hdk] at hinner
          generalize diffAction (MvPolynomial.monomial μ' (g.coeff μ)) p = q at hinner ⊢
          induction hinner using Submodule.span_induction with
          | mem q hq =>
              rcases hq with ⟨I, J, hI, hJ, rfl⟩
              exact pderiv_rectSubDet_mem_rectMinorSpace K e _ _
          | zero => simp
          | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
          | smul c _ _ ih1 => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c ih1
    intro p ⟨hp_tot, hp_hom⟩
    have hcomp : p = MvPolynomial.homogeneousComponent t p :=
      (homogeneousComponent_eq_self' ((MvPolynomial.mem_homogeneousSubmodule t p).mp hp_hom)).symm
    rw [hcomp]
    have hle : diffSpaceTotal K (rectMinorSpace K m n d) ≤
        (rectMinorSpace K m n t).comap (MvPolynomial.homogeneousComponent t) := by
      refine iSup_le fun g => ?_
      rintro _ ⟨f, hf, rfl⟩
      change MvPolynomial.homogeneousComponent t (diffAction g f) ∈ rectMinorSpace K m n t
      have hfhom : f.IsHomogeneous d :=
        (MvPolynomial.mem_homogeneousSubmodule d f).mp (rectMinorSpace_le_homogeneousSubmodule K m n d hf)
      have heq : MvPolynomial.homogeneousComponent t (diffAction g f) =
          diffAction (MvPolynomial.homogeneousComponent (d - t) g) f := by
        ext γ
        rw [MvPolynomial.coeff_homogeneousComponent]
        by_cases hγ : γ.degree = t
        · rw [ite_pos' hγ, coeff_diffAction_homogeneousComponent hfhom g γ,
            ite_pos' (by omega), hγ]
        · rw [ite_neg' hγ]; symm
          by_contra hne
          have hhom := diffAction_isHomogeneous
            (MvPolynomial.homogeneousComponent_isHomogeneous (d - t) g) hfhom (by omega) hne
          have hdeg : γ.degree = d - (d - t) := (weight_one_eq_degree γ).symm.trans hhom
          omega
      rw [heq]
      have hmem := hdiff_mem (d - t) (by omega) _
        (MvPolynomial.homogeneousComponent_isHomogeneous (d - t) g) f hf
      rwa [Nat.sub_sub_self htd] at hmem
    exact hle hp_tot
  · -- Lower inclusion: downward induction from `t = d` via inserting a fresh row & column
    have hdown : ∀ k : ℕ, k ≤ d → rectMinorSpace K m n (d - k) ≤
        diffDegSpace K (rectMinorSpace K m n d) (d - k) := by
      intro k
      induction k with
      | zero =>
          intro _
          rw [Nat.sub_zero]
          intro p hp
          refine ⟨le_iSup (fun g => (rectMinorSpace K m n d).map (diffActionLinear g)) 1
            ⟨p, hp, diffAction_one_left p⟩, rectMinorSpace_le_homogeneousSubmodule K m n d hp⟩
      | succ k ih =>
          intro hk
          let s := d - (k + 1)
          have hs_succ : d - k = s + 1 := by omega
          have hprev : rectMinorSpace K m n (s + 1) ≤
              diffDegSpace K (rectMinorSpace K m n d) (s + 1) := by
            rw [← hs_succ]; exact ih (by omega)
          rw [rectMinorSpace, Submodule.span_le]
          rintro _ ⟨I, J, hI, hJ, rfl⟩
          refine ⟨?_, (MvPolynomial.mem_homogeneousSubmodule s _).mpr
            (rectSubDet_isHomogeneous K _ _)⟩
          -- Pick fresh `a ∉ I` (`|I| = s < m`) and `b ∉ J` (`|J| = s < n`)
          have hexA : ∃ a : Fin m, a ∉ I := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ : Finset (Fin m)) ⊆ I := fun a _ => hall a
            have hle := Finset.card_le_card hsub
            rw [Finset.card_univ, Fintype.card_fin, hI] at hle; omega
          have hexB : ∃ b : Fin n, b ∉ J := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ : Finset (Fin n)) ⊆ J := fun b _ => hall b
            have hle := Finset.card_le_card hsub
            rw [Finset.card_univ, Fintype.card_fin, hJ] at hle; omega
          rcases hexA with ⟨a, ha⟩
          rcases hexB with ⟨b, hb⟩
          let I' := insert a I
          let J' := insert b J
          have hI' : I'.card = s + 1 := by rw [Finset.card_insert_of_notMem ha, hI]
          have hJ' : J'.card = s + 1 := by rw [Finset.card_insert_of_notMem hb, hJ]
          obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (s + 1), I'.orderEmbOfFin hI' r₀ = a := by
            have hmem : a ∈ Set.range (I'.orderEmbOfFin hI') := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self a I
            exact hmem
          obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (s + 1), J'.orderEmbOfFin hJ' c₀ = b := by
            have hmem : b ∈ Set.range (J'.orderEmbOfFin hJ') := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self b J
            exact hmem
          have hsubI : (I'.orderEmbOfFin hI') ∘ r₀.succAbove = I.orderEmbOfFin hI := by
            let emb : Fin s ↪o Fin m := (r₀.succAboveOrderEmb).trans (I'.orderEmbOfFin hI')
            have hrg : Set.range emb = (I : Set (Fin m)) := by
              ext x; simp only [Set.mem_range, emb, RelEmbedding.trans_apply,
                Fin.succAboveOrderEmb_apply, Finset.mem_coe]
              constructor
              · rintro ⟨j, rfl⟩
                have hmem := Finset.orderEmbOfFin_mem I' hI' (r₀.succAbove j)
                rcases Finset.mem_insert.mp hmem with hxa | hxI
                · exact absurd (hxa.trans hr₀.symm) (fun h =>
                    Fin.succAbove_ne r₀ j ((I'.orderEmbOfFin hI').injective h))
                · exact hxI
              · intro hx
                have hmem : x ∈ Set.range (I'.orderEmbOfFin hI') := by
                  rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hx
                rcases hmem with ⟨k, hk⟩
                have hne : k ≠ r₀ := fun h => ha (by rw [← hr₀, ← h, hk]; exact hx)
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
                exact ⟨j, hk⟩
            have heq := Finset.orderEmbOfFin_unique' hI (fun j => by
              have : emb j ∈ (I : Set (Fin m)) := hrg ▸ ⟨j, rfl⟩; exact this)
            exact congrArg (fun e : Fin s ↪o Fin m => (e : Fin s → Fin m)) heq
          have hsubJ : (J'.orderEmbOfFin hJ') ∘ c₀.succAbove = J.orderEmbOfFin hJ := by
            let emb : Fin s ↪o Fin n := (c₀.succAboveOrderEmb).trans (J'.orderEmbOfFin hJ')
            have hrg : Set.range emb = (J : Set (Fin n)) := by
              ext x; simp only [Set.mem_range, emb, RelEmbedding.trans_apply,
                Fin.succAboveOrderEmb_apply, Finset.mem_coe]
              constructor
              · rintro ⟨j, rfl⟩
                have hmem := Finset.orderEmbOfFin_mem J' hJ' (c₀.succAbove j)
                rcases Finset.mem_insert.mp hmem with hxb | hxJ
                · exact absurd (hxb.trans hc₀.symm) (fun h =>
                    Fin.succAbove_ne c₀ j ((J'.orderEmbOfFin hJ').injective h))
                · exact hxJ
              · intro hx
                have hmem : x ∈ Set.range (J'.orderEmbOfFin hJ') := by
                  rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hx
                rcases hmem with ⟨k, hk⟩
                have hne : k ≠ c₀ := fun h => hb (by rw [← hc₀, ← h, hk]; exact hx)
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
                exact ⟨j, hk⟩
            have heq := Finset.orderEmbOfFin_unique' hJ (fun j => by
              have : emb j ∈ (J : Set (Fin n)) := hrg ▸ ⟨j, rfl⟩; exact this)
            exact congrArg (fun e : Fin s ↪o Fin n => (e : Fin s → Fin n)) heq
          have hpderiv : MvPolynomial.pderiv (a, b) (rectMinor K I' J' hI' hJ') =
              ((-1 : ℤ) ^ (r₀.1 + c₀.1) : K) • rectMinor K I J hI hJ := by
            unfold rectMinor rectSubDet
            rw [pderiv_matrix_det]
            rw [Finset.sum_eq_single r₀]
            · rw [Finset.sum_eq_single c₀]
              · simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply, hr₀, hc₀,
                  MvPolynomial.pderiv_X_self, one_mul]
                congr 2
                apply Matrix.ext; intro i j
                simp only [Matrix.submatrix_apply]
                rw [show I'.orderEmbOfFin hI' (r₀.succAbove i) = I.orderEmbOfFin hI i from
                  congrFun hsubI i,
                  show J'.orderEmbOfFin hJ' (c₀.succAbove j) = J.orderEmbOfFin hJ j from
                  congrFun hsubJ j]
              · intro c _ hc
                simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply]
                have hne : (I'.orderEmbOfFin hI' r₀, J'.orderEmbOfFin hJ' c) ≠ (a, b) := fun h =>
                  hc ((J'.orderEmbOfFin hJ').injective ((congrArg Prod.snd h).trans hc₀.symm))
                rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]
              · intro h; exact absurd (Finset.mem_univ c₀) h
            · intro r _ hr
              refine Finset.sum_eq_zero fun c _ => ?_
              simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply]
              have hne : (I'.orderEmbOfFin hI' r, J'.orderEmbOfFin hJ' c) ≠ (a, b) := fun h =>
                hr ((I'.orderEmbOfFin hI').injective ((congrArg Prod.fst h).trans hr₀.symm))
              rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]
            · intro h; exact absurd (Finset.mem_univ r₀) h
          have hmem_prev : rectMinor K I' J' hI' hJ' ∈
              diffSpaceTotal K (rectMinorSpace K m n d) :=
            (hprev (Submodule.subset_span ⟨I', J', hI', hJ', rfl⟩)).1
          have hdiff_prev : MvPolynomial.pderiv (a, b) (rectMinor K I' J' hI' hJ') ∈
              diffSpaceTotal K (rectMinorSpace K m n d) := by
            rw [← diffAction_X_eq_pderiv]
            have hle_diff : diffSpaceTotal K (rectMinorSpace K m n d) ≤
                (diffSpaceTotal K (rectMinorSpace K m n d)).comap
                  (diffActionLinear (MvPolynomial.X (a, b))) := by
              refine iSup_le fun g => ?_
              rintro _ ⟨f, hf, rfl⟩
              change diffAction (MvPolynomial.X (a, b)) (diffAction g f) ∈
                diffSpaceTotal K (rectMinorSpace K m n d)
              rw [← diffAction_mul]
              exact le_iSup (fun q => (rectMinorSpace K m n d).map (diffActionLinear q))
                (MvPolynomial.X (a, b) * g) ⟨f, hf, rfl⟩
            exact hle_diff hmem_prev
          rw [hpderiv] at hdiff_prev
          have hsign_sq : ((-1 : ℤ) ^ (r₀.1 + c₀.1) : K) *
              ((-1 : ℤ) ^ (r₀.1 + c₀.1) : K) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
          have hrec := Submodule.smul_mem _ ((-1 : ℤ) ^ (r₀.1 + c₀.1) : K) hdiff_prev
          rwa [smul_smul, hsign_sq, one_smul] at hrec
    have hres := hdown (d - t) (by omega)
    rwa [Nat.sub_sub_self htd] at hres

/-- **Exact Total Differential Dimension of Rectangular `d`-Minors:**
`dim Diff(W_d) = ∑ t ∈ Finset.range (d + 1), m.choose t * n.choose t`. -/
theorem finrank_diffSpaceTotal_rectMinorSpace (K : Type*) [Field K] {m n d : ℕ}
    (hdm : d ≤ m) (hdn : d ≤ n) :
    Module.finrank K (diffSpaceTotal K (rectMinorSpace K m n d)) =
      ∑ t ∈ Finset.range (d + 1), m.choose t * n.choose t := by
  rw [(finrank_diffSpaceTotal K (rectMinorSpace_le_homogeneousSubmodule K m n d)).2]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [diffDegSpace_rectMinorSpace K (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hdm hdn,
    finrank_rectMinorSpace]

/-- **Vandermonde Specialization for Maximal Minors (`d = m ≤ n`):**
`dim Diff(W_m) = (m + n).choose m`. -/
theorem finrank_diffSpaceTotal_maximalMinors (K : Type*) [Field K] {m n : ℕ} (hmn : m ≤ n) :
    Module.finrank K (diffSpaceTotal K (rectMinorSpace K m n m)) = (m + n).choose m := by
  rw [finrank_diffSpaceTotal_rectMinorSpace K (le_refl m) hmn]
  have hsym : ∑ t ∈ Finset.range (m + 1), m.choose t * n.choose t =
      ∑ t ∈ Finset.range (m + 1), m.choose (m - t) * n.choose t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  rw [hsym, ← Finset.sum_range_reflect (fun t => m.choose (m - t) * n.choose t) (m + 1)]
  have hrew : ∑ j ∈ Finset.range (m + 1),
      m.choose (m - (m + 1 - 1 - j)) * n.choose (m + 1 - 1 - j) =
      ∑ p ∈ Finset.antidiagonal m, m.choose p.1 * n.choose p.2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => m.choose a * n.choose b) m]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : m + 1 - 1 - j = m - j := by omega
    have h2 : m - (m - j) = j := Nat.sub_sub_self hjm
    rw [h1, h2]
  rw [hrew, ← Nat.add_choose_eq]

/-- **Exact `GL_m × GL_n` Invariance of `rectMinorSpace K m n d`:**
Every `actForm (matLRMatrix A B)` maps `rectMinorSpace K m n d` into itself via row-then-column
multilinearity of determinants. -/
theorem actForm_matLRMatrix_mem_rectMinorSpace (K : Type*) [Field K] {m n d : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    {p : MvPolynomial (Fin m × Fin n) K} (hp : p ∈ rectMinorSpace K m n d) :
    actForm (matLRMatrix A B) p ∈ rectMinorSpace K m n d := by
  have hsub : ∀ (f : Fin d → Fin m) (g : Fin d → Fin n),
      actForm (matLRMatrix A B) (rectSubDet K f g) ∈ rectMinorSpace K m n d := by
    intro f g
    unfold rectSubDet
    rw [AlgHom.map_det]
    have hmat : ((rectMat K m n).submatrix f g).map (actForm (matLRMatrix A B)) =
        Matrix.of fun i j => ∑ a : Fin m, ∑ b : Fin n,
          (A (f i) a * B b (g j)) • (MvPolynomial.X (a, b) : MvPolynomial (Fin m × Fin n) K) := by
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, rectMat, Matrix.of_apply]
      rw [actForm_matLRMatrix_X]
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]; ring
    -- Factor out `A` via row multilinearity, then `B` via column multilinearity
    let M₁ : Matrix (Fin m) (Fin d) (MvPolynomial (Fin m × Fin n) K) :=
      Matrix.of fun a j => ∑ b : Fin n, B b (g j) • (MvPolynomial.X (a, b) : MvPolynomial _ K)
    have hrow_exp : (((rectMat K m n).submatrix f g).map (actForm (matLRMatrix A B))).det =
        ∑ α : Fin d → Fin m, (∏ i : Fin d, A (f i) (α i)) • (M₁.submatrix α id).det := by
      rw [hmat, Matrix.det_apply]
      have hinner : ∀ σ : Equiv.Perm (Fin d),
          (∏ i : Fin d, (Matrix.of fun r c => ∑ a : Fin m, ∑ b : Fin n,
              (A (f r) a * B b (g c)) •
                (MvPolynomial.X (a, b) : MvPolynomial (Fin m × Fin n) K)) (σ i) i) =
            ∑ α : Fin d → Fin m,
              (∏ i : Fin d, A (f (σ i)) (α i)) • ∏ i : Fin d, M₁ (α i) i := by
        intro σ
        have hfac : ∀ i : Fin d,
            (∑ a : Fin m, ∑ b : Fin n,
              (A (f (σ i)) a * B b (g i)) •
                (MvPolynomial.X (a, b) : MvPolynomial (Fin m × Fin n) K)) =
            ∑ a : Fin m, A (f (σ i)) a • M₁ a i := fun i =>
          Finset.sum_congr rfl fun a _ => by
            dsimp only [M₁, Matrix.of_apply]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun b _ => by rw [smul_smul]
        simp_rw [Matrix.of_apply, hfac]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp_rw [MvPolynomial.smul_eq_C_mul]
        rw [Finset.prod_mul_distrib, ← map_prod]
      simp_rw [hinner, Finset.smul_sum]
      rw [Finset.sum_comm]
      -- Reindex `α ↦ α ∘ σ` inside the `σ`-sum
      have hre : ∑ α : Fin d → Fin m, ∑ σ : Equiv.Perm (Fin d),
          Equiv.Perm.sign σ • ((∏ i : Fin d, A (f (σ i)) (α i)) • ∏ i : Fin d, M₁ (α i) i) =
          ∑ α : Fin d → Fin m, (∏ i : Fin d, A (f i) (α i)) •
            ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M₁ (α (σ i)) i := by
        rw [Finset.sum_comm]
        have hperm : ∀ σ : Equiv.Perm (Fin d),
            ∑ α : Fin d → Fin m,
              Equiv.Perm.sign σ • ((∏ i : Fin d, A (f (σ i)) (α i)) • ∏ i : Fin d, M₁ (α i) i) =
            ∑ α : Fin d → Fin m,
              (∏ i : Fin d, A (f i) (α i)) • (Equiv.Perm.sign σ • ∏ i : Fin d, M₁ (α (σ i)) i) := by
          intro σ
          refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin m))) _ _ fun α => ?_
          have hprodA : ∏ i : Fin d, A (f (σ i)) (α i) =
              ∏ i : Fin d, A (f i) (α (σ.symm i)) := by
            refine Fintype.prod_equiv σ _ _ fun i => by simp
          simp only [Equiv.arrowCongr_apply]
          rw [hprodA, smul_comm]
          congr 2
          refine Finset.prod_congr rfl fun i _ => by simp
        simp_rw [hperm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => by rw [Finset.smul_sum]
      rw [hre]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      rw [Matrix.det_apply]
      rfl
    have hcol_exp : ∀ α : Fin d → Fin m,
        (M₁.submatrix α id).det =
          ∑ β : Fin d → Fin n, (∏ j : Fin d, B (β j) (g j)) • rectSubDet K α β := by
      intro α
      rw [Matrix.det_apply]
      have hinner : ∀ σ : Equiv.Perm (Fin d),
          (∏ j : Fin d, (M₁.submatrix α id) (σ j) j) =
            ∑ β : Fin d → Fin n,
              (∏ j : Fin d, B (β j) (g j)) •
                ∏ j : Fin d, (MvPolynomial.X (α (σ j), β j) : MvPolynomial (Fin m × Fin n) K) := by
        intro σ
        simp only [Matrix.submatrix_apply, id_eq, M₁, Matrix.of_apply]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp_rw [MvPolynomial.smul_eq_C_mul]
        rw [Finset.prod_mul_distrib, ← map_prod]
      simp_rw [hinner, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      unfold rectSubDet
      rw [Matrix.det_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [smul_comm]
      rfl
    change (((rectMat K m n).submatrix f g).map (actForm (matLRMatrix A B))).det ∈ _
    rw [hrow_exp]
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    rw [hcol_exp α]
    exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (rectSubDet_mem_rectMinorSpace K α β)
  induction hp using Submodule.span_induction with
  | mem q hq => rcases hq with ⟨I, J, hI, hJ, rfl⟩; exact hsub _ _
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- Exact `∂_{0,0}` derivative image on `rectMinorSpace K (m + 1) (n + 1) (d + 1)`:
`diffImage K (X (0, 0)) (rectMinorSpace K (m + 1) (n + 1) (d + 1)) =
(rectMinorSpace K m n d).map (rename (rectSuccEmb m n))`. -/
theorem diffImage_zero_rectMinorSpace (K : Type*) [Field K] (m n d : ℕ) :
    diffImage K (MvPolynomial.X ((0 : Fin (m + 1)), (0 : Fin (n + 1))))
      (rectMinorSpace K (m + 1) (n + 1) (d + 1)) =
      (rectMinorSpace K m n d).map (MvPolynomial.rename (rectSuccEmb m n)).toLinearMap := by
  classical
  apply le_antisymm
  · rw [diffImage, Submodule.map_le_iff_le_comap, rectMinorSpace, Submodule.span_le]
    rintro _ ⟨I, J, hI, hJ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change diffAction (MvPolynomial.X ((0 : Fin (m + 1)), (0 : Fin (n + 1))))
      (rectMinor K I J hI hJ) ∈ _
    rw [diffAction_X_eq_pderiv]
    by_cases h0 : (0 : Fin (m + 1)) ∈ I ∧ (0 : Fin (n + 1)) ∈ J
    · have heI0 : I.orderEmbOfFin hI 0 = 0 := by
        have hmem : (0 : Fin (m + 1)) ∈ Set.range (I.orderEmbOfFin hI) := by
          rw [Finset.range_orderEmbOfFin]; exact h0.1
        rcases hmem with ⟨k, hk⟩
        have hle : I.orderEmbOfFin hI 0 ≤ 0 := hk ▸ (I.orderEmbOfFin hI).monotone (Fin.zero_le k)
        exact le_antisymm hle (Fin.zero_le _)
      have heJ0 : J.orderEmbOfFin hJ 0 = 0 := by
        have hmem : (0 : Fin (n + 1)) ∈ Set.range (J.orderEmbOfFin hJ) := by
          rw [Finset.range_orderEmbOfFin]; exact h0.2
        rcases hmem with ⟨k, hk⟩
        have hle : J.orderEmbOfFin hJ 0 ≤ 0 := hk ▸ (J.orderEmbOfFin hJ).monotone (Fin.zero_le k)
        exact le_antisymm hle (Fin.zero_le _)
      have hneI : ∀ i : Fin d, I.orderEmbOfFin hI i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i ((I.orderEmbOfFin hI).injective (h.trans heI0.symm))
      have hneJ : ∀ j : Fin d, J.orderEmbOfFin hJ j.succ ≠ 0 := fun j h =>
        Fin.succ_ne_zero j ((J.orderEmbOfFin hJ).injective (h.trans heJ0.symm))
      let f₀ : Fin d → Fin m := fun i => (I.orderEmbOfFin hI i.succ).pred (hneI i)
      let g₀ : Fin d → Fin n := fun j => (J.orderEmbOfFin hJ j.succ).pred (hneJ j)
      have hp : MvPolynomial.pderiv ((0 : Fin (m + 1)), (0 : Fin (n + 1)))
          (rectMinor K I J hI hJ) =
          MvPolynomial.rename (rectSuccEmb m n) (rectSubDet K f₀ g₀) := by
        unfold rectMinor rectSubDet
        rw [pderiv_matrix_det]
        rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply, heI0, heJ0, Fin.val_zero,
              add_zero, pow_zero, one_smul, MvPolynomial.pderiv_X_self, one_mul]
            rw [AlgHom.map_det]
            change (((rectMat K (m + 1) (n + 1)).submatrix (I.orderEmbOfFin hI)
              (J.orderEmbOfFin hJ)).submatrix Fin.succ Fin.succ).det =
              (((rectMat K m n).submatrix f₀ g₀).map (MvPolynomial.rename (rectSuccEmb m n))).det
            congr 1; apply Matrix.ext; intro i j
            simp only [Matrix.submatrix_apply, Matrix.map_apply, rectMat, Matrix.of_apply,
              MvPolynomial.rename_X, rectSuccEmb, f₀, g₀, Fin.succ_pred]
          · intro c _ hc
            simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply, heI0]
            have hne : ((0 : Fin (m + 1)), J.orderEmbOfFin hJ c) ≠ (0, 0) := fun h =>
              hc ((J.orderEmbOfFin hJ).injective ((congrArg Prod.snd h).trans heJ0.symm))
            rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ => ?_
          simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply]
          have hne : (I.orderEmbOfFin hI r, J.orderEmbOfFin hJ c) ≠ (0, 0) := fun h =>
            hr ((I.orderEmbOfFin hI).injective ((congrArg Prod.fst h).trans heI0.symm))
          rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hp]
      exact ⟨rectSubDet K f₀ g₀, rectSubDet_mem_rectMinorSpace K f₀ g₀, rfl⟩
    · have hp0 : MvPolynomial.pderiv ((0 : Fin (m + 1)), (0 : Fin (n + 1)))
          (rectMinor K I J hI hJ) = 0 := by
        unfold rectMinor rectSubDet
        rw [pderiv_matrix_det]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
        simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply]
        have hne : (I.orderEmbOfFin hI r, J.orderEmbOfFin hJ c) ≠ (0, 0) := fun h => by
          have h1 : I.orderEmbOfFin hI r = 0 := congrArg Prod.fst h
          have h2 : J.orderEmbOfFin hJ c = 0 := congrArg Prod.snd h
          exact h0 ⟨h1 ▸ Finset.orderEmbOfFin_mem I hI r, h2 ▸ Finset.orderEmbOfFin_mem J hJ c⟩
        rw [MvPolynomial.pderiv_X_of_ne hne, zero_mul, smul_zero]
      rw [hp0]; exact Submodule.zero_mem _
  · rw [Submodule.map_le_iff_le_comap, rectMinorSpace, Submodule.span_le]
    rintro _ ⟨I₀, J₀, hI₀, hJ₀, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change MvPolynomial.rename (rectSuccEmb m n) (rectMinor K I₀ J₀ hI₀ hJ₀) ∈ _
    let I : Finset (Fin (m + 1)) := insert 0 (I₀.image Fin.succ)
    let J : Finset (Fin (n + 1)) := insert 0 (J₀.image Fin.succ)
    have h0I : (0 : Fin (m + 1)) ∉ I₀.image Fin.succ := by simp
    have h0J : (0 : Fin (n + 1)) ∉ J₀.image Fin.succ := by simp
    have hI : I.card = d + 1 := by
      rw [Finset.card_insert_of_notMem h0I, Finset.card_image_of_injective _ (Fin.succ_injective _),
        hI₀]
    have hJ : J.card = d + 1 := by
      rw [Finset.card_insert_of_notMem h0J, Finset.card_image_of_injective _ (Fin.succ_injective _),
        hJ₀]
    let f : Fin (d + 1) → Fin (m + 1) := Fin.cons 0 (fun i => (I₀.orderEmbOfFin hI₀ i).succ)
    let g : Fin (d + 1) → Fin (n + 1) := Fin.cons 0 (fun j => (J₀.orderEmbOfFin hJ₀ j).succ)
    have hp : diffAction (MvPolynomial.X ((0 : Fin (m + 1)), (0 : Fin (n + 1))))
        (rectSubDet K f g) =
        MvPolynomial.rename (rectSuccEmb m n) (rectMinor K I₀ J₀ hI₀ hJ₀) := by
      rw [diffAction_X_eq_pderiv]
      unfold rectMinor rectSubDet
      rw [pderiv_matrix_det]
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply, f, g, Fin.cons_zero,
            Fin.val_zero, add_zero, pow_zero, one_smul,
            MvPolynomial.pderiv_X_self, one_mul]
          rw [AlgHom.map_det]
          change (((rectMat K (m + 1) (n + 1)).submatrix
            (Fin.cons 0 fun i => (I₀.orderEmbOfFin hI₀ i).succ)
            (Fin.cons 0 fun j => (J₀.orderEmbOfFin hJ₀ j).succ)).submatrix Fin.succ Fin.succ).det =
            (((rectMat K m n).submatrix (I₀.orderEmbOfFin hI₀)
              (J₀.orderEmbOfFin hJ₀)).map (MvPolynomial.rename (rectSuccEmb m n))).det
          congr 1; apply Matrix.ext; intro i j
          simp [rectMat, rectSuccEmb]
        · intro c _ hc
          simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply, f, g]
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hc
          rw [Fin.cons_zero, Fin.cons_succ, MvPolynomial.pderiv_X_of_ne (by simp), zero_mul, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [Matrix.submatrix_apply, rectMat, Matrix.of_apply, f]
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hr
        rw [Fin.cons_succ, MvPolynomial.pderiv_X_of_ne (by simp), zero_mul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact ⟨rectSubDet K f g, rectSubDet_mem_rectMinorSpace K f g, hp⟩

/-- **Example 4.4 (`example4_4_rectMinors_lower_bound`):**
For all `1 ≤ d ≤ m ≤ n` and `[Field K] [CharZero K]`, the linear series `W_d` of `d`-minors of
the generic `m × n` matrix satisfies
`∑_{t = 0}^d C(m, t) C(n, t) - ∑_{t = 0}^{d - 1} C(m - 1, t) C(n - 1, t) ≤ cr(W_d) ≤ sr(W_d) ≤ r(W_d)`. -/
theorem example4_4_rectMinors_lower_bound (K : Type*) [Field K] [CharZero K]
    {m n d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hdn : d ≤ n) :
    (∑ t ∈ Finset.range (d + 1), m.choose t * n.choose t) -
        (∑ t ∈ Finset.range d, (m - 1).choose t * (n - 1).choose t) ≤
        cactusRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ∧
      cactusRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ≤
        smoothableRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ∧
      smoothableRank hd (rectMinorSpace_le_homogeneousSubmodule K m n d) ≤
        waringRank (rectMinorSpace_le_homogeneousSubmodule K m n d) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  let i₀ : Fin (m' + 1) × Fin (n' + 1) := (0, 0)
  let φ : (Fin (m' + 1) ⊕ Fin (n' + 1) → K) →
      Matrix (Fin (m' + 1) × Fin (n' + 1)) (Fin (m' + 1) × Fin (n' + 1)) K :=
    fun t => matLRMatrix (colShearMat 0 (fun r => -t (Sum.inl r)))
      (rowShearMat 0 (fun c => -t (Sum.inr c)))
  let φInv : (Fin (m' + 1) ⊕ Fin (n' + 1) → K) →
      Matrix (Fin (m' + 1) × Fin (n' + 1)) (Fin (m' + 1) × Fin (n' + 1)) K :=
    fun t => matLRMatrix (colShearMat 0 (fun r => t (Sum.inl r)))
      (rowShearMat 0 (fun c => t (Sum.inr c)))
  have hInv1 : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m' + 1) ⊕ Fin (n' + 1)) K) ≠ 0 →
      φInv t * φ t = 1 := fun t _ => by
    dsimp only [φ, φInv]; rw [matLRMatrix_mul]
    have h1 : colShearMat 0 (fun r => -t (Sum.inl r)) * colShearMat 0 (fun r => t (Sum.inl r)) = 1 := by
      have : (fun r => -t (Sum.inl r)) = -(fun r => t (Sum.inl r)) := rfl
      rw [this, colShearMat_mul, neg_add_cancel, colShearMat_zero]
    have h2 : rowShearMat 0 (fun c => t (Sum.inr c)) * rowShearMat 0 (fun c => -t (Sum.inr c)) = 1 :=
      rowShearMat_mul_neg 0 (fun c => t (Sum.inr c))
    rw [h1, h2, matLRMatrix_one]
  have hInv2 : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m' + 1) ⊕ Fin (n' + 1)) K) ≠ 0 →
      φ t * φInv t = 1 := fun t _ => by
    dsimp only [φ, φInv]; rw [matLRMatrix_mul]
    have h1 : colShearMat 0 (fun r => t (Sum.inl r)) * colShearMat 0 (fun r => -t (Sum.inl r)) = 1 :=
      colShearMat_mul_neg 0 (fun r => t (Sum.inl r))
    have h2 : rowShearMat 0 (fun c => -t (Sum.inr c)) * rowShearMat 0 (fun c => t (Sum.inr c)) = 1 := by
      have : (fun c => -t (Sum.inr c)) = -(fun c => t (Sum.inr c)) := rfl
      rw [this, rowShearMat_mul, neg_add_cancel, rowShearMat, colShearMat_zero, Matrix.transpose_one]
    rw [h1, h2, matLRMatrix_one]
  have hWinv : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m' + 1) ⊕ Fin (n' + 1)) K) ≠ 0 →
      ∀ f ∈ rectMinorSpace K (m' + 1) (n' + 1) (d' + 1),
        actForm (φ t) f ∈ rectMinorSpace K (m' + 1) (n' + 1) (d' + 1) ∧
        actForm (φInv t) f ∈ rectMinorSpace K (m' + 1) (n' + 1) (d' + 1) := fun t _ f hf =>
    ⟨actForm_matLRMatrix_mem_rectMinorSpace K _ _ hf,
     actForm_matLRMatrix_mem_rectMinorSpace K _ _ hf⟩
  let c : (Fin (m' + 1) × Fin (n' + 1)) → MvPolynomial (Fin (m' + 1) ⊕ Fin (n' + 1)) K :=
    fun p => (if p.1 = 0 then 1 else MvPolynomial.X (Sum.inl p.1)) *
      (if p.2 = 0 then 1 else MvPolynomial.X (Sum.inr p.2))
  have hOrbit : ∀ t, MvPolynomial.eval t (1 : MvPolynomial (Fin (m' + 1) ⊕ Fin (n' + 1)) K) ≠ 0 →
      actDual (φInv t) (MvPolynomial.X i₀) =
        linForm (fun p => MvPolynomial.eval t (c p)) := fun t _ => by
    rw [actDual_X]; unfold linForm
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    dsimp only [φInv, i₀, c, matLRMatrix, Matrix.of_apply]
    rw [map_mul, colShearMat_apply, rowShearMat_apply]
    by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;> simp [hp1, hp2, Ne.symm]
  have hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule (Fin (m' + 1) × Fin (n' + 1)) K 1 |
        ∃ t : Fin (m' + 1) ⊕ Fin (n' + 1) → K,
          MvPolynomial.eval t (1 : MvPolynomial (Fin (m' + 1) ⊕ Fin (n' + 1)) K) ≠ 0 ∧
          L.1 = linForm (fun p => MvPolynomial.eval t (c p)) } = ⊤ := by
    refine span_eq_top_of_mem_X (mem_submodule_X_of_bilinear_orbit id fun u v => ?_)
    let t : Fin (m' + 1) ⊕ Fin (n' + 1) → K := Sum.elim u v
    refine Submodule.subset_span ⟨t, by simp, ?_⟩
    unfold linForm
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; dsimp only [c, t]
    by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;> simp [hp1, hp2]
  have hmain := theorem3_3_invariant_rank_bound (Nat.succ_pos d')
    (rectMinorSpace_le_homogeneousSubmodule K (m' + 1) (n' + 1) (d' + 1))
    one_ne_zero φ φInv hInv1 hInv2 hWinv (MvPolynomial.isHomogeneous_X K i₀) c hOrbit hSpan
  have hdimW : Module.finrank K (diffSpaceTotal K (rectMinorSpace K (m' + 1) (n' + 1) (d' + 1))) =
      ∑ t ∈ Finset.range (d' + 2), (m' + 1).choose t * (n' + 1).choose t :=
    finrank_diffSpaceTotal_rectMinorSpace K hdm hdn
  have hdimD : Module.finrank K
      (diffSpaceTotal K
        (diffImage K (MvPolynomial.X i₀) (rectMinorSpace K (m' + 1) (n' + 1) (d' + 1)))) =
      ∑ t ∈ Finset.range (d' + 1), m'.choose t * n'.choose t := by
    rw [show i₀ = ((0 : Fin (m' + 1)), (0 : Fin (n' + 1))) from rfl,
      diffImage_zero_rectMinorSpace,
      finrank_diffSpaceTotal_rename (rectSuccEmb_injective m' n'),
      finrank_diffSpaceTotal_rectMinorSpace K (by omega) (by omega)]
  rw [hdimW, hdimD] at hmain
  simpa only [Nat.add_sub_cancel] using hmain

/-- **Example 4.4 Maximal-Minors Specialization (`d = m ≤ n`):**
`C(m + n, m) - C(m + n - 2, m - 1) ≤ cr(W_m) ≤ sr(W_m) ≤ r(W_m)`. -/
theorem example4_4_maximalMinors_lower_bound (K : Type*) [Field K] [CharZero K]
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m + n).choose m - (m + n - 2).choose (m - 1) ≤
        cactusRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ∧
      cactusRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ≤
        smoothableRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ∧
      smoothableRank hm (rectMinorSpace_le_homogeneousSubmodule K m n m) ≤
        waringRank (rectMinorSpace_le_homogeneousSubmodule K m n m) := by
  have hmain := example4_4_rectMinors_lower_bound K hm (le_refl m) hmn
  have h1 : ∑ t ∈ Finset.range (m + 1), m.choose t * n.choose t = (m + n).choose m := by
    rw [← finrank_diffSpaceTotal_rectMinorSpace K (le_refl m) hmn,
      finrank_diffSpaceTotal_maximalMinors K hmn]
  have h2 : ∑ t ∈ Finset.range m, (m - 1).choose t * (n - 1).choose t =
      (m + n - 2).choose (m - 1) := by
    have hsub : m = (m - 1) + 1 := by omega
    have hadd : (m - 1) + (n - 1) = m + n - 2 := by omega
    conv_lhs => arg 1; rw [hsub]
    rw [← finrank_diffSpaceTotal_rectMinorSpace K (le_refl (m - 1)) (by omega : m - 1 ≤ n - 1),
      finrank_diffSpaceTotal_maximalMinors K (by omega : m - 1 ≤ n - 1), hadd]
  rwa [h1, h2] at hmain

/-! ## Section 5: Example 4.5 — Matrix Multiplication Tensor (`T_{p,q,r}`) -/

/-- Variable index type `(Fin p × Fin q) ⊕ (Fin q × Fin r)` encoding the `p × q` matrix `X` and
the `q × r` matrix `Y`. -/
abbrev MatMulVar (p q r : ℕ) : Type := (Fin p × Fin q) ⊕ (Fin q × Fin r)

/-- Bilinear entry polynomial `(X * Y)_{i, k} = ∑_{j} x_{i, j} y_{j, k}` for matrix
multiplication `⟨p, q, r⟩`. -/
noncomputable def matMulEntryPoly (R : Type*) [CommSemiring R] (p q r : ℕ)
    (i : Fin p) (k : Fin r) : MvPolynomial (MatMulVar p q r) R :=
  ∑ j : Fin q, MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k))

/-- Each `matMulEntryPoly` is homogeneous of degree `2`. -/
theorem matMulEntryPoly_isHomogeneous (R : Type*) [CommSemiring R] (p q r : ℕ)
    (i : Fin p) (k : Fin r) : (matMulEntryPoly R p q r i k).IsHomogeneous 2 := by
  unfold matMulEntryPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact (MvPolynomial.isHomogeneous_X R _).mul (MvPolynomial.isHomogeneous_X R _)

/-- Quadratic linear series `W_{p,q,r} ≤ S_2` spanned by the `p * r` entries of `X * Y`. -/
noncomputable def matMulQuadSpace (K : Type*) [Field K] (p q r : ℕ) :
    Submodule K (MvPolynomial (MatMulVar p q r) K) :=
  Submodule.span K (Set.range fun ik : Fin p × Fin r => matMulEntryPoly K p q r ik.1 ik.2)

/-- `matMulQuadSpace K p q r` lies inside `homogeneousSubmodule (MatMulVar p q r) K 2`. -/
theorem matMulQuadSpace_le_homogeneousSubmodule (K : Type*) [Field K] (p q r : ℕ) :
    matMulQuadSpace K p q r ≤ MvPolynomial.homogeneousSubmodule (MatMulVar p q r) K 2 := by
  rw [matMulQuadSpace, Submodule.span_le]
  rintro _ ⟨ik, rfl⟩
  exact matMulEntryPoly_isHomogeneous K p q r ik.1 ik.2

/-- Exact mixed coefficient of `linForm a ^ 2` at `single u 1 + single v 1` for distinct `u ≠ v`. -/
theorem coeff_linForm_sq_of_ne {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    (a : σ → R) {u v : σ} (huv : u ≠ v) :
    (linForm a ^ 2).coeff (Finsupp.single u 1 + Finsupp.single v 1) = 2 * a u * a v := by
  rw [sq, linForm, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  rw [MvPolynomial.coeff_sum]
  have hinner : ∀ x : σ,
      (∑ y : σ, (a x * a y) • (MvPolynomial.X x * MvPolynomial.X y : MvPolynomial σ R)).coeff
        (Finsupp.single u 1 + Finsupp.single v 1) =
      (if x = u then a u * a v else 0) + (if x = v then a v * a u else 0) := by
    intro x
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ y : σ,
        ((a x * a y) • (MvPolynomial.X x * MvPolynomial.X y : MvPolynomial σ R)).coeff
          (Finsupp.single u 1 + Finsupp.single v 1) =
        if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then a x * a y else 0 := by
      intro y
      rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_X']
      have hiff : Finsupp.single x 1 + Finsupp.single y 1 =
          Finsupp.single u 1 + Finsupp.single v 1 ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        constructor
        · intro heq
          have hu := congrArg (fun f : σ →₀ ℕ => f u) heq
          have hv := congrArg (fun f : σ →₀ ℕ => f v) heq
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne huv, Finsupp.single_eq_of_ne huv.symm, add_zero, zero_add] at hu hv
          by_cases hxu : x = u
          · subst hxu
            left; refine ⟨rfl, ?_⟩
            by_contra hyv
            rw [Finsupp.single_eq_of_ne huv.symm, Finsupp.single_eq_of_ne (Ne.symm hyv),
              zero_add] at hv
            exact absurd hv (by omega)
          · right
            have hyv : y = u := by
              by_contra hyu
              rw [Finsupp.single_eq_of_ne (Ne.symm hxu), Finsupp.single_eq_of_ne (Ne.symm hyu),
                add_zero] at hu
              exact absurd hu (by omega)
            subst hyv
            refine ⟨?_, rfl⟩
            by_contra hxv
            rw [Finsupp.single_eq_of_ne (Ne.symm hxv), Finsupp.single_eq_of_ne huv.symm,
              add_zero] at hv
            exact absurd hv (by omega)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact add_comm _ _
      by_cases hcond : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · rw [ite_pos' (hiff.mpr hcond), ite_pos' hcond, mul_one]
      · rw [ite_neg' (fun h => hcond (hiff.mp h)), ite_neg' hcond, mul_zero]
    simp_rw [hterm]
    by_cases hxu : x = u
    · subst hxu
      rw [ite_pos' rfl, ite_neg' huv, add_zero, Finset.sum_eq_single v]
      · simp
      · intro y _ hy; simp [hy, huv]
      · intro h; exact absurd (Finset.mem_univ v) h
    · by_cases hxv : x = v
      · subst hxv
        rw [ite_neg' huv.symm, ite_pos' rfl, zero_add, Finset.sum_eq_single u]
        · simp
        · intro y _ hy; simp [hy, huv.symm]
        · intro h; exact absurd (Finset.mem_univ u) h
      · rw [ite_neg' hxu, ite_neg' hxv, add_zero]
        refine Finset.sum_eq_zero fun y _ => by simp [hxu, hxv]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- **Bilinear-vs-Waring Rank Comparison (`Example 4.5`):**
Over every `[Field K] [CharZero K]`, the simultaneous Waring rank of `matMulQuadSpace K p q r` and
the bilinear tensor rank `bilinearRank (matMulTensor K p q r)` satisfy
`waringRank W ≤ 2 * bilinearRank (matMulTensor K p q r)` and
`bilinearRank (matMulTensor K p q r) ≤ waringRank W`
(equivalently `(1/2) r(W) ≤ tr(T_{p,q,r}) ≤ r(W)`). -/
theorem example4_5_waring_bilinear_rank_comparison (K : Type*) [Field K] [CharZero K]
    (p q r : ℕ) :
    waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r) ≤
        2 * bilinearRank (matMulTensor K p q r) ∧
      bilinearRank (matMulTensor K p q r) ≤
        waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r) := by
  constructor
  · -- Upper bound `r(W) ≤ 2 * tr(T)` via polarization `4 g h = (g + h)^2 - (g - h)^2`
    let s := bilinearRank (matMulTensor K p q r)
    obtain ⟨D⟩ := hasBilinearDecomp_bilinearRank (matMulTensor K p q r)
    let a : Fin (2 * s) → (MatMulVar p q r → K) := fun idx v =>
      if h : idx.1 < s then
        let t : Fin s := ⟨idx.1, h⟩
        match v with
        | Sum.inl ij => D.left t (finProdFinEquiv ij)
        | Sum.inr jk => D.mid t (finProdFinEquiv jk)
      else
        let t : Fin s := ⟨idx.1 - s, by omega⟩
        match v with
        | Sum.inl ij => D.left t (finProdFinEquiv ij)
        | Sum.inr jk => -D.mid t (finProdFinEquiv jk)
    refine waringRank_le_of_hasWaringRankLe _ ⟨a, ?_⟩
    rw [matMulQuadSpace, Submodule.span_le]
    rintro _ ⟨⟨i, k⟩, rfl⟩
    let g : Fin s → MvPolynomial (MatMulVar p q r) K := fun t =>
      ∑ ij : Fin p × Fin q, D.left t (finProdFinEquiv ij) • MvPolynomial.X (Sum.inl ij)
    let h : Fin s → MvPolynomial (MatMulVar p q r) K := fun t =>
      ∑ jk : Fin q × Fin r, D.mid t (finProdFinEquiv jk) • MvPolynomial.X (Sum.inr jk)
    have hgh_mem : ∀ t : Fin s,
        g t * h t ∈ Submodule.span K (Set.range fun idx : Fin (2 * s) => linForm (a idx) ^ 2) := by
      intro t
      let idx1 : Fin (2 * s) := ⟨t.1, by omega⟩
      let idx2 : Fin (2 * s) := ⟨s + t.1, by omega⟩
      have hlin1 : linForm (a idx1) = g t + h t := by
        unfold linForm; rw [Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun ij _ => by simp [a, idx1, t.2]
        · refine Finset.sum_congr rfl fun jk _ => by simp [a, idx1, t.2]
      have hlin2 : linForm (a idx2) = g t - h t := by
        unfold linForm; rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun ij _ => by
            have hnot : ¬ (s + t.1 < s) := by omega
            have hsub : s + t.1 - s = t.1 := by omega
            simp [a, idx2, hnot, hsub]
        · refine Finset.sum_congr rfl fun jk _ => by
            have hnot : ¬ (s + t.1 < s) := by omega
            have hsub : s + t.1 - s = t.1 := by omega
            simp [a, idx2, hnot, hsub]
      have h4ne : (4 : K) ≠ 0 := by norm_num
      have hpol : g t * h t = (4 : K)⁻¹ • (linForm (a idx1) ^ 2 - linForm (a idx2) ^ 2) := by
        rw [hlin1, hlin2]
        have hsq : (g t + h t) ^ 2 - (g t - h t) ^ 2 = (4 : K) • (g t * h t) := by
          rw [MvPolynomial.smul_eq_C_mul, show (4 : K) = (2 + 2 : K) by norm_num, map_add,
            show (2 : K) = (1 + 1 : K) by norm_num, map_add, map_one]
          ring
        rw [hsq, smul_smul, inv_mul_cancel₀ h4ne, one_smul]
      rw [hpol]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨idx1, rfl⟩) (Submodule.subset_span ⟨idx2, rfl⟩))
    have hdecomp : matMulEntryPoly K p q r i k =
        ∑ t : Fin s, D.right t (finProdFinEquiv (i, k)) • (g t * h t) := by
      have hexp : ∑ t : Fin s, D.right t (finProdFinEquiv (i, k)) • (g t * h t) =
          ∑ ij : Fin p × Fin q, ∑ jk : Fin q × Fin r,
            (∑ t : Fin s, D.left t (finProdFinEquiv ij) * D.mid t (finProdFinEquiv jk) *
              D.right t (finProdFinEquiv (i, k))) •
              (MvPolynomial.X (Sum.inl ij) * MvPolynomial.X (Sum.inr jk) :
                MvPolynomial (MatMulVar p q r) K) := by
        have hterm : ∀ t : Fin s,
            D.right t (finProdFinEquiv (i, k)) • (g t * h t) =
              ∑ ij : Fin p × Fin q, ∑ jk : Fin q × Fin r,
                (D.left t (finProdFinEquiv ij) * D.mid t (finProdFinEquiv jk) *
                  D.right t (finProdFinEquiv (i, k))) •
                  (MvPolynomial.X (Sum.inl ij) * MvPolynomial.X (Sum.inr jk) :
                    MvPolynomial (MatMulVar p q r) K) := by
          intro t
          dsimp only [g, h]
          rw [Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ij _ => ?_
          rw [Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun jk _ => ?_
          rw [smul_mul_smul_comm, smul_smul]; congr 1; ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jk _ => by rw [Finset.sum_smul]
      rw [hexp]
      have hmat : ∀ (ij : Fin p × Fin q) (jk : Fin q × Fin r),
          (∑ t : Fin s, D.left t (finProdFinEquiv ij) * D.mid t (finProdFinEquiv jk) *
            D.right t (finProdFinEquiv (i, k))) =
          if ij.1 = i ∧ ij.2 = jk.1 ∧ jk.2 = k then 1 else 0 := fun ij jk => by
        rw [← D.decomp (finProdFinEquiv ij) (finProdFinEquiv jk) (finProdFinEquiv (i, k))]
        simp [matMulTensor]
      simp_rw [hmat]
      unfold matMulEntryPoly
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'; simp [hk']
          · intro hm; exact absurd (Finset.mem_univ k) hm
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun k' _ => by simp [hj'.symm]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun jk _ => by simp [hi']
      · intro hm; exact absurd (Finset.mem_univ i) hm
    change matMulEntryPoly K p q r i k ∈ _
    rw [hdecomp]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hgh_mem t)
  · -- Lower bound `tr(T) ≤ r(W)` by extracting mixed `x_{i,j} y_{j',k}` coefficients
    let s := waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r)
    obtain ⟨a, hspan⟩ := hasWaringRankLe_waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r)
    have hex : ∀ ik : Fin p × Fin r, ∃ c : Fin s → K,
        ∑ t : Fin s, c t • linForm (a t) ^ 2 = matMulEntryPoly K p q r ik.1 ik.2 := fun ik => by
      obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (hspan (Submodule.subset_span ⟨ik, rfl⟩))
      refine ⟨fun t => l t, ?_⟩
      rw [Finsupp.sum_fintype l (fun i c => c • linForm (a i) ^ 2) (fun _ => zero_smul _ _)] at hl
      exact hl
    choose c hc using hex
    rw [bilinearRank_le_iff]
    refine ⟨⟨fun t idxA => 2 * a t (Sum.inl (finProdFinEquiv.symm idxA)),
      fun t idxB => a t (Sum.inr (finProdFinEquiv.symm idxB)),
      fun t idxC => c (finProdFinEquiv.symm idxC) t, fun idxA idxB idxC => ?_⟩⟩
    let pA := finProdFinEquiv.symm idxA
    let pB := finProdFinEquiv.symm idxB
    let pC := finProdFinEquiv.symm idxC
    let μ : MatMulVar p q r →₀ ℕ :=
      Finsupp.single (Sum.inl pA) 1 + Finsupp.single (Sum.inr pB) 1
    have hcoeff := congrArg (fun f : MvPolynomial (MatMulVar p q r) K => f.coeff μ) (hc pC)
    have hL : (∑ t : Fin s, c pC t • linForm (a t) ^ 2).coeff μ =
        ∑ t : Fin s, (2 * a t (Sum.inl pA)) * a t (Sum.inr pB) * c pC t := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_linForm_sq_of_ne (a t) (by simp)]
      ring
    have hR : (matMulEntryPoly K p q r pC.1 pC.2).coeff μ = matMulTensor K p q r idxA idxB idxC := by
      unfold matMulEntryPoly matMulTensor
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ j : Fin q,
          (MvPolynomial.X (Sum.inl (pC.1, j)) * MvPolynomial.X (Sum.inr (j, pC.2)) :
            MvPolynomial (MatMulVar p q r) K).coeff μ =
          if pA.1 = pC.1 ∧ pA.2 = j ∧ j = pB.1 ∧ pB.2 = pC.2 then 1 else 0 := by
        intro j
        rw [coeff_X_mul_X']
        have hiff : Finsupp.single (Sum.inl (pC.1, j) : MatMulVar p q r) 1 +
              Finsupp.single (Sum.inr (j, pC.2) : MatMulVar p q r) 1 = μ ↔
            pA.1 = pC.1 ∧ pA.2 = j ∧ j = pB.1 ∧ pB.2 = pC.2 := by
          constructor
          · intro heq
            have h1 := congrArg (fun f : MatMulVar p q r →₀ ℕ => f (Sum.inl (pC.1, j))) heq
            have h2 := congrArg (fun f : MatMulVar p q r →₀ ℕ => f (Sum.inr (j, pC.2))) heq
            simp only [μ, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
              add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
            have hpA : pA = (pC.1, j) := by
              by_contra hne; simp [hne] at h1
            have hpB : pB = (j, pC.2) := by
              by_contra hne; simp [hne] at h2
            exact ⟨congrArg Prod.fst hpA, congrArg Prod.snd hpA, (congrArg Prod.fst hpB).symm,
              congrArg Prod.snd hpB⟩
          · rintro ⟨h1, h2, h3, h4⟩
            have hpA : (pC.1, j) = pA := Prod.ext h1.symm h2.symm
            have hpB : (j, pC.2) = pB := Prod.ext h3 h4.symm
            rw [hpA, hpB]
        by_cases hcond : pA.1 = pC.1 ∧ pA.2 = j ∧ j = pB.1 ∧ pB.2 = pC.2
        · rw [ite_pos' (hiff.mpr hcond), ite_pos' hcond]
        · rw [ite_neg' (fun h => hcond (hiff.mp h)), ite_neg' hcond]
      simp_rw [hterm]
      by_cases hcond : pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2
      · rw [ite_pos' hcond, Finset.sum_eq_single pA.2]
        · simp [hcond]
        · intro j _ hj; simp [hj.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_neg' hcond]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_neg' (fun ⟨h1, h2, h3, h4⟩ => hcond ⟨h1, h2.trans h3, h4⟩)]
    rw [hL, hR] at hcoeff
    exact hcoeff.symm

/-- Exact total differential dimension of `matMulQuadSpace K p q r` (`1 ≤ p, q, r`):
`dim Diff(W_{p,q,r}) = p * q + q * r + p * r + 1`. -/
theorem finrank_diffSpaceTotal_matMulQuadSpace (K : Type*) [Field K]
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    Module.finrank K (diffSpaceTotal K (matMulQuadSpace K p q r)) = p * q + q * r + p * r + 1 := by
  let i₀ : Fin p := ⟨0, by omega⟩
  let j₀ : Fin q := ⟨0, by omega⟩
  let k₀ : Fin r := ⟨0, by omega⟩
  -- Degree-2 part equals `matMulQuadSpace` of dimension `p * r`
  have hdeg2 : diffDegSpace K (matMulQuadSpace K p q r) 2 = matMulQuadSpace K p q r := by
    apply le_antisymm
    · intro f ⟨hf_tot, hf_hom⟩
      have hcomp : f = MvPolynomial.homogeneousComponent 2 f :=
        (homogeneousComponent_eq_self' ((MvPolynomial.mem_homogeneousSubmodule 2 f).mp hf_hom)).symm
      rw [hcomp]
      have hle : diffSpaceTotal K (matMulQuadSpace K p q r) ≤
          (matMulQuadSpace K p q r).comap (MvPolynomial.homogeneousComponent 2) := by
        refine iSup_le fun g => ?_
        rintro _ ⟨u, hu, rfl⟩
        change MvPolynomial.homogeneousComponent 2 (diffAction g u) ∈ matMulQuadSpace K p q r
        have huhom : u.IsHomogeneous 2 :=
          (MvPolynomial.mem_homogeneousSubmodule 2 u).mp
            (matMulQuadSpace_le_homogeneousSubmodule K p q r hu)
        have heq : MvPolynomial.homogeneousComponent 2 (diffAction g u) = (g.coeff 0) • u := by
          ext γ
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_smul, smul_eq_mul]
          by_cases hγ : γ.degree = 2
          · rw [ite_pos' hγ, coeff_diffAction_homogeneousComponent huhom g γ, ite_pos' (by omega)]
            have h0 : 2 - γ.degree = 0 := by omega
            rw [h0]
            have hC : MvPolynomial.homogeneousComponent 0 g = MvPolynomial.C (g.coeff 0) := by
              ext μ
              rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
              by_cases hμ : μ = 0
              · subst hμ; simp
              · rw [ite_neg' (Ne.symm hμ)]
                have hpos : μ.degree ≠ 0 := by
                  intro h0'
                  apply hμ; ext x
                  by_contra hx0
                  have hle := Finset.single_le_sum (f := fun y => μ y) (fun _ _ => Nat.zero_le _)
                    (Finsupp.mem_support_iff.mpr hx0)
                  change ∑ y ∈ μ.support, μ y = 0 at h0'
                  have : 1 ≤ μ x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
                  omega
                rw [ite_neg' hpos]
            rw [hC, diffAction_C_left, MvPolynomial.coeff_smul, smul_eq_mul]
          · rw [ite_neg' hγ]; symm
            by_cases hu0 : u.coeff γ = 0
            · rw [hu0, mul_zero]
            · exact absurd ((weight_one_eq_degree γ).symm.trans (huhom hu0)) hγ
        rw [heq]; exact Submodule.smul_mem _ _ hu
      exact hle hf_tot
    · intro f hf
      refine ⟨le_iSup (fun g => (matMulQuadSpace K p q r).map (diffActionLinear g)) 1
        ⟨f, hf, diffAction_one_left f⟩, matMulQuadSpace_le_homogeneousSubmodule K p q r hf⟩
  have hli2 : LinearIndependent K
      (fun ik : Fin p × Fin r => matMulEntryPoly K p q r ik.1 ik.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨i, k⟩
    let μ : MatMulVar p q r →₀ ℕ :=
      Finsupp.single (Sum.inl (i, j₀)) 1 + Finsupp.single (Sum.inr (j₀, k)) 1
    have h := congrArg (fun f : MvPolynomial (MatMulVar p q r) K => f.coeff μ) hc
    rw [MvPolynomial.coeff_sum] at h
    have hcoeff : ∀ ik : Fin p × Fin r,
        (matMulEntryPoly K p q r ik.1 ik.2).coeff μ = if ik = (i, k) then 1 else 0 := by
      rintro ⟨i', k'⟩
      unfold matMulEntryPoly
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ j : Fin q,
          (MvPolynomial.X (Sum.inl (i', j)) * MvPolynomial.X (Sum.inr (j, k')) :
            MvPolynomial (MatMulVar p q r) K).coeff μ =
          if i' = i ∧ j = j₀ ∧ k' = k then 1 else 0 := by
        intro j
        rw [coeff_X_mul_X']
        have hiff : Finsupp.single (Sum.inl (i', j) : MatMulVar p q r) 1 +
              Finsupp.single (Sum.inr (j, k') : MatMulVar p q r) 1 = μ ↔
            i' = i ∧ j = j₀ ∧ k' = k := by
          constructor
          · intro heq
            have h1 := congrArg (fun f : MatMulVar p q r →₀ ℕ => f (Sum.inl (i, j₀))) heq
            have h2 := congrArg (fun f : MatMulVar p q r →₀ ℕ => f (Sum.inr (j₀, k))) heq
            simp only [μ, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
              add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
            have ha : i' = i ∧ j = j₀ := by by_contra hne; simp [hne] at h1
            have hb : j = j₀ ∧ k' = k := by by_contra hne; simp [hne] at h2
            exact ⟨ha.1, ha.2, hb.2⟩
          · rintro ⟨rfl, rfl, rfl⟩; rfl
        by_cases hc : i' = i ∧ j = j₀ ∧ k' = k
        · rw [ite_pos' (hiff.mpr hc), ite_pos' hc]
        · rw [ite_neg' (fun h => hc (hiff.mp h)), ite_neg' hc]
      simp_rw [hterm]
      by_cases hik : (i', k') = (i, k)
      · rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
        rw [ite_pos' rfl, Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · rw [ite_neg' hik]
        refine Finset.sum_eq_zero fun j _ =>
          ite_neg' fun ⟨h1, _, h3⟩ => hik (Prod.ext h1 h3)
    have h0 : ∑ ik : Fin p × Fin r, c ik * (if ik = (i, k) then (1 : K) else 0) = 0 := by
      have h' : ∑ ik : Fin p × Fin r, (c ik • matMulEntryPoly K p q r ik.1 ik.2).coeff μ = 0 := by
        rw [coeff_zero'] at h; exact h
      have hsum : ∑ ik : Fin p × Fin r, c ik * (if ik = (i, k) then (1 : K) else 0) =
          ∑ ik : Fin p × Fin r, (c ik • matMulEntryPoly K p q r ik.1 ik.2).coeff μ :=
        Finset.sum_congr rfl fun ik _ => by
          rcases ik with ⟨i', k'⟩
          rw [MvPolynomial.coeff_smul, smul_eq_mul, hcoeff (i', k')]
      exact hsum.trans h'
    rw [Finset.sum_eq_single (i, k)] at h0
    · simpa using h0
    · intro ik _ hik; simp [hik]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfin2 : Module.finrank K (diffDegSpace K (matMulQuadSpace K p q r) 2) = p * r := by
    rw [hdeg2, matMulQuadSpace, finrank_span_eq_card hli2, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  -- Degree-1 part equals `span {X v | v}` of dimension `p * q + q * r`
  have hpderiv_inr : ∀ (i : Fin p) (j : Fin q) (k : Fin r),
      MvPolynomial.pderiv (Sum.inr (j, k)) (matMulEntryPoly K p q r i k) =
        MvPolynomial.X (Sum.inl (i, j)) := by
    intro i j k; unfold matMulEntryPoly; rw [map_sum, Finset.sum_eq_single j]
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp),
        MvPolynomial.pderiv_X_self]; ring
    · intro j' _ hj'
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp),
        MvPolynomial.pderiv_X_of_ne (by simp [hj'])]; ring
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hpderiv_inl : ∀ (i : Fin p) (j : Fin q) (k : Fin r),
      MvPolynomial.pderiv (Sum.inl (i, j)) (matMulEntryPoly K p q r i k) =
        MvPolynomial.X (Sum.inr (j, k)) := by
    intro i j k; unfold matMulEntryPoly; rw [map_sum, Finset.sum_eq_single j]
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by simp)]; ring
    · intro j' _ hj'
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp [hj']),
        MvPolynomial.pderiv_X_of_ne (by simp)]; ring
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hdeg1 : diffDegSpace K (matMulQuadSpace K p q r) 1 =
      Submodule.span K (Set.range fun v : MatMulVar p q r => (MvPolynomial.X v : MvPolynomial _ K)) := by
    apply le_antisymm
    · intro f hf
      have htop : Submodule.span K
          (Set.range fun v : MatMulVar p q r =>
            (⟨MvPolynomial.X v, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
              (MvPolynomial.isHomogeneous_X K v)⟩ :
              MvPolynomial.homogeneousSubmodule (MatMulVar p q r) K 1)) = ⊤ :=
        span_eq_top_of_mem_X fun v => Submodule.subset_span ⟨v, rfl⟩
      have hmem : (⟨f, hf.2⟩ : MvPolynomial.homogeneousSubmodule (MatMulVar p q r) K 1) ∈
          (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule (MatMulVar p q r) K 1)) := trivial
      rw [← htop] at hmem
      have hmap : f ∈ (Submodule.span K _).map (Submodule.subtype _) :=
        Submodule.mem_map_of_mem hmem
      rw [Submodule.map_span] at hmap
      have hrg : (Submodule.subtype _) '' (Set.range fun v : MatMulVar p q r =>
          (⟨MvPolynomial.X v, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
            (MvPolynomial.isHomogeneous_X K v)⟩ :
            MvPolynomial.homogeneousSubmodule (MatMulVar p q r) K 1)) =
          Set.range fun v : MatMulVar p q r => (MvPolynomial.X v : MvPolynomial _ K) := by
        ext x
        constructor
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
        · rintro ⟨v, rfl⟩
          exact ⟨⟨MvPolynomial.X v, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
            (MvPolynomial.isHomogeneous_X K v)⟩, ⟨v, rfl⟩, rfl⟩
      rwa [hrg] at hmap
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      refine ⟨?_, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K v)⟩
      rcases v with ⟨i, j⟩ | ⟨j, k⟩
      · exact le_iSup (fun g => (matMulQuadSpace K p q r).map (diffActionLinear g))
          (MvPolynomial.X (Sum.inr (j, k₀)))
          ⟨matMulEntryPoly K p q r i k₀, Submodule.subset_span ⟨(i, k₀), rfl⟩, by
            change diffAction (MvPolynomial.X (Sum.inr (j, k₀))) (matMulEntryPoly K p q r i k₀) = _
            rw [diffAction_X_eq_pderiv, hpderiv_inr]⟩
      · exact le_iSup (fun g => (matMulQuadSpace K p q r).map (diffActionLinear g))
          (MvPolynomial.X (Sum.inl (i₀, j)))
          ⟨matMulEntryPoly K p q r i₀ k, Submodule.subset_span ⟨(i₀, k), rfl⟩, by
            change diffAction (MvPolynomial.X (Sum.inl (i₀, j))) (matMulEntryPoly K p q r i₀ k) = _
            rw [diffAction_X_eq_pderiv, hpderiv_inl]⟩
  have hli1 : LinearIndependent K
      (fun v : MatMulVar p q r => (MvPolynomial.X v : MvPolynomial (MatMulVar p q r) K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    have h := congrArg (fun f : MvPolynomial (MatMulVar p q r) K => f.coeff (Finsupp.single v 1)) hc
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single v] at h
    · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_X] using h
    · intro w _ hwv
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X,
        ite_neg' (fun heq => hwv ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)),
        smul_zero]
    · intro hm; exact absurd (Finset.mem_univ v) hm
  have hfin1 : Module.finrank K (diffDegSpace K (matMulQuadSpace K p q r) 1) = p * q + q * r := by
    rw [hdeg1, finrank_span_eq_card hli1, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  -- Degree-0 part equals `K ∙ 1` of dimension `1`
  have hdeg0 : diffDegSpace K (matMulQuadSpace K p q r) 0 =
      Submodule.span K ({(1 : MvPolynomial (MatMulVar p q r) K)} : Set _) := by
    apply le_antisymm
    · intro f ⟨_, hf0⟩
      have hfC : f = (f.coeff 0) • (1 : MvPolynomial (MatMulVar p q r) K) := by
        ext μ
        rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_one]
        by_cases hμ : μ = 0
        · subst hμ; simp
        · rw [ite_neg' (Ne.symm hμ), mul_zero]
          by_contra hne
          have hdeg : μ.degree = 0 :=
            (weight_one_eq_degree μ).symm.trans ((MvPolynomial.mem_homogeneousSubmodule 0 f).mp hf0 hne)
          apply hμ; ext x; by_contra hx0
          have hle := Finset.single_le_sum (f := fun y => μ y) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hx0)
          change ∑ y ∈ μ.support, μ y = 0 at hdeg
          have : 1 ≤ μ x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
          omega
      rw [hfC]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨?_, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_one _ _)⟩
      have h1 : diffAction
          (MvPolynomial.X (Sum.inl (i₀, j₀)) * MvPolynomial.X (Sum.inr (j₀, k₀)))
          (matMulEntryPoly K p q r i₀ k₀) = 1 := by
        rw [diffAction_mul, diffAction_X_eq_pderiv, diffAction_X_eq_pderiv, hpderiv_inr,
          MvPolynomial.pderiv_X_self]
      exact le_iSup (fun g => (matMulQuadSpace K p q r).map (diffActionLinear g)) _
        ⟨matMulEntryPoly K p q r i₀ k₀, Submodule.subset_span ⟨(i₀, k₀), rfl⟩, h1⟩
  have hfin0 : Module.finrank K (diffDegSpace K (matMulQuadSpace K p q r) 0) = 1 := by
    rw [hdeg0, finrank_span_singleton (one_ne_zero : (1 : MvPolynomial (MatMulVar p q r) K) ≠ 0)]
  rw [(finrank_diffSpaceTotal K (matMulQuadSpace_le_homogeneousSubmodule K p q r)).2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hfin0, hfin1, hfin2]
  omega

/-- Exact differential dimension of `D W_{p,q,r}` for `D = X (inl (0,0)) + X (inr (0,0))`
(`1 ≤ p, q, r`): `dim Diff(D W_{p,q,r}) = p + r`. -/
theorem finrank_diffSpaceTotal_deriv_matMulQuadSpace (K : Type*) [Field K]
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    let i₀ : Fin p := ⟨0, by omega⟩
    let j₀ : Fin q := ⟨0, by omega⟩
    let k₀ : Fin r := ⟨0, by omega⟩
    let D : MvPolynomial (MatMulVar p q r) K :=
      MvPolynomial.X (Sum.inl (i₀, j₀)) + MvPolynomial.X (Sum.inr (j₀, k₀))
    Module.finrank K (diffSpaceTotal K (diffImage K D (matMulQuadSpace K p q r))) = p + r := by
  intro i₀ j₀ k₀ D
  have hDW_hom : diffImage K D (matMulQuadSpace K p q r) ≤
      MvPolynomial.homogeneousSubmodule (MatMulVar p q r) K 1 := by
    rw [diffImage, Submodule.map_le_iff_le_comap, matMulQuadSpace, Submodule.span_le]
    rintro _ ⟨⟨i, k⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change (diffAction D (matMulEntryPoly K p q r i k)).IsHomogeneous 1
    have hDhom : D.IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X K _).add (MvPolynomial.isHomogeneous_X K _)
    exact diffAction_isHomogeneous hDhom (matMulEntryPoly_isHomogeneous K p q r i k) (by omega)
  have hact : ∀ (i : Fin p) (k : Fin r),
      diffAction D (matMulEntryPoly K p q r i k) =
        (if i = i₀ then MvPolynomial.X (Sum.inr (j₀, k)) else 0) +
        (if k = k₀ then MvPolynomial.X (Sum.inl (i, j₀)) else 0) := by
    intro i k
    dsimp only [D]
    rw [diffAction_add_left, diffAction_X_eq_pderiv, diffAction_X_eq_pderiv]
    have h1 : MvPolynomial.pderiv (Sum.inl (i₀, j₀)) (matMulEntryPoly K p q r i k) =
        if i = i₀ then MvPolynomial.X (Sum.inr (j₀, k)) else 0 := by
      unfold matMulEntryPoly; rw [map_sum]
      by_cases hi : i = i₀
      · subst hi; rw [ite_pos' rfl, Finset.sum_eq_single j₀]
        · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne (by simp)]; ring
        · intro j _ hj
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp [hj]),
            MvPolynomial.pderiv_X_of_ne (by simp)]; ring
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · rw [ite_neg' hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp [hi]),
          MvPolynomial.pderiv_X_of_ne (by simp)]; ring
    have h2 : MvPolynomial.pderiv (Sum.inr (j₀, k₀)) (matMulEntryPoly K p q r i k) =
        if k = k₀ then MvPolynomial.X (Sum.inl (i, j₀)) else 0 := by
      unfold matMulEntryPoly; rw [map_sum]
      by_cases hk : k = k₀
      · subst hk; rw [ite_pos' rfl, Finset.sum_eq_single j₀]
        · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp),
            MvPolynomial.pderiv_X_self]; ring
        · intro j _ hj
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp),
            MvPolynomial.pderiv_X_of_ne (by simp [hj])]; ring
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · rw [ite_neg' hk]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp),
          MvPolynomial.pderiv_X_of_ne (by simp [hk])]; ring
    rw [h1, h2]
  -- Explicit `(p + r - 1)`-element basis of `diffImage K D (matMulQuadSpace K p q r)`
  let idxB := Unit ⊕ { i : Fin p // i ≠ i₀ } ⊕ { k : Fin r // k ≠ k₀ }
  let basisB : idxB → MvPolynomial (MatMulVar p q r) K := fun x =>
    match x with
    | Sum.inl () => MvPolynomial.X (Sum.inl (i₀, j₀)) + MvPolynomial.X (Sum.inr (j₀, k₀))
    | Sum.inr (Sum.inl i) => MvPolynomial.X (Sum.inl (i.1, j₀))
    | Sum.inr (Sum.inr k) => MvPolynomial.X (Sum.inr (j₀, k.1))
  have hDW_eq : diffImage K D (matMulQuadSpace K p q r) =
      Submodule.span K (Set.range basisB) := by
    apply le_antisymm
    · rw [diffImage, Submodule.map_le_iff_le_comap, matMulQuadSpace, Submodule.span_le]
      rintro _ ⟨⟨i, k⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change diffAction D (matMulEntryPoly K p q r i k) ∈ _
      rw [hact i k]
      by_cases hi : i = i₀
      · by_cases hk : k = k₀
        · subst hi; subst hk
          rw [ite_pos' rfl, ite_pos' rfl, add_comm]
          exact Submodule.subset_span ⟨Sum.inl (), rfl⟩
        · subst hi; rw [ite_pos' rfl, ite_neg' hk, add_zero]
          exact Submodule.subset_span ⟨Sum.inr (Sum.inr ⟨k, hk⟩), rfl⟩
      · by_cases hk : k = k₀
        · subst hk; rw [ite_neg' hi, ite_pos' rfl, zero_add]
          exact Submodule.subset_span ⟨Sum.inr (Sum.inl ⟨i, hi⟩), rfl⟩
        · rw [ite_neg' hi, ite_neg' hk, add_zero]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rcases x with ⟨⟩ | (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact ⟨matMulEntryPoly K p q r i₀ k₀, Submodule.subset_span ⟨(i₀, k₀), rfl⟩, by
          change diffAction D (matMulEntryPoly K p q r i₀ k₀) = _
          rw [hact, ite_pos' rfl, ite_pos' rfl, add_comm]⟩
      · exact ⟨matMulEntryPoly K p q r i k₀, Submodule.subset_span ⟨(i, k₀), rfl⟩, by
          change diffAction D (matMulEntryPoly K p q r i k₀) = _
          rw [hact, ite_neg' hi, ite_pos' rfl, zero_add]⟩
      · exact ⟨matMulEntryPoly K p q r i₀ k, Submodule.subset_span ⟨(i₀, k), rfl⟩, by
          change diffAction D (matMulEntryPoly K p q r i₀ k) = _
          rw [hact, ite_pos' rfl, ite_neg' hk, add_zero]⟩
  have hliB : LinearIndependent K basisB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    let target : idxB → MatMulVar p q r := fun y =>
      match y with
      | Sum.inl () => Sum.inl (i₀, j₀)
      | Sum.inr (Sum.inl i) => Sum.inl (i.1, j₀)
      | Sum.inr (Sum.inr k) => Sum.inr (j₀, k.1)
    have hcoeffX : ∀ u v : MatMulVar p q r,
        (MvPolynomial.X u : MvPolynomial (MatMulVar p q r) K).coeff (Finsupp.single v 1) =
          if u = v then 1 else 0 := fun u v => by
      rw [MvPolynomial.coeff_X]
      by_cases huv : u = v
      · subst huv; rw [ite_pos' rfl, ite_pos' rfl]
      · rw [ite_neg' huv, ite_neg' (fun h => huv ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp h))]
    have hcoeff : ∀ y : idxB,
        (basisB y).coeff (Finsupp.single (target x) 1) = if y = x then 1 else 0 := by
      intro y
      rcases x with ⟨⟩ | (⟨i, hi⟩ | ⟨k, hk⟩) <;> rcases y with ⟨⟩ | (⟨i', hi'⟩ | ⟨k', hk'⟩)
      · dsimp only [basisB, target]; rw [coeff_add', hcoeffX, hcoeffX]; simp
      · dsimp only [basisB, target]; rw [hcoeffX]; simp [hi']
      · dsimp only [basisB, target]; rw [hcoeffX]; simp
      · dsimp only [basisB, target]; rw [coeff_add', hcoeffX, hcoeffX]; simp [hi.symm]
      · dsimp only [basisB, target]; rw [hcoeffX]
        by_cases h : i' = i
        · subst h; simp
        · rw [ite_neg' (by intro heq; exact h (congrArg Prod.fst (Sum.inl.inj heq))),
            ite_neg' (by intro heq; exact h (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj heq))))]
      · dsimp only [basisB, target]; rw [hcoeffX]
        rw [ite_neg' (by simp), ite_neg' (by intro heq; cases heq)]
      · dsimp only [basisB, target]; rw [coeff_add', hcoeffX, hcoeffX]; simp [hk.symm]
      · dsimp only [basisB, target]; rw [hcoeffX]
        rw [ite_neg' (by simp), ite_neg' (by intro heq; cases heq)]
      · dsimp only [basisB, target]; rw [hcoeffX]
        by_cases h : k' = k
        · subst h; simp
        · rw [ite_neg' (by intro heq; exact h (congrArg Prod.snd (Sum.inr.inj heq))),
            ite_neg' (by intro heq; exact h (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj heq))))]
    have h := congrArg (fun f : MvPolynomial (MatMulVar p q r) K =>
      f.coeff (Finsupp.single (target x) 1)) hc
    rw [MvPolynomial.coeff_sum, coeff_zero'] at h
    have h0 : ∑ y : idxB, c y * (if y = x then (1 : K) else 0) = 0 := by
      have hsum : ∑ y : idxB, c y * (if y = x then (1 : K) else 0) =
          ∑ y : idxB, (c y • basisB y).coeff (Finsupp.single (target x) 1) :=
        Finset.sum_congr rfl fun y _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, hcoeff]
      exact hsum.trans h
    rw [Finset.sum_eq_single x] at h0
    · simpa using h0
    · intro y _ hyx; simp [hyx]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  -- Degree-1 part of `Diff(D W)` equals `D W`
  have hdeg1 : diffDegSpace K (diffImage K D (matMulQuadSpace K p q r)) 1 =
      diffImage K D (matMulQuadSpace K p q r) := by
    apply le_antisymm
    · intro f ⟨hf_tot, hf_hom⟩
      have hcomp : f = MvPolynomial.homogeneousComponent 1 f :=
        (homogeneousComponent_eq_self' ((MvPolynomial.mem_homogeneousSubmodule 1 f).mp hf_hom)).symm
      rw [hcomp]
      have hle : diffSpaceTotal K (diffImage K D (matMulQuadSpace K p q r)) ≤
          (diffImage K D (matMulQuadSpace K p q r)).comap (MvPolynomial.homogeneousComponent 1) := by
        refine iSup_le fun g => ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [Submodule.mem_comap]
        change MvPolynomial.homogeneousComponent 1 (diffAction g u) ∈ _
        have huhom : u.IsHomogeneous 1 :=
          (MvPolynomial.mem_homogeneousSubmodule 1 u).mp (hDW_hom hu)
        have heq : MvPolynomial.homogeneousComponent 1 (diffAction g u) = (g.coeff 0) • u := by
          ext γ
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_smul, smul_eq_mul]
          by_cases hγ : γ.degree = 1
          · rw [ite_pos' hγ, coeff_diffAction_homogeneousComponent huhom g γ, ite_pos' (by omega)]
            have h0 : 1 - γ.degree = 0 := by omega
            rw [h0]
            have hC : MvPolynomial.homogeneousComponent 0 g = MvPolynomial.C (g.coeff 0) := by
              ext μ; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
              by_cases hμ : μ = 0
              · subst hμ; simp
              · rw [ite_neg' (Ne.symm hμ)]
                have hpos : μ.degree ≠ 0 := by
                  intro h0'; apply hμ; ext x; by_contra hx0
                  have hle := Finset.single_le_sum (f := fun y => μ y) (fun _ _ => Nat.zero_le _)
                    (Finsupp.mem_support_iff.mpr hx0)
                  change ∑ y ∈ μ.support, μ y = 0 at h0'
                  have : 1 ≤ μ x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
                  omega
                rw [ite_neg' hpos]
            rw [hC, diffAction_C_left, MvPolynomial.coeff_smul, smul_eq_mul]
          · rw [ite_neg' hγ]; symm
            by_cases hu0 : u.coeff γ = 0
            · rw [hu0, mul_zero]
            · exact absurd ((weight_one_eq_degree γ).symm.trans (huhom hu0)) hγ
        rw [heq]; exact Submodule.smul_mem _ _ hu
      exact hle hf_tot
    · intro f hf
      refine ⟨le_iSup (fun g => (diffImage K D (matMulQuadSpace K p q r)).map (diffActionLinear g))
        1 ⟨f, hf, diffAction_one_left f⟩, hDW_hom hf⟩
  have hcardB : Fintype.card idxB = p + r - 1 := by
    dsimp only [idxB]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unique]
    have hcard_p : Fintype.card { i : Fin p // i ≠ i₀ } = p - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcard_r : Fintype.card { k : Fin r // k ≠ k₀ } = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard_p, hcard_r]; omega
  have hfin1 : Module.finrank K (diffDegSpace K (diffImage K D (matMulQuadSpace K p q r)) 1) =
      p + r - 1 := by
    rw [hdeg1, hDW_eq, finrank_span_eq_card hliB, hcardB]
  -- Degree-0 part of `Diff(D W)` equals `K ∙ 1` of dimension `1`
  have hdeg0 : diffDegSpace K (diffImage K D (matMulQuadSpace K p q r)) 0 =
      Submodule.span K ({(1 : MvPolynomial (MatMulVar p q r) K)} : Set _) := by
    apply le_antisymm
    · intro f ⟨_, hf0⟩
      have hfC : f = (f.coeff 0) • (1 : MvPolynomial (MatMulVar p q r) K) := by
        ext μ; rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_one]
        by_cases hμ : μ = 0
        · subst hμ; simp
        · rw [ite_neg' (Ne.symm hμ), mul_zero]
          by_contra hne
          have hdeg : μ.degree = 0 :=
            (weight_one_eq_degree μ).symm.trans ((MvPolynomial.mem_homogeneousSubmodule 0 f).mp hf0 hne)
          apply hμ; ext x; by_contra hx0
          have hle := Finset.single_le_sum (f := fun y => μ y) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hx0)
          change ∑ y ∈ μ.support, μ y = 0 at hdeg
          have : 1 ≤ μ x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx0)
          omega
      rw [hfC]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨?_, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_one _ _)⟩
      have hmemD : basisB (Sum.inl ()) ∈ diffImage K D (matMulQuadSpace K p q r) := by
        rw [hDW_eq]; exact Submodule.subset_span ⟨Sum.inl (), rfl⟩
      have h1 : diffAction (MvPolynomial.X (Sum.inl (i₀, j₀))) (basisB (Sum.inl ())) = 1 := by
        rw [diffAction_X_eq_pderiv]; dsimp only [basisB]
        rw [map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by simp), add_zero]
      exact le_iSup (fun g => (diffImage K D (matMulQuadSpace K p q r)).map (diffActionLinear g))
        (MvPolynomial.X (Sum.inl (i₀, j₀))) ⟨basisB (Sum.inl ()), hmemD, h1⟩
  have hfin0 : Module.finrank K (diffDegSpace K (diffImage K D (matMulQuadSpace K p q r)) 0) = 1 := by
    rw [hdeg0, finrank_span_singleton (one_ne_zero : (1 : MvPolynomial (MatMulVar p q r) K) ≠ 0)]
  rw [(finrank_diffSpaceTotal K hDW_hom).2, Finset.sum_range_succ, Finset.sum_range_one, hfin0, hfin1]
  omega

/-- Block-diagonal symmetry matrix on `MatMulVar p q r` induced by `(P, M, MInv, R)`:
sends `X ↦ P * X * M` and `Y ↦ MInv * Y * R`. -/
def matMulSymMat {p q r : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin p) R) (M MInv : Matrix (Fin q) (Fin q) R)
    (Q : Matrix (Fin r) (Fin r) R) :
    Matrix (MatMulVar p q r) (MatMulVar p q r) R :=
  Matrix.of fun u v =>
    match u, v with
    | Sum.inl a, Sum.inl b => matLRMatrix P M a b
    | Sum.inr a, Sum.inr b => matLRMatrix MInv Q a b
    | _, _ => 0

/-- Multiplication law for `matMulSymMat`. -/
theorem matMulSymMat_mul {p q r : ℕ} {R : Type*} [CommRing R]
    (P₁ P₂ : Matrix (Fin p) (Fin p) R) (M₁ M₂ MInv₁ MInv₂ : Matrix (Fin q) (Fin q) R)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) R) :
    matMulSymMat P₁ M₁ MInv₁ Q₁ * matMulSymMat P₂ M₂ MInv₂ Q₂ =
      matMulSymMat (P₂ * P₁) (M₁ * M₂) (MInv₂ * MInv₁) (Q₁ * Q₂) := by
  apply Matrix.ext; intro u v
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases u with a | a <;> rcases v with b | b
  · simp only [matMulSymMat, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← Matrix.mul_apply, matLRMatrix_mul]
  · simp [matMulSymMat]
  · simp [matMulSymMat]
  · simp only [matMulSymMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [← Matrix.mul_apply, matLRMatrix_mul]

/-- `matMulSymMat 1 1 1 1 = 1`. -/
@[simp] theorem matMulSymMat_one {p q r : ℕ} {R : Type*} [CommRing R] :
    matMulSymMat (1 : Matrix (Fin p) (Fin p) R) (1 : Matrix (Fin q) (Fin q) R) 1
      (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  apply Matrix.ext; intro u v
  rcases u with a | a <;> rcases v with b | b
  · simp [matMulSymMat, Matrix.one_apply]
  · simp [matMulSymMat, Matrix.one_apply]
  · simp [matMulSymMat, Matrix.one_apply]
  · simp [matMulSymMat, Matrix.one_apply]

/-- `GL_p × GL_q × GL_r` invariance of `matMulQuadSpace K p q r`: whenever `M * MInv = 1`,
`actForm (matMulSymMat P M MInv Q)` preserves `matMulQuadSpace K p q r`. -/
theorem actForm_matMulSymMat_mem_matMulQuadSpace (K : Type*) [Field K] {p q r : ℕ}
    (P : Matrix (Fin p) (Fin p) K) {M MInv : Matrix (Fin q) (Fin q) K} (hM : M * MInv = 1)
    (Q : Matrix (Fin r) (Fin r) K) {f : MvPolynomial (MatMulVar p q r) K}
    (hf : f ∈ matMulQuadSpace K p q r) :
    actForm (matMulSymMat P M MInv Q) f ∈ matMulQuadSpace K p q r := by
  have hgen : ∀ (i : Fin p) (k : Fin r),
      actForm (matMulSymMat P M MInv Q) (matMulEntryPoly K p q r i k) =
        ∑ i' : Fin p, ∑ k' : Fin r, (P i i' * Q k' k) • matMulEntryPoly K p q r i' k' := by
    intro i k
    have hX : ∀ (a : Fin p) (b : Fin q),
        actForm (matMulSymMat P M MInv Q) (MvPolynomial.X (Sum.inl (a, b))) =
          ∑ i' : Fin p, ∑ s : Fin q, (P a i' * M s b) • MvPolynomial.X (Sum.inl (i', s)) := by
      intro a b
      rw [actForm_X, Fintype.sum_sum_type]
      have h0 : ∑ x : Fin q × Fin r,
          matMulSymMat P M MInv Q (Sum.inr x) (Sum.inl (a, b)) •
            (MvPolynomial.X (Sum.inr x) : MvPolynomial (MatMulVar p q r) K) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [matMulSymMat]
      rw [h0, add_zero, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun s _ => ?_
      simp [matMulSymMat, matLRMatrix]
    have hY : ∀ (b : Fin q) (c : Fin r),
        actForm (matMulSymMat P M MInv Q) (MvPolynomial.X (Sum.inr (b, c))) =
          ∑ t : Fin q, ∑ k' : Fin r, (MInv b t * Q k' c) • MvPolynomial.X (Sum.inr (t, k')) := by
      intro b c
      rw [actForm_X, Fintype.sum_sum_type]
      have h0 : ∑ x : Fin p × Fin q,
          matMulSymMat P M MInv Q (Sum.inl x) (Sum.inr (b, c)) •
            (MvPolynomial.X (Sum.inl x) : MvPolynomial (MatMulVar p q r) K) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [matMulSymMat]
      rw [h0, zero_add, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k' _ => ?_
      simp [matMulSymMat, matLRMatrix]
    unfold matMulEntryPoly
    rw [map_sum]
    have hexp : ∑ j : Fin q,
          actForm (matMulSymMat P M MInv Q)
            (MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k))) =
        ∑ i' : Fin p, ∑ k' : Fin r, ∑ s : Fin q, ∑ t : Fin q,
          (P i i' * Q k' k * (∑ j : Fin q, M s j * MInv j t)) •
            (MvPolynomial.X (Sum.inl (i', s)) * MvPolynomial.X (Sum.inr (t, k')) :
              MvPolynomial (MatMulVar p q r) K) := by
      have hstep1 : ∀ j : Fin q,
          actForm (matMulSymMat P M MInv Q)
            (MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k))) =
          ∑ i' : Fin p, ∑ k' : Fin r, ∑ s : Fin q, ∑ t : Fin q,
            (P i i' * Q k' k * (M s j * MInv j t)) •
              (MvPolynomial.X (Sum.inl (i', s)) * MvPolynomial.X (Sum.inr (t, k')) :
                MvPolynomial (MatMulVar p q r) K) := by
        intro j
        rw [map_mul, hX, hY, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [smul_mul_smul_comm]; congr 1; ring
      simp_rw [hstep1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
    rw [hexp]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s]
    · have hMs : ∑ j : Fin q, M s j * MInv j s = 1 := by
        rw [← Matrix.mul_apply, hM, Matrix.one_apply_eq]
      rw [hMs, mul_one]
    · intro t _ hts
      have hMt : ∑ j : Fin q, M s j * MInv j t = 0 := by
        rw [← Matrix.mul_apply, hM, Matrix.one_apply_ne hts.symm]
      rw [hMt, mul_zero, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  induction hf using Submodule.span_induction with
  | mem u hu =>
      rcases hu with ⟨⟨i, k⟩, rfl⟩
      rw [hgen i k]
      exact Submodule.sum_mem _ fun i' _ => Submodule.sum_mem _ fun k' _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i', k'), rfl⟩)
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- **Example 4.5 (`example4_5_matMul_lower_bound`):**
For all `1 ≤ p, q, r` and `[Field K] [CharZero K]`, the matrix multiplication linear series
`W_{p,q,r}` and tensor `matMulTensor K p q r` satisfy:
1. `p * q + q * r + p * r - p - r + 1 ≤ cr(W_{p,q,r}) ≤ sr(W_{p,q,r}) ≤ r(W_{p,q,r})`, and
2. `p * q + q * r + p * r - p - r + 1 ≤ 2 * bilinearRank (matMulTensor K p q r)`
   (equivalently `bilinearRank (matMulTensor K p q r) ≥ (pq + qr + pr - p - r + 1) / 2`). -/
theorem example4_5_matMul_lower_bound (K : Type*) [Field K] [CharZero K]
    {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (p * q + q * r + p * r + 1 - (p + r) ≤
        cactusRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ∧
      cactusRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ≤
        smoothableRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ∧
      smoothableRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K p q r) ≤
        waringRank (matMulQuadSpace_le_homogeneousSubmodule K p q r)) ∧
    p * q + q * r + p * r + 1 - (p + r) ≤ 2 * bilinearRank (matMulTensor K p q r) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  -- Zariski-open `GL_{p'+1} × GL_{q'+1} × GL_{r'+1}` family with parameter `τ = Unit ⊕ (p ⊕ q ⊕ q ⊕ r)`
  let τ := Unit ⊕ Fin (p' + 1) ⊕ Fin (q' + 1) ⊕ Fin (q' + 1) ⊕ Fin (r' + 1)
  let Q : MvPolynomial τ K := MvPolynomial.X (Sum.inl ())
  have hQ : Q ≠ 0 := MvPolynomial.X_ne_zero _
  let getLam : (τ → K) → K := fun t => t (Sum.inl ())
  let getU : (τ → K) → Fin (p' + 1) → K := fun t i => t (Sum.inr (Sum.inl i))
  let getV : (τ → K) → Fin (q' + 1) → K := fun t j => t (Sum.inr (Sum.inr (Sum.inl j)))
  let getW : (τ → K) → Fin (q' + 1) → K := fun t j => t (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
  let getZ : (τ → K) → Fin (r' + 1) → K := fun t k => t (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))
  let Pmat : (τ → K) → Matrix (Fin (p' + 1)) (Fin (p' + 1)) K :=
    fun t => (getLam t)⁻¹ • colShearMat 0 (-getU t)
  let PInvMat : (τ → K) → Matrix (Fin (p' + 1)) (Fin (p' + 1)) K :=
    fun t => (getLam t) • colShearMat 0 (getU t)
  let Mmat : (τ → K) → Matrix (Fin (q' + 1)) (Fin (q' + 1)) K :=
    fun t => colShearMat 0 (getW t) * rowShearMat 0 (-getV t)
  let MInvMat : (τ → K) → Matrix (Fin (q' + 1)) (Fin (q' + 1)) K :=
    fun t => rowShearMat 0 (getV t) * colShearMat 0 (-getW t)
  let Rmat : (τ → K) → Matrix (Fin (r' + 1)) (Fin (r' + 1)) K :=
    fun t => rowShearMat 0 (-getZ t)
  let RInvMat : (τ → K) → Matrix (Fin (r' + 1)) (Fin (r' + 1)) K :=
    fun t => rowShearMat 0 (getZ t)
  let φ : (τ → K) → Matrix (MatMulVar (p' + 1) (q' + 1) (r' + 1))
      (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K :=
    fun t => matMulSymMat (Pmat t) (Mmat t) (MInvMat t) (Rmat t)
  let φInv : (τ → K) → Matrix (MatMulVar (p' + 1) (q' + 1) (r' + 1))
      (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K :=
    fun t => matMulSymMat (PInvMat t) (MInvMat t) (Mmat t) (RInvMat t)
  have hM1 : ∀ t, Mmat t * MInvMat t = 1 := fun t => by
    dsimp only [Mmat, MInvMat]
    have hrow : rowShearMat 0 (-getV t) * rowShearMat 0 (getV t) = 1 := by
      rw [rowShearMat_mul, neg_add_cancel, rowShearMat, colShearMat_zero, Matrix.transpose_one]
    calc colShearMat 0 (getW t) * rowShearMat 0 (-getV t) *
          (rowShearMat 0 (getV t) * colShearMat 0 (-getW t))
        = colShearMat 0 (getW t) * (rowShearMat 0 (-getV t) * rowShearMat 0 (getV t)) *
            colShearMat 0 (-getW t) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hrow, Matrix.mul_one, colShearMat_mul_neg]
  have hM2 : ∀ t, MInvMat t * Mmat t = 1 := fun t => by
    dsimp only [Mmat, MInvMat]
    have hcol : colShearMat 0 (-getW t) * colShearMat 0 (getW t) = 1 := by
      rw [colShearMat_mul, neg_add_cancel, colShearMat_zero]
    calc rowShearMat 0 (getV t) * colShearMat 0 (-getW t) *
          (colShearMat 0 (getW t) * rowShearMat 0 (-getV t))
        = rowShearMat 0 (getV t) * (colShearMat 0 (-getW t) * colShearMat 0 (getW t)) *
            rowShearMat 0 (-getV t) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hcol, Matrix.mul_one, rowShearMat_mul_neg]
  have hR1 : ∀ t, RInvMat t * Rmat t = 1 := fun t => rowShearMat_mul_neg 0 (getZ t)
  have hR2 : ∀ t, Rmat t * RInvMat t = 1 := fun t => by
    dsimp only [Rmat, RInvMat]
    rw [rowShearMat_mul, neg_add_cancel, rowShearMat, colShearMat_zero, Matrix.transpose_one]
  have hP1 : ∀ t, MvPolynomial.eval t Q ≠ 0 → Pmat t * PInvMat t = 1 := fun t ht => by
    have hlam : getLam t ≠ 0 := by simpa [Q, getLam] using ht
    dsimp only [Pmat, PInvMat]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam, one_smul,
      colShearMat_mul, neg_add_cancel, colShearMat_zero]
  have hP2 : ∀ t, MvPolynomial.eval t Q ≠ 0 → PInvMat t * Pmat t = 1 := fun t ht => by
    have hlam : getLam t ≠ 0 := by simpa [Q, getLam] using ht
    dsimp only [Pmat, PInvMat]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      colShearMat_mul_neg]
  have hInv1 : ∀ t, MvPolynomial.eval t Q ≠ 0 → φInv t * φ t = 1 := fun t ht => by
    dsimp only [φ, φInv]
    rw [matMulSymMat_mul, hP1 t ht, hM2 t, hR1 t, matMulSymMat_one]
  have hInv2 : ∀ t, MvPolynomial.eval t Q ≠ 0 → φ t * φInv t = 1 := fun t ht => by
    dsimp only [φ, φInv]
    rw [matMulSymMat_mul, hP2 t ht, hM1 t, hR2 t, matMulSymMat_one]
  have hWinv : ∀ t, MvPolynomial.eval t Q ≠ 0 →
      ∀ f ∈ matMulQuadSpace K (p' + 1) (q' + 1) (r' + 1),
        actForm (φ t) f ∈ matMulQuadSpace K (p' + 1) (q' + 1) (r' + 1) ∧
        actForm (φInv t) f ∈ matMulQuadSpace K (p' + 1) (q' + 1) (r' + 1) := fun t _ f hf =>
    ⟨actForm_matMulSymMat_mem_matMulQuadSpace K _ (hM1 t) _ hf,
     actForm_matMulSymMat_mem_matMulQuadSpace K _ (hM2 t) _ hf⟩
  -- Explicit column-0 of `Mmat` and row-0 of `MInvMat`
  have hMmat_col0 : ∀ (t : τ → K) (j : Fin (q' + 1)),
      Mmat t j 0 = if j = 0 then 1 else getW t j := by
    intro t j
    dsimp only [Mmat]; rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (q' + 1))]
    · rw [colShearMat_apply, rowShearMat_apply]
      by_cases hj : j = 0 <;> simp [hj]
    · intro s _ hs; simp [rowShearMat_apply, hs]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hMInv_row0 : ∀ (t : τ → K) (j : Fin (q' + 1)),
      MInvMat t 0 j =
        if j = 0 then 1 - ∑ s ∈ Finset.univ.erase (0 : Fin (q' + 1)), getV t s * getW t s
        else getV t j := by
    intro t j
    dsimp only [MInvMat]; rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj; rw [ite_pos' rfl]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (q' + 1)))]
      have h0 : rowShearMat 0 (getV t) 0 0 * colShearMat 0 (-getW t) 0 0 = 1 := by
        simp [rowShearMat_apply, colShearMat_apply]
      rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs0 : s ≠ 0 := Finset.ne_of_mem_erase hs
      simp [rowShearMat_apply, colShearMat_apply, hs0, hs0.symm]
    · rw [ite_neg' hj, Finset.sum_eq_single j]
      · simp [rowShearMat_apply, colShearMat_apply, hj, Ne.symm hj]
      · intro s _ hs; simp [colShearMat_apply, hj, hs]
      · intro hm; exact absurd (Finset.mem_univ j) hm
  let D : MvPolynomial (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K :=
    MvPolynomial.X (Sum.inl (0, 0)) + MvPolynomial.X (Sum.inr (0, 0))
  have hDhom : D.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K _).add (MvPolynomial.isHomogeneous_X K _)
  let c : MatMulVar (p' + 1) (q' + 1) (r' + 1) → MvPolynomial τ K := fun x =>
    match x with
    | Sum.inl (i, j) =>
        MvPolynomial.X (Sum.inl ()) *
        (if i = 0 then 1 else MvPolynomial.X (Sum.inr (Sum.inl i))) *
        (if j = 0 then
          1 - ∑ s ∈ Finset.univ.erase (0 : Fin (q' + 1)),
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl s))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))
         else MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))))
    | Sum.inr (j, k) =>
        (if j = 0 then 1 else MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) *
        (if k = 0 then 1 else MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))
  have hOrbit : ∀ t, MvPolynomial.eval t Q ≠ 0 →
      actDual (φInv t) D = linForm (fun x => MvPolynomial.eval t (c x)) := fun t _ => by
    dsimp only [D]
    rw [map_add, actDual_X, actDual_X]
    unfold linForm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0L : ∑ x : Fin (q' + 1) × Fin (r' + 1),
        φInv t (Sum.inl (0, 0)) (Sum.inr x) •
          (MvPolynomial.X (Sum.inr x) : MvPolynomial (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [φInv, matMulSymMat]
    have h0R : ∑ x : Fin (p' + 1) × Fin (q' + 1),
        φInv t (Sum.inr (0, 0)) (Sum.inl x) •
          (MvPolynomial.X (Sum.inl x) : MvPolynomial (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [φInv, matMulSymMat]
    rw [h0L, h0R, add_zero, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      congr 1
      change matLRMatrix (PInvMat t) (MInvMat t) (0, 0) (i, j) = _
      simp only [matLRMatrix, Matrix.of_apply, PInvMat, Matrix.smul_apply, smul_eq_mul,
        hMInv_row0 t j, c, map_mul, MvPolynomial.eval_X]
      have hPij : colShearMat 0 (getU t) i 0 = if i = 0 then 1 else getU t i := by
        rw [colShearMat_apply]; by_cases hi : i = 0 <;> simp [hi]
      rw [hPij]
      have h1 : MvPolynomial.eval t (if i = 0 then (1 : MvPolynomial τ K) else
          MvPolynomial.X (Sum.inr (Sum.inl i))) = if i = 0 then 1 else getU t i := by
        by_cases hi : i = 0 <;> simp [hi, getU]
      have h2 : MvPolynomial.eval t (if j = 0 then
          1 - ∑ s ∈ Finset.univ.erase (0 : Fin (q' + 1)),
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl s))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))
          else MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) =
          if j = 0 then 1 - ∑ s ∈ Finset.univ.erase (0 : Fin (q' + 1)), getV t s * getW t s
          else getV t j := by
        by_cases hj : j = 0
        · rw [ite_pos' hj, ite_pos' hj, map_sub, map_one, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun s _ => by simp [getV, getW]
        · rw [ite_neg' hj, ite_neg' hj, MvPolynomial.eval_X]
      rw [h1, h2]
    · refine Finset.sum_congr rfl fun ⟨j, k⟩ _ => ?_
      congr 1
      change matLRMatrix (Mmat t) (RInvMat t) (0, 0) (j, k) = _
      simp only [matLRMatrix, Matrix.of_apply, hMmat_col0 t j, RInvMat, c, map_mul]
      have hRk : rowShearMat 0 (getZ t) 0 k = if k = 0 then 1 else getZ t k := by
        rw [rowShearMat_apply]; by_cases hk : k = 0 <;> simp [hk, Ne.symm]
      rw [hRk]
      congr 1
      · by_cases hj : j = 0 <;> simp [hj, getW]
      · by_cases hk : k = 0 <;> simp [hk, getZ]
  have hSpan : Submodule.span K
      { L : MvPolynomial.homogeneousSubmodule (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K 1 |
        ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun x => MvPolynomial.eval t (c x)) } = ⊤ := by
    let S : Set (MvPolynomial.homogeneousSubmodule (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K 1) :=
      { L | ∃ t : τ → K, MvPolynomial.eval t Q ≠ 0 ∧
          L.1 = linForm (fun x => MvPolynomial.eval t (c x)) }
    let mkT : K → (Fin (p' + 1) → K) → (Fin (q' + 1) → K) → (Fin (q' + 1) → K) →
        (Fin (r' + 1) → K) → (τ → K) := fun lam u v w z x =>
      match x with
      | Sum.inl () => lam
      | Sum.inr (Sum.inl i) => u i
      | Sum.inr (Sum.inr (Sum.inl j)) => v j
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => w j
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => z k
    let Lpt : K → (Fin (p' + 1) → K) → (Fin (q' + 1) → K) → (Fin (q' + 1) → K) →
        (Fin (r' + 1) → K) →
        MvPolynomial.homogeneousSubmodule (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K 1 :=
      fun lam u v w z => ⟨linForm (fun x => MvPolynomial.eval (mkT lam u v w z) (c x)),
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (linForm_isHomogeneous _)⟩
    have hmemL : ∀ (lam : K), lam ≠ 0 → ∀ u v w z, Lpt lam u v w z ∈ Submodule.span K S :=
      fun lam hlam u v w z => Submodule.subset_span ⟨mkT lam u v w z, by simpa [Q, mkT] using hlam, rfl⟩
    have h1ne : (1 : K) ≠ 0 := one_ne_zero
    have h2ne : (2 : K) ≠ 0 := by norm_num
    -- Isolate the `X`-block via `Lpt 2 u v 0 0 - Lpt 1 u v 0 0`
    have hXblock : ∀ (u : Fin (p' + 1) → K) (v : Fin (q' + 1) → K),
        (⟨∑ ij : Fin (p' + 1) × Fin (q' + 1),
            ((if ij.1 = 0 then 1 else u ij.1) * (if ij.2 = 0 then 1 else v ij.2)) •
              MvPolynomial.X (Sum.inl ij),
          (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.IsHomogeneous.sum _ _ _
            fun ij _ => by
              rw [← MvPolynomial.C_mul']
              simpa using (MvPolynomial.isHomogeneous_C _ _).mul
                (MvPolynomial.isHomogeneous_X K _))⟩ :
          MvPolynomial.homogeneousSubmodule (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K 1) ∈
        Submodule.span K S := by
      intro u v
      suffices heq : (⟨∑ ij : Fin (p' + 1) × Fin (q' + 1),
            ((if ij.1 = 0 then 1 else u ij.1) * (if ij.2 = 0 then 1 else v ij.2)) •
              MvPolynomial.X (Sum.inl ij),
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.IsHomogeneous.sum _ _ _
              fun ij _ => by
                rw [← MvPolynomial.C_mul']
                simpa using (MvPolynomial.isHomogeneous_C _ _).mul
                  (MvPolynomial.isHomogeneous_X K _))⟩ :
          MvPolynomial.homogeneousSubmodule (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K 1) =
          Lpt 2 u v 0 0 - Lpt 1 u v 0 0 by
        rw [heq]; exact Submodule.sub_mem _ (hmemL 2 h2ne u v 0 0) (hmemL 1 h1ne u v 0 0)
      apply Subtype.ext
      change _ = (Lpt 2 u v 0 0).1 - (Lpt 1 u v 0 0).1
      dsimp only [Lpt]; unfold linForm
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hYeq : ∑ jk : Fin (q' + 1) × Fin (r' + 1),
            MvPolynomial.eval (mkT 2 u v 0 0) (c (Sum.inr jk)) •
              (MvPolynomial.X (Sum.inr jk) : MvPolynomial (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K) =
          ∑ jk : Fin (q' + 1) × Fin (r' + 1),
            MvPolynomial.eval (mkT 1 u v 0 0) (c (Sum.inr jk)) •
              (MvPolynomial.X (Sum.inr jk) : MvPolynomial (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K) := by
        refine Finset.sum_congr rfl fun ⟨j, k⟩ _ => ?_
        congr 1; dsimp only [c]; rw [map_mul, map_mul]
        by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk, mkT]
      rw [hYeq, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      rw [← sub_smul]; congr 1
      dsimp only [c]; rw [map_mul, map_mul, map_mul, map_mul]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, mkT] <;> ring
    -- Isolate the `Y`-block via `2 • Lpt 1 0 0 w z - Lpt 2 0 0 w z`
    have hYblock : ∀ (w : Fin (q' + 1) → K) (z : Fin (r' + 1) → K),
        (⟨∑ jk : Fin (q' + 1) × Fin (r' + 1),
            ((if jk.1 = 0 then 1 else w jk.1) * (if jk.2 = 0 then 1 else z jk.2)) •
              MvPolynomial.X (Sum.inr jk),
          (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.IsHomogeneous.sum _ _ _
            fun jk _ => by
              rw [← MvPolynomial.C_mul']
              simpa using (MvPolynomial.isHomogeneous_C _ _).mul
                (MvPolynomial.isHomogeneous_X K _))⟩ :
          MvPolynomial.homogeneousSubmodule (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K 1) ∈
        Submodule.span K S := by
      intro w z
      suffices heq : (⟨∑ jk : Fin (q' + 1) × Fin (r' + 1),
            ((if jk.1 = 0 then 1 else w jk.1) * (if jk.2 = 0 then 1 else z jk.2)) •
              MvPolynomial.X (Sum.inr jk),
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.IsHomogeneous.sum _ _ _
              fun jk _ => by
                rw [← MvPolynomial.C_mul']
                simpa using (MvPolynomial.isHomogeneous_C _ _).mul
                  (MvPolynomial.isHomogeneous_X K _))⟩ :
          MvPolynomial.homogeneousSubmodule (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K 1) =
          (2 : K) • Lpt 1 0 0 w z - Lpt 2 0 0 w z by
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hmemL 1 h1ne 0 0 w z)) (hmemL 2 h2ne 0 0 w z)
      apply Subtype.ext
      change _ = (2 : K) • (Lpt 1 0 0 w z).1 - (Lpt 2 0 0 w z).1
      dsimp only [Lpt]; unfold linForm
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, smul_add]
      have hXcancel : (2 : K) • (∑ ij : Fin (p' + 1) × Fin (q' + 1),
            MvPolynomial.eval (mkT 1 0 0 w z) (c (Sum.inl ij)) •
              (MvPolynomial.X (Sum.inl ij) : MvPolynomial (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K)) =
          ∑ ij : Fin (p' + 1) × Fin (q' + 1),
            MvPolynomial.eval (mkT 2 0 0 w z) (c (Sum.inl ij)) •
              (MvPolynomial.X (Sum.inl ij) : MvPolynomial (MatMulVar (p' + 1) (q' + 1) (r' + 1)) K) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
        rw [smul_smul]; congr 1
        dsimp only [c]; rw [map_mul, map_mul, map_mul, map_mul]
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, mkT]
      rw [hXcancel, add_sub_add_left_eq_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ⟨j, k⟩ _ => ?_
      rw [smul_smul, ← sub_smul]; congr 1
      dsimp only [c]; rw [map_mul, map_mul]
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk, mkT] <;> ring
    have hXall := mem_submodule_X_of_bilinear_orbit Sum.inl hXblock
    have hYall := mem_submodule_X_of_bilinear_orbit Sum.inr hYblock
    refine span_eq_top_of_mem_X fun v => ?_
    rcases v with ij | jk
    · exact hXall ij
    · exact hYall jk
  have hmain := theorem3_3_invariant_rank_bound (by omega : 1 ≤ 2)
    (matMulQuadSpace_le_homogeneousSubmodule K (p' + 1) (q' + 1) (r' + 1))
    hQ φ φInv hInv1 hInv2 hWinv hDhom c hOrbit hSpan
  have hdimW := finrank_diffSpaceTotal_matMulQuadSpace K (Nat.succ_pos p') (Nat.succ_pos q')
    (Nat.succ_pos r')
  have hdimD : Module.finrank K
      (diffSpaceTotal K (diffImage K D (matMulQuadSpace K (p' + 1) (q' + 1) (r' + 1)))) =
      (p' + 1) + (r' + 1) :=
    finrank_diffSpaceTotal_deriv_matMulQuadSpace K (Nat.succ_pos p') (Nat.succ_pos q')
      (Nat.succ_pos r')
  rw [hdimW, hdimD] at hmain
  have hcomp := (example4_5_waring_bilinear_rank_comparison K (p' + 1) (q' + 1) (r' + 1)).1
  exact ⟨hmain, (hmain.1.trans (hmain.2.1.trans hmain.2.2)).trans hcomp⟩

/-- **Example 4.5 Square Matrix Multiplication Specialization (`p = q = r = n ≥ 1`):**
`3 * n^2 - 2 * n + 1 ≤ cr(W_{n,n,n}) ≤ sr(W_{n,n,n}) ≤ r(W_{n,n,n}) ≤ 2 * bilinearRank ⟨n,n,n⟩`. -/
theorem example4_5_square_matMul_lower_bound (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    (3 * n ^ 2 - 2 * n + 1 ≤
        cactusRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K n n n) ∧
      cactusRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K n n n) ≤
        smoothableRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K n n n) ∧
      smoothableRank (by omega : 1 ≤ 2) (matMulQuadSpace_le_homogeneousSubmodule K n n n) ≤
        waringRank (matMulQuadSpace_le_homogeneousSubmodule K n n n)) ∧
    3 * n ^ 2 - 2 * n + 1 ≤ 2 * bilinearRank (matMulTensor K n n n) := by
  have hmain := example4_5_matMul_lower_bound K hn hn hn
  have harith : n * n + n * n + n * n + 1 - (n + n) = 3 * n ^ 2 - 2 * n + 1 := by
    have hsq : n ^ 2 = n * n := sq n
    have hle : 2 * n ≤ 3 * (n * n) := by nlinarith
    rw [hsq]; omega
  rwa [harith] at hmain

end PNP.DT14DetPfaffSymDetMatMulBounds
