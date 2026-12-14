/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PNP.DT14InvariantWaringCactusTheorem
import PNP.Shafiei12ApolarPfaffHaf

/-!
# Pfaffian Congruence Invariance and Symmetric Determinant Apolarity Core

This module provides the structural algebraic and combinatorial foundations supporting Section 4
(Examples 4.2 and 4.3) of Harm Derksen and Zach Teitler, *Lower bound for ranks of invariant forms*
(*Journal of Pure and Applied Algebra* **219**(12):5429–5441, 2015,
`https://doi.org/10.1016/j.jpaa.2015.05.025`, `https://arxiv.org/abs/1409.0061`).

## Main Contents

1. **Section 1 — Shared Polynomial Helpers:**
   - Partial-derivative Leibniz rule over finite products (`pderiv_finset_prod`), injective variable
     relabeling invariance of `diffSpaceTotal` (`finrank_diffSpaceTotal_rename`,
     `finrank_diffSpaceTotal_rename_form`), transfer to the contraction apolar ideal for multilinear
     forms (`finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear`), and the degree-1 spanning
     criterion (`span_eq_top_of_mem_X`).
2. **Section 2 — Skew-Symmetric Congruence Invariance & Derivatives of the Pfaffian (`pf_n`):**
   - Defines `skewEntry` and the induced congruence transformation `skewCongMat A` on `UpperIdx m`,
     establishes the full symmetric-group expansion `(2^n * n!) • pfaffianPoly R n = ∑ σ, ...`,
     proves invariance of `pfaffianPoly K n` under elementary shears `elemShear`, column shears
     `colShearMat`, and two-column shears `twoColShearMat`, and proves the exact partial-derivative
     formula `pderiv (pfLastEdge m) (pfaffianPoly R (m + 1)) = rename (pfCastEmb m) (pfaffianPoly R m)`.
3. **Section 3 — Combinatorial Apolarity of Generic Symmetric Determinants (`sdet_n`):**
   - Self-contained characteristic-zero formalization of the apolar Hilbert function and total
     dimension of `sdet_n`: exact Catalan/Narayana arithmetic, `SL_n` congruence invariance,
     `pderiv` on `sdetMinor`, the fixed-point-free sign-reversing path-reversing involution proving
     that `diffDegSpace` equals the span of symmetric minors, triangular linear independence of
     standard pairs `I ≤ J`, the symmetric Plücker straightening involution, and the André
     reflection bijection yielding `dim Diff_t(sdet_n) = N(n + 1, t + 1)` and
     `dim Diff(sdet_n) = C_{n + 1}`.
-/

namespace PNP.DT14PfaffSymDetCore

open scoped BigOperators
open MvPolynomial
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.Shafiei12ApolarIdealCore
open PNP.Shafiei12ApolarPfaffHaf
open PNP.DT14ApolarColonExactCore
open PNP.DT14InvariantWaringCactusTheorem

private theorem ite_pos' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_neg' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private theorem dite_pos' {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  simp [h]

private theorem dite_neg' {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : ¬ p) : (if hp : p then a hp else b hp) = b h := by
  simp [h]

private theorem coeff_add' {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-! ## Section 1: Shared Polynomial Helpers -/

/-- Leibniz product rule for partial derivatives over an arbitrary `Finset`. -/
theorem pderiv_finset_prod {σ ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (e : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv e (∏ i ∈ s, f i) =
      ∑ i ∈ s, MvPolynomial.pderiv e (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, MvPolynomial.pderiv_mul, ih,
        Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
      ring

/-- Partial derivative commutes with injective variable relabeling `rename e`. -/
theorem pderiv_rename_of_injective {σ₁ σ₂ R : Type*} [CommSemiring R]
    {e : σ₁ → σ₂} (he : Function.Injective e) (i : σ₁) (f : MvPolynomial σ₁ R) :
    MvPolynomial.pderiv (e i) (MvPolynomial.rename e f) =
      MvPolynomial.rename e (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p j ih =>
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        map_add, map_mul, map_mul, MvPolynomial.rename_X, ih]
      by_cases hij : j = i
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (he h)
        simp [MvPolynomial.pderiv_X_of_ne hij, MvPolynomial.pderiv_X_of_ne hne]

/-- Differential action `diffAction` commutes with injective variable relabeling `rename e`. -/
theorem diffAction_rename_of_injective {σ₁ σ₂ R : Type*} [CommSemiring R]
    {e : σ₁ → σ₂} (he : Function.Injective e) (Θ f : MvPolynomial σ₁ R) :
    diffAction (MvPolynomial.rename e Θ) (MvPolynomial.rename e f) =
      MvPolynomial.rename e (diffAction Θ f) := by
  induction Θ using MvPolynomial.induction_on generalizing f with
  | C a =>
      rw [MvPolynomial.rename_C, diffAction_C_left, diffAction_C_left, map_smul]
  | add p q ihp ihq =>
      rw [map_add, diffAction_add_left, diffAction_add_left, map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, MvPolynomial.rename_X, diffAction_mul, diffAction_mul,
        diffAction_X_eq_pderiv, diffAction_X_eq_pderiv,
        pderiv_rename_of_injective he, ih]

/-- Injective variable relabeling `rename e` preserves homogeneity of every degree `d`. -/
theorem isHomogeneous_rename {σ₁ σ₂ R : Type*} [CommSemiring R]
    (e : σ₁ → σ₂) {d : ℕ} {f : MvPolynomial σ₁ R} (hf : f.IsHomogeneous d) :
    (MvPolynomial.rename e f).IsHomogeneous d := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  rw [MvPolynomial.rename_monomial]
  have hdeg : (Finsupp.mapDomain e μ).degree = d := by
    rw [Finsupp.degree_mapDomain]
    exact (weight_one_eq_degree μ).symm.trans (hf (MvPolynomial.mem_support_iff.mp hμ))
  rw [← hdeg]
  intro γ hγ
  rw [MvPolynomial.coeff_monomial] at hγ
  have hEq : Finsupp.mapDomain e μ = γ := by
    by_contra hne; exact hγ (ite_neg' hne)
  subst hEq
  exact weight_one_eq_degree _

/-- Injective variable relabeling `rename e` preserves the total dimension of `diffSpaceTotal`. -/
theorem finrank_diffSpaceTotal_rename {σ₁ σ₂ K : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Field K] [CharZero K]
    {e : σ₁ → σ₂} (he : Function.Injective e)
    (W : Submodule K (MvPolynomial σ₁ K)) :
    Module.finrank K (diffSpaceTotal K (W.map (MvPolynomial.rename e).toLinearMap)) =
      Module.finrank K (diffSpaceTotal K W) := by
  classical
  let proj : MvPolynomial σ₂ K →ₐ[K] MvPolynomial σ₁ K :=
    MvPolynomial.aeval fun j =>
      if h : ∃ i : σ₁, e i = j then MvPolynomial.X (Classical.choose h) else 0
  have hproj_rename : ∀ f : MvPolynomial σ₁ K, proj (MvPolynomial.rename e f) = f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [proj]
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p i ih =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, ih]
        congr 1
        dsimp only [proj]
        rw [MvPolynomial.aeval_X]
        have hex : ∃ i' : σ₁, e i' = e i := ⟨i, rfl⟩
        rw [dite_pos' hex, he (Classical.choose_spec hex)]
  have hrename_inj : Function.Injective (MvPolynomial.rename (R := K) e) :=
    Function.LeftInverse.injective hproj_rename
  have hpderiv_not_mem : ∀ (j : σ₂) (f : MvPolynomial σ₁ K),
      (∀ i : σ₁, e i ≠ j) → MvPolynomial.pderiv j (MvPolynomial.rename e f) = 0 := by
    intro j f hnot
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, add_zero]
    | mul_X p i ih =>
        rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add,
          MvPolynomial.pderiv_X_of_ne (hnot i), mul_zero]
  have hdiff_proj : ∀ (Θ : MvPolynomial σ₂ K) (f : MvPolynomial σ₁ K),
      diffAction Θ (MvPolynomial.rename e f) = MvPolynomial.rename e (diffAction (proj Θ) f) := by
    intro Θ
    induction Θ using MvPolynomial.induction_on with
    | C a =>
        intro f
        rw [diffAction_C_left, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, diffAction_C_left, map_smul]
    | add p q ihp ihq =>
        intro f
        rw [diffAction_add_left, map_add, diffAction_add_left, map_add, ihp, ihq]
    | mul_X p j ih =>
        intro f
        rw [diffAction_mul, map_mul, diffAction_mul, diffAction_X_eq_pderiv]
        by_cases hex : ∃ i : σ₁, e i = j
        · let i₀ := Classical.choose hex
          have hi₀ : e i₀ = j := Classical.choose_spec hex
          have hprojX : proj (MvPolynomial.X j) = MvPolynomial.X i₀ := by
            dsimp only [proj]; rw [MvPolynomial.aeval_X, dite_pos' hex]
          rw [hprojX, diffAction_X_eq_pderiv, ← hi₀, pderiv_rename_of_injective he, ih]
        · have hnot : ∀ i : σ₁, e i ≠ j := fun i hi => hex ⟨i, hi⟩
          have hprojX : proj (MvPolynomial.X j) = 0 := by
            dsimp only [proj]; rw [MvPolynomial.aeval_X, dite_neg' hex]
          rw [hprojX, hpderiv_not_mem j f hnot, diffAction_zero_left, diffAction_zero_right,
            diffAction_zero_right, map_zero]
  have hEq : diffSpaceTotal K (W.map (MvPolynomial.rename e).toLinearMap) =
      (diffSpaceTotal K W).map (MvPolynomial.rename e).toLinearMap := by
    apply le_antisymm
    · rw [diffSpaceTotal]
      refine iSup_le fun Θ => ?_
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨diffAction (proj Θ) f,
        le_iSup (fun g => W.map (diffActionLinear g)) (proj Θ) ⟨f, hf, rfl⟩,
        (hdiff_proj Θ f).symm⟩
    · rw [Submodule.map_le_iff_le_comap, diffSpaceTotal]
      refine iSup_le fun Θ => ?_
      rintro _ ⟨f, hf, rfl⟩
      rw [Submodule.mem_comap]
      change MvPolynomial.rename e (diffAction Θ f) ∈ diffSpaceTotal K _
      rw [← diffAction_rename_of_injective he Θ f]
      exact le_iSup (fun g => (W.map (MvPolynomial.rename e).toLinearMap).map
        (diffActionLinear g)) (MvPolynomial.rename e Θ) ⟨MvPolynomial.rename e f, ⟨f, hf, rfl⟩, rfl⟩
  rw [hEq]
  let eq1 := LinearEquiv.ofInjective
    ((MvPolynomial.rename (R := K) e).toLinearMap.domRestrict (diffSpaceTotal K W))
    (fun x y hxy => Subtype.ext (hrename_inj hxy))
  have hrg : ((MvPolynomial.rename (R := K) e).toLinearMap.domRestrict (diffSpaceTotal K W)).range =
      (diffSpaceTotal K W).map (MvPolynomial.rename e).toLinearMap := by
    ext y; simp
  let eq2 := LinearEquiv.ofEq _ _ hrg
  exact (eq1.trans eq2).symm.finrank_eq

/-- For a single form `F`, `dim Diff(rename e F) = dim Diff(F)` for injective `e`. -/
theorem finrank_diffSpaceTotal_rename_form {σ₁ σ₂ K : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Field K] [CharZero K]
    {e : σ₁ → σ₂} (he : Function.Injective e) (F : MvPolynomial σ₁ K) :
    Module.finrank K
        (diffSpaceTotal K (Submodule.span K ({MvPolynomial.rename e F} : Set (MvPolynomial σ₂ K)))) =
      Module.finrank K
        (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ₁ K)))) := by
  have hmap : (Submodule.span K ({F} : Set (MvPolynomial σ₁ K))).map
      (MvPolynomial.rename e).toLinearMap =
      Submodule.span K ({MvPolynomial.rename e F} : Set (MvPolynomial σ₂ K)) := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  rw [← hmap]
  exact finrank_diffSpaceTotal_rename he (Submodule.span K ({F} : Set (MvPolynomial σ₁ K)))

/-- Total `diffSpaceTotal` dimension of a multilinear form equals the contraction apolar
quotient dimension. -/
theorem finrank_diffSpaceTotal_eq_shafiei12_of_isMultilinear {σ K : Type*} [Fintype σ]
    [DecidableEq σ] [Field K] [CharZero K] {d : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous d) (hmul : IsMultilinear F) :
    Module.finrank K (diffSpaceTotal K (Submodule.span K ({F} : Set (MvPolynomial σ K)))) =
      Module.finrank K (MvPolynomial σ K ⧸ apolarIdeal F) := by
  rw [← (finrank_quotient_diffApolarIdeal K (span_singleton_le_homogeneousSubmodule hF)).2]
  change Module.finrank K (MvPolynomial σ K ⧸ diffApolarIdealForm F) = _
  rw [diffApolarIdealForm_eq_shafiei12_of_isMultilinear hmul]

/-- A submodule of `homogeneousSubmodule σ K 1` containing every coordinate generator `X i` equals
`⊤`. -/
theorem span_eq_top_of_mem_X {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    {U : Submodule K (MvPolynomial.homogeneousSubmodule σ K 1)}
    (hX : ∀ i : σ, (⟨MvPolynomial.X i,
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K i)⟩ :
        MvPolynomial.homogeneousSubmodule σ K 1) ∈ U) : U = ⊤ := by
  rw [eq_top_iff]
  intro L _
  let mkX : σ → MvPolynomial.homogeneousSubmodule σ K 1 :=
    fun i => ⟨MvPolynomial.X i,
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K i)⟩
  have hLdecomp : L = ∑ i : σ, (L.1.coeff (Finsupp.single i 1)) • mkX i := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    ext μ
    rw [MvPolynomial.coeff_sum]
    by_cases hdeg : μ.degree = 1
    · obtain ⟨i, hi⟩ : ∃ i, μ = Finsupp.single i 1 := by
        have hne : μ.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have : μ.degree = 0 := by change ∑ q ∈ μ.support, μ q = 0; simp [hemp]
          omega
        obtain ⟨i, hi⟩ := hne
        refine ⟨i, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji
          have h1 : 1 ≤ μ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          have h2 : μ j ≤ ∑ x ∈ μ.support, μ x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          change ∑ x ∈ μ.support, μ x = 1 at hdeg
          simp; omega
        · simp only [Finsupp.single_apply, ite_neg' (Ne.symm hji)]
          by_contra hj0
          have h1 : 1 ≤ μ i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          have h2 : 1 ≤ μ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0)
          have hsub : ({i, j} : Finset σ) ⊆ μ.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hi
            · exact Finsupp.mem_support_iff.mpr hj0
          have hle := Finset.sum_le_sum_of_subset (f := fun x => μ x) hsub
          rw [Finset.sum_pair (Ne.symm hji)] at hle
          change ∑ x ∈ μ.support, μ x = 1 at hdeg
          omega
      subst hi
      rw [Finset.sum_eq_single i]
      · simp [mkX, MvPolynomial.coeff_X]
      · intro j _ hji
        have hne' : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h =>
          hji ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp h)
        simp [mkX, MvPolynomial.coeff_X, ite_neg' hne']
      · intro h; exact absurd (Finset.mem_univ i) h
    · have hL0 : L.1.coeff μ = 0 := by
        by_contra hne
        exact hdeg ((weight_one_eq_degree μ).symm.trans
          ((MvPolynomial.mem_homogeneousSubmodule 1 L.1).mp L.2 hne))
      rw [hL0]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne' : Finsupp.single i 1 ≠ μ := fun h => hdeg (by subst h; simp)
      simp [mkX, MvPolynomial.coeff_X, ite_neg' hne']
  rw [hLdecomp]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hX i)

/-- Extend a permutation on `Fin a` to `Fin b` (`a ≤ b`) by fixing all indices `≥ a`. -/
def extendPermLE {a b : ℕ} (hab : a ≤ b) (τ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) where
  toFun k := if h : k.1 < a then ⟨(τ ⟨k.1, h⟩).1, lt_of_lt_of_le (τ ⟨k.1, h⟩).2 hab⟩ else k
  invFun k := if h : k.1 < a then ⟨(τ⁻¹ ⟨k.1, h⟩).1, lt_of_lt_of_le (τ⁻¹ ⟨k.1, h⟩).2 hab⟩ else k
  left_inv k := by
    by_cases h : k.1 < a
    · simp only [dite_pos' h, (τ ⟨k.1, h⟩).2, ↓reduceDIte]
      apply Fin.ext
      change (τ.symm (τ ⟨k.1, h⟩)).1 = k.1
      rw [τ.symm_apply_apply]
    · simp [dite_neg' h]
  right_inv k := by
    by_cases h : k.1 < a
    · simp only [dite_pos' h, (τ⁻¹ ⟨k.1, h⟩).2, ↓reduceDIte]
      apply Fin.ext
      change (τ (τ.symm ⟨k.1, h⟩)).1 = k.1
      rw [τ.apply_symm_apply]
    · simp [dite_neg' h]

/-- `extendPermLE` acts as `τ` on `Fin.castLE hab k`. -/
@[simp] theorem extendPermLE_castLE {a b : ℕ} (hab : a ≤ b) (τ : Equiv.Perm (Fin a)) (k : Fin a) :
    extendPermLE hab τ (Fin.castLE hab k) = Fin.castLE hab (τ k) := by
  apply Fin.ext; simp [extendPermLE, k.2]

/-- `extendPermLE` fixes every index `k` with `a ≤ k.1`. -/
@[simp] theorem extendPermLE_of_ge {a b : ℕ} (hab : a ≤ b) (τ : Equiv.Perm (Fin a))
    {k : Fin b} (hk : a ≤ k.1) : extendPermLE hab τ k = k := by
  simp [extendPermLE, not_lt.mpr hk]

/-- `extendPermLE` preserves permutation sign. -/
theorem sign_extendPermLE {a b : ℕ} (hab : a ≤ b) (τ : Equiv.Perm (Fin a)) :
    Equiv.Perm.sign (extendPermLE hab τ) = Equiv.Perm.sign τ := by
  have hmul : ∀ σ₁ σ₂ : Equiv.Perm (Fin a),
      extendPermLE hab (σ₁ * σ₂) = extendPermLE hab σ₁ * extendPermLE hab σ₂ := by
    intro σ₁ σ₂; ext k
    by_cases hk : k.1 < a
    · let k' : Fin a := ⟨k.1, hk⟩
      have hkeq : k = Fin.castLE hab k' := Fin.ext rfl
      rw [hkeq, Equiv.Perm.coe_mul, Function.comp_apply, extendPermLE_castLE,
        extendPermLE_castLE, extendPermLE_castLE]; rfl
    · have hkge : a ≤ k.1 := not_lt.mp hk
      rw [Equiv.Perm.coe_mul, Function.comp_apply, extendPermLE_of_ge hab _ hkge,
        extendPermLE_of_ge hab _ hkge, extendPermLE_of_ge hab _ hkge]
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
      have h1 : extendPermLE hab (1 : Equiv.Perm (Fin a)) = 1 := by
        ext k; by_cases hk : k.1 < a
        · exact congrArg Fin.val (extendPermLE_castLE hab 1 ⟨k.1, hk⟩)
        · exact congrArg Fin.val (extendPermLE_of_ge hab 1 (not_lt.mp hk))
      rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
      rw [hmul, map_mul, map_mul, ih]
      have hsw : extendPermLE hab (Equiv.swap x y) =
          Equiv.swap (Fin.castLE hab x) (Fin.castLE hab y) := by
        ext k
        by_cases hk : k.1 < a
        · let k' : Fin a := ⟨k.1, hk⟩
          have hkeq : k = Fin.castLE hab k' := Fin.ext rfl
          rw [hkeq, extendPermLE_castLE]
          by_cases hx : k' = x
          · subst hx; simp
          · by_cases hy : k' = y
            · subst hy; simp
            · have hx' : Fin.castLE hab k' ≠ Fin.castLE hab x := fun h =>
                hx (Fin.castLE_injective hab h)
              have hy' : Fin.castLE hab k' ≠ Fin.castLE hab y := fun h =>
                hy (Fin.castLE_injective hab h)
              rw [Equiv.swap_apply_of_ne_of_ne hx hy, Equiv.swap_apply_of_ne_of_ne hx' hy']
        · have hkge : a ≤ k.1 := not_lt.mp hk
          rw [extendPermLE_of_ge hab _ hkge]
          have hx' : k ≠ Fin.castLE hab x := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hy' : k ≠ Fin.castLE hab y := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hx' hy']
      rw [hsw, Equiv.Perm.sign_swap hxy,
        Equiv.Perm.sign_swap (fun h => hxy (Fin.castLE_injective hab h))]

/-! ## Section 2: Skew-Symmetric Congruence Invariance and Derivatives of `pf_n` -/

/-- Skew-symmetric entry lookup `skewEntry R i j`: `+X(i,j)` if `i < j`, `-X(j,i)` if `j < i`,
and `0` if `i = j`. -/
noncomputable def skewEntry (R : Type*) [CommRing R] {m : ℕ} (i j : Fin m) :
    MvPolynomial (UpperIdx m) R :=
  if hij : i < j then MvPolynomial.X ⟨(i, j), hij⟩
  else if hji : j < i then -MvPolynomial.X ⟨(j, i), hji⟩
  else 0

/-- `skewEntry` is skew-symmetric: `skewEntry R j i = -skewEntry R i j`. -/
theorem skewEntry_swap (R : Type*) [CommRing R] {m : ℕ} (i j : Fin m) :
    skewEntry R j i = -skewEntry R i j := by
  unfold skewEntry
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [dite_neg' (lt_asymm hlt), dite_pos' hlt, dite_pos' hlt]
  · simp
  · rw [dite_pos' hgt, dite_neg' (lt_asymm hgt), dite_pos' hgt, neg_neg]

/-- `skewEntry` vanishes on the diagonal. -/
@[simp] theorem skewEntry_self (R : Type*) [CommRing R] {m : ℕ} (i : Fin m) :
    skewEntry R i i = 0 := by
  simp [skewEntry]

/-- `skewEntry` for strictly ordered `i < j` equals `X ⟨(i, j), hij⟩`. -/
@[simp] theorem skewEntry_of_lt (R : Type*) [CommRing R] {m : ℕ} {i j : Fin m} (hij : i < j) :
    skewEntry R i j = MvPolynomial.X ⟨(i, j), hij⟩ := by
  simp [skewEntry, hij]

/-- Linear congruence matrix on `UpperIdx m` induced by `X ↦ A * X * Aᵀ`. -/
def skewCongMat {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R) :
    Matrix (UpperIdx m) (UpperIdx m) R :=
  Matrix.of fun e' e => A e.1.1 e'.1.1 * A e.1.2 e'.1.2 - A e.1.1 e'.1.2 * A e.1.2 e'.1.1

/-- `actForm (skewCongMat A)` acts on `skewEntry R i j` as exact congruence
`∑ r s, (A i r * A j s) • skewEntry R r s`. -/
theorem actForm_skewCongMat_skewEntry {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    actForm (skewCongMat A) (skewEntry R i j) =
      ∑ r : Fin m, ∑ s : Fin m, (A i r * A j s) • skewEntry R r s := by
  have hdouble : ∑ r : Fin m, ∑ s : Fin m, (A i r * A j s) • skewEntry R r s =
      ∑ e' : UpperIdx m, (A i e'.1.1 * A j e'.1.2 - A i e'.1.2 * A j e'.1.1) •
        MvPolynomial.X e' := by
    rw [← Fintype.sum_prod_type']
    have hsplit : (Finset.univ : Finset (Fin m × Fin m)) =
        (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2) ∪
        ((Finset.univ.filter fun p : Fin m × Fin m => p.2 < p.1) ∪
         (Finset.univ.filter fun p : Fin m × Fin m => p.1 = p.2)) := by
      ext ⟨r, s⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy r s with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    rw [hsplit, Finset.sum_union, Finset.sum_union]
    · have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2),
          (A i p.1 * A j p.2) • skewEntry R p.1 p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2, skewEntry_self, smul_zero]
      rw [hdiag, add_zero]
      have hlt : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
          (A i p.1 * A j p.2) • skewEntry R p.1 p.2 =
          ∑ e' : UpperIdx m, (A i e'.1.1 * A j e'.1.2) • MvPolynomial.X e' := by
        refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : UpperIdx m))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e' _ => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.2⟩, rfl⟩)
          (fun p hp => by rw [skewEntry_of_lt R (Finset.mem_filter.mp hp).2])
      have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1),
          (A i p.1 * A j p.2) • skewEntry R p.1 p.2 =
          ∑ e' : UpperIdx m, -(A i e'.1.2 * A j e'.1.1) • MvPolynomial.X e' := by
        refine Finset.sum_bij (fun p hp => (⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩ : UpperIdx m))
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ _ p₂ _ h => by
            have := congrArg Subtype.val h
            exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this))
          (fun e' _ => ⟨(e'.1.2, e'.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.2⟩, by
            ext <;> rfl⟩)
          (fun p hp => by
            rw [skewEntry_swap, skewEntry_of_lt R (Finset.mem_filter.mp hp).2, smul_neg,
              ← neg_smul])
      rw [hlt, hgt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' _ => by rw [sub_smul, sub_eq_add_neg, neg_smul]
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact ne_of_gt h1 h2
    · rw [Finset.disjoint_union_right]
      exact ⟨by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2,
             by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact ne_of_lt h1 h2⟩
  rw [hdouble]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [skewEntry_of_lt R hij, actForm_X]; rfl
  · rw [skewEntry_self, map_zero]
    symm
    refine Finset.sum_eq_zero fun e' _ => ?_
    have : A i e'.1.1 * A i e'.1.2 - A i e'.1.2 * A i e'.1.1 = 0 := by ring
    rw [this, zero_smul]
  · rw [skewEntry_swap, skewEntry_of_lt R hji, map_neg, actForm_X, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [skewCongMat, Matrix.of_apply, ← neg_smul]
    congr 1; ring

/-- Composition law for `skewCongMat`: `skewCongMat A * skewCongMat B = skewCongMat (B * A)`. -/
theorem skewCongMat_mul {m : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin m) (Fin m) R) :
    skewCongMat A * skewCongMat B = skewCongMat (B * A) := by
  have hact : ∀ e : UpperIdx m,
      actForm (skewCongMat A * skewCongMat B) (MvPolynomial.X e) =
        actForm (skewCongMat (B * A)) (MvPolynomial.X e) := by
    intro e
    rw [← actForm_actForm, ← skewEntry_of_lt R e.2, actForm_skewCongMat_skewEntry,
      actForm_skewCongMat_skewEntry, map_sum]
    simp_rw [map_sum, map_smul, actForm_skewCongMat_skewEntry]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    trans (∑ s : Fin m, ∑ u : Fin m, ∑ v : Fin m, ∑ r : Fin m,
        (B e.1.1 r * B e.1.2 s * (A r u * A s v)) • skewEntry R u v)
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; ring
  ext e' e
  have h := congrArg (fun p : MvPolynomial (UpperIdx m) R => p.coeff (Finsupp.single e' 1)) (hact e)
  simp only [actForm_X, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_X,
    smul_eq_mul] at h
  rw [Finset.sum_eq_single e', Finset.sum_eq_single e'] at h
  · simpa using h
  · intro f _ hne
    have : Finsupp.single f 1 ≠ Finsupp.single e' 1 := fun heq =>
      hne ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)
    simp [ite_neg' this]
  · intro hm; exact absurd (Finset.mem_univ e') hm
  · intro f _ hne
    have : Finsupp.single f 1 ≠ Finsupp.single e' 1 := fun heq =>
      hne ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)
    simp [ite_neg' this]
  · intro hm; exact absurd (Finset.mem_univ e') hm

/-- `skewCongMat 1 = 1`. -/
@[simp] theorem skewCongMat_one {m : ℕ} {R : Type*} [CommRing R] :
    skewCongMat (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext e' e
  simp only [skewCongMat, Matrix.of_apply, Matrix.one_apply]
  by_cases he : e' = e
  · subst he; simp [ne_of_lt e'.2]
  · have hne : ¬ (e.1.1 = e'.1.1 ∧ e.1.2 = e'.1.2) := fun ⟨h1, h2⟩ =>
      he (Subtype.ext (Prod.ext h1.symm h2.symm))
    have hne2 : ¬ (e.1.1 = e'.1.2 ∧ e.1.2 = e'.1.1) := fun ⟨h1, h2⟩ =>
      lt_asymm e.2 (h1 ▸ h2 ▸ e'.2)
    by_cases h1 : e.1.1 = e'.1.1 <;> by_cases h2 : e.1.2 = e'.1.2 <;>
      by_cases h3 : e.1.1 = e'.1.2 <;> by_cases h4 : e.1.2 = e'.1.1 <;>
      simp_all

/-- Canonical pairing equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(i, 0) ↦ evenFin i` and
`(i, 1) ↦ oddFin i`. -/
def finTwoEquiv (n : ℕ) : (Fin n × Fin 2) ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

/-- `finTwoEquiv n (i, 0) = evenFin i` and `finTwoEquiv n (i, 1) = oddFin i`. -/
theorem finTwoEquiv_even_odd {n : ℕ} (i : Fin n) :
    finTwoEquiv n (i, 0) = evenFin i ∧ finTwoEquiv n (i, 1) = oddFin i :=
  ⟨Fin.ext rfl, Fin.ext rfl⟩

/-- Block permutation on `Fin (2 * n)` induced by `π : Equiv.Perm (Fin n)`. -/
def blockPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  (finTwoEquiv n).permCongr (Equiv.prodCongr π (Equiv.refl (Fin 2)))

/-- `blockPerm π` is always an even permutation (`sign = 1`). -/
theorem sign_blockPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (blockPerm π) = 1 := by
  unfold blockPerm
  rw [Equiv.Perm.sign_permCongr]
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
      have h1 : Equiv.prodCongr (1 : Equiv.Perm (Fin n)) (Equiv.refl (Fin 2)) = 1 := by
        ext ⟨i, r⟩ <;> rfl
      rw [h1, map_one]
  | swap_mul f x y hxy ih =>
      have hmul : Equiv.prodCongr (Equiv.swap x y * f) (Equiv.refl (Fin 2)) =
          Equiv.prodCongr (Equiv.swap x y) (Equiv.refl (Fin 2)) *
            Equiv.prodCongr f (Equiv.refl (Fin 2)) := by
        ext ⟨i, r⟩ <;> rfl
      have hsw : Equiv.prodCongr (Equiv.swap x y) (Equiv.refl (Fin 2)) =
          Equiv.swap (x, (0 : Fin 2)) (y, (0 : Fin 2)) *
            Equiv.swap (x, (1 : Fin 2)) (y, (1 : Fin 2)) := by
        ext ⟨i, r⟩ <;> (fin_cases r <;> (by_cases hx : i = x <;> by_cases hy : i = y <;>
          simp_all [Equiv.swap_apply_def]))
      rw [hmul, map_mul, ih, mul_one, hsw, map_mul,
        Equiv.Perm.sign_swap (fun h => hxy (congrArg Prod.fst h)),
        Equiv.Perm.sign_swap (fun h => hxy (congrArg Prod.fst h))]
      simp

/-- Pair-flipping involution on `Fin (2 * n)` flipping `(i, 0) ↔ (i, 1)` when `b i = true`. -/
def flipPerm {n : ℕ} (b : Fin n → Bool) : Equiv.Perm (Fin (2 * n)) :=
  (finTwoEquiv n).permCongr
    { toFun := fun p => (p.1, if b p.1 then Equiv.swap (0 : Fin 2) 1 p.2 else p.2)
      invFun := fun p => (p.1, if b p.1 then Equiv.swap (0 : Fin 2) 1 p.2 else p.2)
      left_inv := fun ⟨i, r⟩ => by dsimp only; by_cases h : b i <;> simp [h]
      right_inv := fun ⟨i, r⟩ => by dsimp only; by_cases h : b i <;> simp [h] }

/-- Sign of `flipPerm b` is `∏ i : Fin n, if b i then -1 else 1`. -/
theorem sign_flipPerm {n : ℕ} (b : Fin n → Bool) :
    Equiv.Perm.sign (flipPerm b) = ∏ i : Fin n, if b i then (-1 : ℤˣ) else 1 := by
  let core : (Fin n → Bool) → Equiv.Perm (Fin n × Fin 2) := fun c =>
    { toFun := fun p => (p.1, if c p.1 then Equiv.swap (0 : Fin 2) 1 p.2 else p.2)
      invFun := fun p => (p.1, if c p.1 then Equiv.swap (0 : Fin 2) 1 p.2 else p.2)
      left_inv := fun ⟨i, r⟩ => by dsimp only; by_cases h : c i <;> simp [h]
      right_inv := fun ⟨i, r⟩ => by dsimp only; by_cases h : c i <;> simp [h] }
  have hgen : ∀ s : Finset (Fin n),
      Equiv.Perm.sign (core (fun i => if i ∈ s then b i else false)) =
        ∏ i ∈ s, if b i then (-1 : ℤˣ) else 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h1 : core (fun _ : Fin n => false) = 1 := by ext ⟨i, r⟩ <;> simp [core]
        simp only [Finset.notMem_empty, ↓reduceIte]
        rw [h1, map_one, Finset.prod_empty]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, ← ih]
        by_cases hba : b a = true
        · have hmul : core (fun i => if i ∈ insert a s then b i else false) =
              Equiv.swap (a, (0 : Fin 2)) (a, (1 : Fin 2)) *
                core (fun i => if i ∈ s then b i else false) := by
            ext ⟨i, r⟩
            all_goals
              by_cases hia : i = a
              · subst hia; fin_cases r <;> simp [core, ha, hba, Equiv.swap_apply_def]
              · fin_cases r <;> simp [core, hia, Equiv.swap_apply_def]
          rw [hmul, map_mul, hba, ite_pos' rfl,
            Equiv.Perm.sign_swap (fun h => by have := congrArg Prod.snd h; simp at this)]
        · have hbf : b a = false := Bool.eq_false_iff.mpr hba
          have heq : (fun i => if i ∈ insert a s then b i else false) =
              (fun i => if i ∈ s then b i else false) := by
            funext i; by_cases hia : i = a <;> simp [hia, ha, hbf]
          rw [heq, hbf]; simp
  unfold flipPerm
  rw [Equiv.Perm.sign_permCongr]
  simpa using hgen Finset.univ

/-- **Full-Symmetric-Group Pfaffian Formula (`pfaffianPoly_eq_full_perm_sum`):**
`(2 ^ n * n.factorial : R) • pfaffianPoly R n =
∑ σ : Equiv.Perm (Fin (2 * n)), (σ.sign : R) • ∏ i : Fin n, skewEntry R (σ (evenFin i)) (σ (oddFin i))`. -/
theorem pfaffianPoly_eq_full_perm_sum (R : Type*) [CommRing R] (n : ℕ) :
    ((2 ^ n * n.factorial : ℕ) : R) • pfaffianPoly R n =
      ∑ σ : Equiv.Perm (Fin (2 * n)),
        (Equiv.Perm.sign σ : R) • ∏ i : Fin n, skewEntry R (σ (evenFin i)) (σ (oddFin i)) := by
  classical
  let Φ : { τ : Equiv.Perm (Fin (2 * n)) // τ ∈ canonicalMatchings n } ×
      (Equiv.Perm (Fin n) × (Fin n → Bool)) → Equiv.Perm (Fin (2 * n)) :=
    fun p => p.1.1 * blockPerm p.2.1 * flipPerm p.2.2
  have hΦ_apply : ∀ (τ : Equiv.Perm (Fin (2 * n))) (π : Equiv.Perm (Fin n)) (b : Fin n → Bool)
      (i : Fin n),
      (τ * blockPerm π * flipPerm b) (evenFin i) =
        τ (if b i then oddFin (π i) else evenFin (π i)) ∧
      (τ * blockPerm π * flipPerm b) (oddFin i) =
        τ (if b i then evenFin (π i) else oddFin (π i)) := by
    intro τ π b i
    have h0 := (finTwoEquiv_even_odd i).1
    have h1 := (finTwoEquiv_even_odd i).2
    have hp0 := (finTwoEquiv_even_odd (π i)).1
    have hp1 := (finTwoEquiv_even_odd (π i)).2
    constructor
    · change τ (blockPerm π (flipPerm b (evenFin i))) = _
      rw [← h0, blockPerm, flipPerm, Equiv.permCongr_apply, Equiv.permCongr_apply]
      simp only [Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply]
      by_cases hbi : b i = true
      · simp [hbi, hp1]
      · simp [hbi, hp0]
    · change τ (blockPerm π (flipPerm b (oddFin i))) = _
      rw [← h1, blockPerm, flipPerm, Equiv.permCongr_apply, Equiv.permCongr_apply]
      simp only [Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply]
      by_cases hbi : b i = true
      · simp [hbi, hp0]
      · simp [hbi, hp1]
  have hΦ_edge_i : ∀ (τ : Equiv.Perm (Fin (2 * n))) (π : Equiv.Perm (Fin n)) (b : Fin n → Bool)
      (i : Fin n),
      matchingEdge (τ * blockPerm π * flipPerm b) i = matchingEdge τ (π i) := by
    intro τ π b i
    obtain ⟨he, ho⟩ := hΦ_apply τ π b i
    apply Subtype.ext
    unfold matchingEdge edgeOfPair
    by_cases hbi : b i = true
    · simp only [hbi, ↓reduceIte] at he ho
      have hne1 : τ (evenFin (π i)) ≠ τ (oddFin (π i)) := fun h => by
        have := congrArg Fin.val (τ.injective h); dsimp [evenFin, oddFin] at this; omega
      simp only [he, ho]
      rcases lt_trichotomy (τ (evenFin (π i))) (τ (oddFin (π i))) with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt]
      · exact absurd heq hne1
      · simp [hgt, lt_asymm hgt]
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at he ho
      simp only [he, ho]
  have hΦ_edges : ∀ (τ : Equiv.Perm (Fin (2 * n))) (π : Equiv.Perm (Fin n)) (b : Fin n → Bool),
      matchingEdgeSet (τ * blockPerm π * flipPerm b) = matchingEdgeSet τ := by
    intro τ π b
    ext e
    simp only [matchingEdgeSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨π i, (hΦ_edge_i τ π b i).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨π⁻¹ j, ?_⟩
      rw [hΦ_edge_i]; simp
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨τ₁, hτ₁⟩, π₁, b₁⟩ ⟨⟨τ₂, hτ₂⟩, π₂, b₂⟩ hEq
    have hedges : matchingEdgeSet τ₁ = matchingEdgeSet τ₂ := by
      rw [← hΦ_edges τ₁ π₁ b₁, ← hΦ_edges τ₂ π₂ b₂]; exact congrArg matchingEdgeSet hEq
    have hτ : τ₁ = τ₂ := matchingEdgeSet_injOn_canonicalMatchings hτ₁ hτ₂ hedges
    subst hτ
    have hrest : blockPerm π₁ * flipPerm b₁ = blockPerm π₂ * flipPerm b₂ := by
      have h1 : τ₁ * (blockPerm π₁ * flipPerm b₁) = τ₁ * (blockPerm π₂ * flipPerm b₂) := by
        simpa [Φ, mul_assoc] using hEq
      exact mul_left_cancel h1
    have hπ : π₁ = π₂ := by
      ext i
      have h0 := congrArg (fun p : Equiv.Perm (Fin (2 * n)) => ((finTwoEquiv n).symm (p (evenFin i))).1) hrest
      have hL : ((finTwoEquiv n).symm ((blockPerm π₁ * flipPerm b₁) (evenFin i))).1 = π₁ i := by
        have := (hΦ_apply 1 π₁ b₁ i).1
        simp only [one_mul, Equiv.Perm.one_apply] at this
        rw [this]; by_cases h : b₁ i <;> simp [h, ← (finTwoEquiv_even_odd (π₁ i)).1,
          ← (finTwoEquiv_even_odd (π₁ i)).2]
      have hR : ((finTwoEquiv n).symm ((blockPerm π₂ * flipPerm b₂) (evenFin i))).1 = π₂ i := by
        have := (hΦ_apply 1 π₂ b₂ i).1
        simp only [one_mul, Equiv.Perm.one_apply] at this
        rw [this]; by_cases h : b₂ i <;> simp [h, ← (finTwoEquiv_even_odd (π₂ i)).1,
          ← (finTwoEquiv_even_odd (π₂ i)).2]
      rw [hL, hR] at h0; exact congrArg Fin.val h0
    subst hπ
    have hb : b₁ = b₂ := by
      funext i
      have h0 := congrArg (fun p : Equiv.Perm (Fin (2 * n)) => ((finTwoEquiv n).symm (p (evenFin i))).2) hrest
      have hL : ((finTwoEquiv n).symm ((blockPerm π₁ * flipPerm b₁) (evenFin i))).2 =
          if b₁ i then 1 else 0 := by
        have := (hΦ_apply 1 π₁ b₁ i).1
        simp only [one_mul, Equiv.Perm.one_apply] at this
        rw [this]; by_cases h : b₁ i <;> simp [h, ← (finTwoEquiv_even_odd (π₁ i)).1,
          ← (finTwoEquiv_even_odd (π₁ i)).2]
      have hR : ((finTwoEquiv n).symm ((blockPerm π₁ * flipPerm b₂) (evenFin i))).2 =
          if b₂ i then 1 else 0 := by
        have := (hΦ_apply 1 π₁ b₂ i).1
        simp only [one_mul, Equiv.Perm.one_apply] at this
        rw [this]; by_cases h : b₂ i <;> simp [h, ← (finTwoEquiv_even_odd (π₁ i)).1,
          ← (finTwoEquiv_even_odd (π₁ i)).2]
      rw [hL, hR] at h0
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
    subst hb; rfl
  have hΦ_surj : Function.Surjective Φ := by
    intro σ
    have hdisj : ∀ e₁ ∈ matchingEdgeSet σ, ∀ e₂ ∈ matchingEdgeSet σ, e₁ ≠ e₂ → EdgeDisjoint e₁ e₂ := by
      intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
      have hi : i₁ ≠ i₂ := fun h => hne (congrArg (matchingEdge σ) h)
      unfold EdgeDisjoint matchingEdge edgeOfPair
      have hinj := σ.injective
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
        (have := congrArg Fin.val (hinj h); dsimp [evenFin, oddFin] at this;
         exact hi (Fin.ext (by omega)))
    have hcard : (matchingEdgeSet σ).card = n := by
      rw [matchingEdgeSet, Finset.card_image_of_injective _ (matchingEdge_injective σ),
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨τ, hτ, hτ_eq⟩ := exists_canonicalMatching_of_disjoint_edges hcard hdisj
    have hex : ∀ i : Fin n, ∃ j : Fin n, matchingEdge τ j = matchingEdge σ i := by
      intro i
      have hmem : matchingEdge σ i ∈ matchingEdgeSet τ := by
        rw [hτ_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    choose πFun hπFun using hex
    have hπ_inj : Function.Injective πFun := fun i₁ i₂ h =>
      matchingEdge_injective σ ((hπFun i₁).symm.trans ((congrArg (matchingEdge τ) h).trans (hπFun i₂)))
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective πFun ((Finite.injective_iff_bijective).mp hπ_inj)
    let b : Fin n → Bool := fun i => decide (σ (evenFin i) = τ (oddFin (π i)))
    refine ⟨⟨⟨τ, hτ⟩, π, b⟩, ?_⟩
    ext k
    obtain ⟨⟨i, r⟩, hk⟩ : ∃ p : Fin n × Fin 2, finTwoEquiv n p = k :=
      ⟨(finTwoEquiv n).symm k, (finTwoEquiv n).apply_symm_apply k⟩
    subst hk
    have hltτ : τ (evenFin (π i)) < τ (oddFin (π i)) := (Finset.mem_filter.mp hτ).2.1 (π i)
    have hedge : matchingEdge τ (π i) = matchingEdge σ i := hπFun i
    have hpair : (σ (evenFin i) = τ (evenFin (π i)) ∧ σ (oddFin i) = τ (oddFin (π i))) ∨
        (σ (evenFin i) = τ (oddFin (π i)) ∧ σ (oddFin i) = τ (evenFin (π i))) := by
      unfold matchingEdge edgeOfPair at hedge
      rw [dite_pos' hltτ] at hedge
      split_ifs at hedge with hltσ
      · left; have h := congrArg Subtype.val hedge
        exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      · right; have h := congrArg Subtype.val hedge
        exact ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
    obtain ⟨he, ho⟩ := hΦ_apply τ π b i
    fin_cases r
    · have hfe : finTwoEquiv n (i, (0 : Fin 2)) = evenFin i := (finTwoEquiv_even_odd i).1
      change ((τ * blockPerm π * flipPerm b) (finTwoEquiv n (i, (0 : Fin 2)))).1 =
        (σ (finTwoEquiv n (i, (0 : Fin 2)))).1
      rw [hfe, he]
      rcases hpair with ⟨hA, _⟩ | ⟨hA, _⟩
      · have hne_eo : evenFin (π i) ≠ oddFin (π i) := fun h => by
          have := congrArg Fin.val h; dsimp [evenFin, oddFin] at this; omega
        simp [b, hA, hne_eo]
      · simp [b, hA]
    · have hfo : finTwoEquiv n (i, (1 : Fin 2)) = oddFin i := (finTwoEquiv_even_odd i).2
      change ((τ * blockPerm π * flipPerm b) (finTwoEquiv n (i, (1 : Fin 2)))).1 =
        (σ (finTwoEquiv n (i, (1 : Fin 2)))).1
      rw [hfo, ho]
      rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hne_eo : evenFin (π i) ≠ oddFin (π i) := fun h => by
          have := congrArg Fin.val h; dsimp [evenFin, oddFin] at this; omega
        simp [b, hA, hB, hne_eo]
      · simp [b, hA, hB]
  let eΦ := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  rw [← Equiv.sum_comp eΦ, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ (τ : { τ : Equiv.Perm (Fin (2 * n)) // τ ∈ canonicalMatchings n })
      (π : Equiv.Perm (Fin n)) (b : Fin n → Bool),
      (Equiv.Perm.sign (Φ (τ, (π, b))) : R) •
          ∏ i : Fin n, skewEntry R ((Φ (τ, (π, b))) (evenFin i)) ((Φ (τ, (π, b))) (oddFin i)) =
        (Equiv.Perm.sign τ.1 : R) • matchingMono R τ.1 := by
    intro τ π b
    dsimp only [Φ]
    rw [map_mul, map_mul, sign_blockPerm, mul_one, sign_flipPerm]
    have hprod : ∏ i : Fin n, skewEntry R ((τ.1 * blockPerm π * flipPerm b) (evenFin i))
          ((τ.1 * blockPerm π * flipPerm b) (oddFin i)) =
        (∏ i : Fin n, ((if b i then (-1 : ℤˣ) else 1 : ℤˣ) : R)) •
          matchingMono R τ.1 := by
      have h1 : ∀ i : Fin n, skewEntry R ((τ.1 * blockPerm π * flipPerm b) (evenFin i))
            ((τ.1 * blockPerm π * flipPerm b) (oddFin i)) =
          ((if b i then (-1 : ℤˣ) else 1 : ℤˣ) : R) •
            MvPolynomial.X (matchingEdge τ.1 (π i)) := by
        intro i
        obtain ⟨he, ho⟩ := hΦ_apply τ.1 π b i
        rw [he, ho]
        have hlt : τ.1 (evenFin (π i)) < τ.1 (oddFin (π i)) :=
          (Finset.mem_filter.mp τ.2).2.1 (π i)
        rw [matchingEdge_of_lt hlt]
        by_cases hbi : b i = true
        · rw [ite_pos' hbi, ite_pos' hbi, ite_pos' hbi, skewEntry_swap, skewEntry_of_lt R hlt,
            Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]
        · rw [ite_neg' hbi, ite_neg' hbi, ite_neg' hbi, skewEntry_of_lt R hlt,
            Units.val_one, Int.cast_one, one_smul]
      simp_rw [h1]
      have hsm : ∀ (s : Finset (Fin n)) (c : Fin n → R) (f : Fin n → MvPolynomial (UpperIdx (2 * n)) R),
          ∏ i ∈ s, c i • f i = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
        intro s c f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
              smul_mul_smul_comm]
      rw [hsm]
      congr 1
      unfold matchingMono
      exact Equiv.prod_comp π (fun j => MvPolynomial.X (matchingEdge τ.1 j))
    rw [hprod, smul_smul]
    congr 1
    have hcoe : (((∏ i : Fin n, (if b i then (-1 : ℤˣ) else 1)) : ℤˣ) : R) =
        ∏ i : Fin n, (((if b i then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : R) := by
      rw [← Units.coeHom_apply, map_prod, Int.cast_prod]
      rfl
    rw [Units.val_mul, Int.cast_mul, hcoe, mul_assoc, ← Finset.prod_mul_distrib]
    have hsq : ∀ i : Fin n, (((if b i then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : R) *
        (((if b i then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : R) = 1 := by
      intro i; by_cases h : b i = true
      · rw [ite_pos' h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          neg_mul_neg, one_mul]
      · rw [ite_neg' h, Units.val_one, Int.cast_one, one_mul]
    simp_rw [hsq, Finset.prod_const_one, mul_one]
  trans (∑ τ : { τ : Equiv.Perm (Fin (2 * n)) // τ ∈ canonicalMatchings n },
      ∑ _π : Equiv.Perm (Fin n), ∑ _b : Fin n → Bool,
        (Equiv.Perm.sign τ.1 : R) • matchingMono R τ.1)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_perm, nsmul_eq_mul]
    rw [pfaffianPoly, Finset.smul_sum, ← Finset.sum_attach (canonicalMatchings n)]
    change ∑ τ : { τ // τ ∈ canonicalMatchings n }, _ = _
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, Nat.cast_mul, map_mul, map_natCast]
    ring
  · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ =>
      Finset.sum_congr rfl fun b _ => (hterm τ π b).symm

/-- **Elementary-Shear Congruence Invariance of the Pfaffian:**
Over any `[Field K] [CharZero K]`, `actForm (skewCongMat (elemShear a b t)) (pfaffianPoly K n) =
pfaffianPoly K n` for every `a ≠ b`. -/
theorem actForm_skewCongMat_elemShear_pfaffianPoly {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {a b : Fin (2 * n)} (hab : a ≠ b) (t : K) :
    actForm (skewCongMat (elemShear a b t)) (pfaffianPoly K n) = pfaffianPoly K n := by
  have hne : ((2 ^ n * n.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero n (by omega)) (Nat.factorial_ne_zero n))
  apply smul_right_injective (MvPolynomial (UpperIdx (2 * n)) K) hne
  change ((2 ^ n * n.factorial : ℕ) : K) •
      actForm (skewCongMat (elemShear a b t)) (pfaffianPoly K n) =
    ((2 ^ n * n.factorial : ℕ) : K) • pfaffianPoly K n
  rw [← map_smul, pfaffianPoly_eq_full_perm_sum K n, map_sum]
  simp_rw [map_smul, map_prod, actForm_skewCongMat_skewEntry]
  let f_ab : Fin (2 * n) → Fin (2 * n) := fun x => if x = a then b else x
  have hE : ∀ u v : Fin (2 * n),
      ∑ r : Fin (2 * n), ∑ s : Fin (2 * n),
        (elemShear a b t u r * elemShear a b t v s) • skewEntry K r s =
        skewEntry K u v +
          t • (if u = a ∨ v = a then skewEntry K (f_ab u) (f_ab v) else 0) := by
    intro u v
    have hE_entry : ∀ p q : Fin (2 * n),
        elemShear a b t p q = (if p = q then 1 else 0) + (if p = a ∧ q = b then t else 0) := by
      intro p q
      simp only [elemShear, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply]
      by_cases h1 : a = p <;> by_cases h2 : b = q <;> by_cases h3 : p = q <;>
        simp [h1, h2, h3, eq_comm]
    have hrow : ∀ p : Fin (2 * n), ∀ g : Fin (2 * n) → MvPolynomial (UpperIdx (2 * n)) K,
        ∑ r : Fin (2 * n), elemShear a b t p r • g r =
          g p + if p = a then t • g b else 0 := by
      intro p g
      simp_rw [hE_entry, add_smul]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ p) h
      · by_cases hpa : p = a
        · subst hpa
          rw [ite_pos' rfl, Finset.sum_eq_single b]
          · simp
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ b) h
        · rw [ite_neg' hpa]
          refine Finset.sum_eq_zero fun r _ => by simp [hpa]
    have h1 : ∑ r : Fin (2 * n), ∑ s : Fin (2 * n),
        (elemShear a b t u r * elemShear a b t v s) • skewEntry K r s =
        ∑ r : Fin (2 * n), elemShear a b t u r •
          (∑ s : Fin (2 * n), elemShear a b t v s • skewEntry K r s) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
    rw [h1]
    simp_rw [hrow v]
    rw [hrow u]
    by_cases hua : u = a
    · subst hua
      by_cases hva : v = u
      · subst hva
        simp only [skewEntry_self, ↓reduceIte, zero_add, add_zero, smul_zero, f_ab]
        rw [skewEntry_swap K b v, smul_neg, neg_add_cancel]
        simp
      · simp [f_ab, hva]
    · by_cases hva : v = a
      · subst hva; simp [f_ab, hua]
      · simp [hua, hva]
  have hprod_expand : ∀ σ : Equiv.Perm (Fin (2 * n)),
      (∏ i : Fin n, ∑ r : Fin (2 * n), ∑ s : Fin (2 * n),
          (elemShear a b t (σ (evenFin i)) r * elemShear a b t (σ (oddFin i)) s) • skewEntry K r s) =
        (∏ i : Fin n, skewEntry K (σ (evenFin i)) (σ (oddFin i))) +
          t • (∏ i : Fin n, skewEntry K (f_ab (σ (evenFin i))) (f_ab (σ (oddFin i)))) := by
    intro σ
    simp_rw [hE]
    let i₀ : Fin n := ⟨(σ⁻¹ a).1 / 2, by omega⟩
    have hi₀ : σ (evenFin i₀) = a ∨ σ (oddFin i₀) = a := by
      have h01 : (σ⁻¹ a).1 % 2 = 0 ∨ (σ⁻¹ a).1 % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · left
        have heq : evenFin i₀ = σ⁻¹ a := Fin.ext (by change 2 * ((σ⁻¹ a).1 / 2) = (σ⁻¹ a).1; omega)
        rw [heq]; simp
      · right
        have heq : oddFin i₀ = σ⁻¹ a := Fin.ext (by change 2 * ((σ⁻¹ a).1 / 2) + 1 = (σ⁻¹ a).1; omega)
        rw [heq]; simp
    have hother : ∀ i : Fin n, i ≠ i₀ →
        σ (evenFin i) ≠ a ∧ σ (oddFin i) ≠ a := by
      intro i hi
      constructor <;> intro h
      · apply hi; apply Fin.ext
        have : evenFin i = σ⁻¹ a := σ.injective (by simp [h])
        have hv := congrArg Fin.val this; dsimp [evenFin, i₀] at hv ⊢; omega
      · apply hi; apply Fin.ext
        have : oddFin i = σ⁻¹ a := σ.injective (by simp [h])
        have hv := congrArg Fin.val this; dsimp [oddFin, i₀] at hv ⊢; omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [ite_pos' hi₀, add_mul, smul_mul_assoc]
    have hprod_eq1 : ∏ i ∈ Finset.univ.erase i₀,
        (skewEntry K (σ (evenFin i)) (σ (oddFin i)) +
          t • if σ (evenFin i) = a ∨ σ (oddFin i) = a
              then skewEntry K (f_ab (σ (evenFin i))) (f_ab (σ (oddFin i))) else 0) =
        ∏ i ∈ Finset.univ.erase i₀, skewEntry K (σ (evenFin i)) (σ (oddFin i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := hother i (Finset.ne_of_mem_erase hi)
      simp [h1, h2]
    have hprod_eq2 : ∏ i ∈ Finset.univ.erase i₀,
        skewEntry K (f_ab (σ (evenFin i))) (f_ab (σ (oddFin i))) =
        ∏ i ∈ Finset.univ.erase i₀, skewEntry K (σ (evenFin i)) (σ (oddFin i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := hother i (Finset.ne_of_mem_erase hi)
      simp [f_ab, h1, h2]
    rw [hprod_eq1, hprod_eq2]
  simp_rw [hprod_expand, smul_add, Finset.sum_add_distrib]
  have hcancel : ∑ σ : Equiv.Perm (Fin (2 * n)),
      (Equiv.Perm.sign σ : K) •
        (t • ∏ i : Fin n, skewEntry K (f_ab (σ (evenFin i))) (f_ab (σ (oddFin i)))) = 0 := by
    let S := ∑ σ : Equiv.Perm (Fin (2 * n)),
      (Equiv.Perm.sign σ : K) •
        (t • ∏ i : Fin n, skewEntry K (f_ab (σ (evenFin i))) (f_ab (σ (oddFin i))))
    have hneg : S = -S := by
      dsimp only [S]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (Equiv.Perm.sign (Equiv.swap a b * σ) : K) •
          (t • ∏ i : Fin n, skewEntry K (f_ab ((Equiv.swap a b * σ) (evenFin i)))
            (f_ab ((Equiv.swap a b * σ) (oddFin i)))) =
        -((Equiv.Perm.sign σ : K) •
          (t • ∏ i : Fin n, skewEntry K (f_ab (σ (evenFin i))) (f_ab (σ (oddFin i)))))
      rw [map_mul, Equiv.Perm.sign_swap hab, neg_one_mul, Units.val_neg, Int.cast_neg, neg_smul]
      congr 3
      refine Finset.prod_congr rfl fun i _ => ?_
      have hf : ∀ x : Fin (2 * n), f_ab ((Equiv.swap a b) x) = f_ab x := by
        intro x
        by_cases hxa : x = a
        · subst hxa; simp [f_ab, Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb; simp [f_ab, Equiv.swap_apply_right]
          · simp [f_ab, Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hf]
    have h2 : (2 : K) • S = 0 := by
      rw [two_smul]
      calc S + S = S + (-S) := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel S
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hcancel, add_zero]

/-- Column-shear congruence invariance of `pfaffianPoly`. -/
theorem actForm_skewCongMat_colShearMat_pfaffianPoly {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (a : Fin (2 * n)) (u : Fin (2 * n) → K) :
    actForm (skewCongMat (colShearMat a u)) (pfaffianPoly K n) = pfaffianPoly K n := by
  classical
  have hsingle : ∀ (p : Fin (2 * n)) (c : K), p ≠ a →
      colShearMat a (Pi.single p c) = elemShear p a c := by
    intro p c hpa
    ext r s
    simp only [colShearMat_apply, elemShear, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, Pi.single_apply]
    by_cases hrp : p = r
    · subst hrp
      by_cases hsa : a = s
      · subst hsa; simp [hpa]
      · by_cases hrs : p = s
        · subst hrs; simp [hpa, hsa]
        · simp [hrs, hsa, Ne.symm hsa]
    · by_cases hsa : a = s
      · subst hsa
        by_cases hrs : r = a
        · subst hrs; simp [hrp]
        · simp [hrs, hrp, Ne.symm hrp]
      · by_cases hrs : r = s
        · subst hrs; simp [hrp, hsa, Ne.symm hsa]
        · simp [hrs, hrp, hsa, Ne.symm hsa]
  have hgen : ∀ s : Finset (Fin (2 * n)),
      actForm (skewCongMat (colShearMat a (fun p => if p ∈ s then u p else 0))) (pfaffianPoly K n) =
        pfaffianPoly K n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h0 : (fun p : Fin (2 * n) => if p ∈ (∅ : Finset _) then u p else 0) = 0 := by
          funext p; simp
        rw [h0, colShearMat_zero, skewCongMat_one, actForm_one, AlgHom.id_apply]
    | insert b s hb ih =>
        by_cases hba : b = a
        · subst hba
          have heq : colShearMat b (fun p => if p ∈ insert b s then u p else 0) =
              colShearMat b (fun p => if p ∈ s then u p else 0) := by
            ext p q; by_cases hpb : p = b <;> simp [colShearMat_apply, hpb]
          rw [heq]; exact ih
        · have hdecomp : (fun p => if p ∈ insert b s then u p else 0) =
              (fun p => if p ∈ s then u p else 0) + Pi.single b (u b) := by
            funext p
            simp only [Pi.add_apply, Pi.single_apply, Finset.mem_insert]
            by_cases hpb : p = b
            · subst hpb; simp [hb]
            · simp [hpb]
          rw [hdecomp, ← colShearMat_mul, ← skewCongMat_mul, ← actForm_actForm,
            hsingle b (u b) hba, ih, actForm_skewCongMat_elemShear_pfaffianPoly hba (u b)]
  have huniv : (fun p : Fin (2 * n) => if p ∈ (Finset.univ : Finset _) then u p else 0) = u := by
    funext p; simp
  simpa [huniv] using hgen Finset.univ

/-- `twoColShearMat` congruence invariance of `pfaffianPoly`. -/
theorem actForm_skewCongMat_twoColShearMat_pfaffianPoly {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (a b : Fin (2 * n)) (u v : Fin (2 * n) → K) :
    actForm (skewCongMat (twoColShearMat a b u v)) (pfaffianPoly K n) = pfaffianPoly K n := by
  rw [twoColShearMat, ← skewCongMat_mul, ← actForm_actForm,
    actForm_skewCongMat_colShearMat_pfaffianPoly,
    actForm_skewCongMat_colShearMat_pfaffianPoly]

/-- Canonical edge inclusion `UpperIdx (2 * m) → UpperIdx (2 * (m + 1))` keeping indices `< 2m`. -/
def pfCastEmb (m : ℕ) : UpperIdx (2 * m) → UpperIdx (2 * (m + 1)) :=
  fun e => ⟨(Fin.castLE (by omega) e.1.1, Fin.castLE (by omega) e.1.2), e.2⟩

/-- `pfCastEmb m` is injective. -/
theorem pfCastEmb_injective (m : ℕ) : Function.Injective (pfCastEmb m) := by
  intro e₁ e₂ h
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  exact Prod.ext (Fin.ext (congrArg (fun p => p.1.1) hv)) (Fin.ext (congrArg (fun p => p.2.1) hv))

/-- Last edge `(2m, 2m + 1)` in `UpperIdx (2 * (m + 1))` (the repaired index `∂_{2n-1, 2n}` for
Example 4.2, correcting the printed index typo `∂_{n-1, n}`). -/
def pfLastEdge (m : ℕ) : UpperIdx (2 * (m + 1)) :=
  ⟨(⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩), by simp [Fin.lt_def]⟩

/-- Exact partial derivative `∂_{2m, 2m+1} pf_{m+1} = rename (pfCastEmb m) (pf_m)`. -/
theorem pderiv_lastEdge_pfaffianPoly_succ (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial.pderiv (pfLastEdge m) (pfaffianPoly R (m + 1)) =
      MvPolynomial.rename (pfCastEmb m) (pfaffianPoly R m) := by
  classical
  have h1 : MvPolynomial.pderiv (pfLastEdge m) (pfaffianPoly R (m + 1)) =
      contract (MvPolynomial.X (pfLastEdge m)) (pfaffianPoly R (m + 1)) := by
    rw [← diffAction_X_eq_pderiv,
      diffAction_eq_contract_of_isMultilinear _ (pfaffianPoly_isMultilinear R (m + 1))]
  rw [h1]
  let liftPerm : Equiv.Perm (Fin (2 * m)) → Equiv.Perm (Fin (2 * (m + 1))) :=
    extendPermLE (by omega : 2 * m ≤ 2 * (m + 1))
  have hlift_can : ∀ {τ : Equiv.Perm (Fin (2 * m))},
      τ ∈ canonicalMatchings m → liftPerm τ ∈ canonicalMatchings (m + 1) := by
    intro τ hτ
    rcases (Finset.mem_filter.mp hτ).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      by_cases hi : i.1 < m
      · let i' : Fin m := ⟨i.1, hi⟩
        have he : evenFin i = Fin.castLE (by omega) (evenFin i') := Fin.ext rfl
        have ho : oddFin i = Fin.castLE (by omega) (oddFin i') := Fin.ext rfl
        rw [he, ho, extendPermLE_castLE, extendPermLE_castLE]; exact h1 i'
      · have him : i.1 = m := by omega
        have he : evenFin i = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp [evenFin]; omega)
        have ho : oddFin i = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp [oddFin]; omega)
        rw [he, ho, extendPermLE_of_ge _ _ (by dsimp; omega),
          extendPermLE_of_ge _ _ (by dsimp; omega)]
        simp [Fin.lt_def]
    · intro i j hij
      by_cases hj : j.1 < m
      · let i' : Fin m := ⟨i.1, lt_trans hij hj⟩
        let j' : Fin m := ⟨j.1, hj⟩
        have hei : evenFin i = Fin.castLE (by omega) (evenFin i') := Fin.ext rfl
        have hej : evenFin j = Fin.castLE (by omega) (evenFin j') := Fin.ext rfl
        rw [hei, hej, extendPermLE_castLE, extendPermLE_castLE]
        exact h2 i' j' hij
      · have hjm : j.1 = m := by omega
        let i' : Fin m := ⟨i.1, by omega⟩
        have hei : evenFin i = Fin.castLE (by omega) (evenFin i') := Fin.ext rfl
        have hej : evenFin j = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp [evenFin]; omega)
        rw [hei, hej, extendPermLE_castLE, extendPermLE_of_ge _ _ (by dsimp; omega)]
        exact (τ (evenFin i')).2
  have hlift_fp : ∀ (τ : Equiv.Perm (Fin (2 * m))), τ ∈ canonicalMatchings m →
      Finsupp.single (pfLastEdge m) 1 + (matchingFinsupp τ).mapDomain (pfCastEmb m) =
        matchingFinsupp (liftPerm τ) := by
    intro τ hτ
    unfold matchingFinsupp
    rw [Finsupp.mapDomain_finsetSum]
    simp_rw [Finsupp.mapDomain_single]
    rw [Fin.sum_univ_castSucc, add_comm (Finsupp.single (pfLastEdge m) 1)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hlt := (Finset.mem_filter.mp hτ).2.1 i
      have hlt2 := (Finset.mem_filter.mp (hlift_can hτ)).2.1 i.castSucc
      rw [matchingEdge_of_lt hlt, matchingEdge_of_lt hlt2]
      apply Subtype.ext
      have he : evenFin i.castSucc = Fin.castLE (by omega) (evenFin i) := Fin.ext rfl
      have ho : oddFin i.castSucc = Fin.castLE (by omega) (oddFin i) := Fin.ext rfl
      exact Prod.ext (by dsimp [pfCastEmb]; rw [he, extendPermLE_castLE])
        (by dsimp [pfCastEmb]; rw [ho, extendPermLE_castLE])
    · congr 1
      have hlt2 := (Finset.mem_filter.mp (hlift_can hτ)).2.1 (Fin.last m)
      rw [matchingEdge_of_lt hlt2]
      apply Subtype.ext
      have he : evenFin (Fin.last m) = ⟨2 * m, by omega⟩ := Fin.ext rfl
      have ho : oddFin (Fin.last m) = ⟨2 * m + 1, by omega⟩ := Fin.ext rfl
      exact Prod.ext (by dsimp [pfLastEdge]; rw [he, extendPermLE_of_ge _ _ (by dsimp; omega)])
        (by dsimp [pfLastEdge]; rw [ho, extendPermLE_of_ge _ _ (by dsimp; omega)])
  ext γ
  rw [coeff_contract_X]
  by_cases hmem : ∃ τ ∈ canonicalMatchings m, γ = (matchingFinsupp τ).mapDomain (pfCastEmb m)
  · rcases hmem with ⟨τ, hτ, rfl⟩
    rw [hlift_fp τ hτ, coeff_pfaffianPoly_matching (hlift_can hτ),
      MvPolynomial.coeff_rename_mapDomain _ (pfCastEmb_injective m),
      coeff_pfaffianPoly_matching hτ, sign_extendPermLE]
  · have hL : (pfaffianPoly R (m + 1)).coeff (Finsupp.single (pfLastEdge m) 1 + γ) = 0 := by
      apply coeff_pfaffianPoly_eq_zero_of_not_matching
      intro σ hσ hσeq
      apply hmem
      have hlast_mem : ∃ j : Fin (m + 1), matchingEdge σ j = pfLastEdge m := by
        have hv := congrArg (fun f : UpperIdx (2 * (m + 1)) →₀ ℕ => f (pfLastEdge m)) hσeq
        unfold matchingFinsupp at hv
        rw [Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hv
        by_contra hnot
        push Not at hnot
        have h0 : (∑ i : Fin (m + 1), Finsupp.single (matchingEdge σ i) (1 : ℕ) (pfLastEdge m)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (hnot i).symm
        rw [h0] at hv; omega
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hσ1, hσ2⟩
      rcases hlast_mem with ⟨j, hj⟩
      rw [matchingEdge_of_lt (hσ1 j)] at hj
      have hj_even : σ (evenFin j) = ⟨2 * m, by omega⟩ :=
        congrArg (fun x : UpperIdx (2 * (m + 1)) => x.1.1) hj
      have hj_odd : σ (oddFin j) = ⟨2 * m + 1, by omega⟩ :=
        congrArg (fun x : UpperIdx (2 * (m + 1)) => x.1.2) hj
      have hjm : j = Fin.last m := by
        by_contra hne
        have hjlt : j < Fin.last m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hne
        have hlt1 := hσ2 j (Fin.last m) hjlt
        have hlt2 := hσ1 (Fin.last m)
        rw [hj_even] at hlt1
        have h1 : 2 * m < (σ (evenFin (Fin.last m))).1 := hlt1
        have h2 : (σ (evenFin (Fin.last m))).1 < (σ (oddFin (Fin.last m))).1 := hlt2
        have h3 : (σ (oddFin (Fin.last m))).1 < 2 * (m + 1) := (σ (oddFin (Fin.last m))).2
        omega
      rw [hjm] at hj_even hj_odd
      have hlt2m : ∀ k : Fin (2 * m), (σ (Fin.castLE (by omega) k)).1 < 2 * m := by
        intro k
        have hne1 : σ (Fin.castLE (by omega) k) ≠ ⟨2 * m, by omega⟩ := by
          rw [← hj_even]; intro h
          have hv := congrArg Fin.val (σ.injective h); dsimp [evenFin, Fin.last] at hv; omega
        have hne2 : σ (Fin.castLE (by omega) k) ≠ ⟨2 * m + 1, by omega⟩ := by
          rw [← hj_odd]; intro h
          have hv := congrArg Fin.val (σ.injective h); dsimp [oddFin, Fin.last] at hv; omega
        have hlt := (σ (Fin.castLE (by omega) k)).2
        have h1 : (σ (Fin.castLE (by omega) k)).1 ≠ 2 * m := fun h => hne1 (Fin.ext h)
        have h2 : (σ (Fin.castLE (by omega) k)).1 ≠ 2 * m + 1 := fun h => hne2 (Fin.ext h)
        omega
      let τFun : Fin (2 * m) → Fin (2 * m) := fun k => ⟨(σ (Fin.castLE (by omega) k)).1, hlt2m k⟩
      have hτ_inj : Function.Injective τFun := fun k₁ k₂ h => by
        have h1 : σ (Fin.castLE (by omega) k₁) = σ (Fin.castLE (by omega) k₂) :=
          Fin.ext (congrArg Fin.val h : _)
        exact Fin.castLE_injective _ (σ.injective h1)
      let τ : Equiv.Perm (Fin (2 * m)) := Equiv.ofBijective τFun ((Finite.injective_iff_bijective).mp hτ_inj)
      have hτ_can : τ ∈ canonicalMatchings m := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i; exact hσ1 i.castSucc
        · intro i₁ i₂ hlt; exact hσ2 i₁.castSucc i₂.castSucc hlt
      have hσ_eq : σ = liftPerm τ := by
        ext k
        by_cases hk : k.1 < 2 * m
        · let k' : Fin (2 * m) := ⟨k.1, hk⟩
          have hk_eq : k = Fin.castLE (by omega) k' := Fin.ext rfl
          rw [hk_eq, extendPermLE_castLE]; rfl
        · by_cases hk1 : k.1 = 2 * m
          · have hk_eq : k = ⟨2 * m, by omega⟩ := Fin.ext hk1
            rw [hk_eq, extendPermLE_of_ge _ _ (by dsimp; omega)]
            exact congrArg Fin.val hj_even
          · have hk2 : k.1 = 2 * m + 1 := by omega
            have hk_eq : k = ⟨2 * m + 1, by omega⟩ := Fin.ext hk2
            rw [hk_eq, extendPermLE_of_ge _ _ (by dsimp; omega)]
            exact congrArg Fin.val hj_odd
      refine ⟨τ, hτ_can, ?_⟩
      rw [hσ_eq, ← hlift_fp τ hτ_can] at hσeq
      exact (add_left_cancel hσeq).symm
    have hR : (MvPolynomial.rename (pfCastEmb m) (pfaffianPoly R m)).coeff γ = 0 := by
      rw [pfaffianPoly, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [map_smul, matchingMono_eq_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ite_neg' (fun h => hmem ⟨τ, hτ, h.symm⟩), smul_zero]
    rw [hL, hR]

/-! ## Section 3: Combinatorial Apolarity of Generic Symmetric Determinants (`sdet_n`) -/

/-! ### Section 3.1: Catalan & Narayana Exact Arithmetic -/

/-- The `k`-th Catalan number `C_k = (2k).choose k / (k + 1)`. -/
def catalanNat (k : ℕ) : ℕ := (2 * k).choose k / (k + 1)

/-- The Narayana number `N(n, k) = n.choose k * n.choose (k - 1) / n`. -/
def narayanaNat (n k : ℕ) : ℕ := n.choose k * n.choose (k - 1) / n

/-- Exact Catalan divisibility and difference identity:
`(k + 1) * catalanNat k = (2 * k).choose k` and
`catalanNat k = (2 * k).choose k - (2 * k).choose (k + 1)`. -/
theorem catalanNat_mul_succ (k : ℕ) :
    (k + 1) * catalanNat k = (2 * k).choose k ∧
    catalanNat k = (2 * k).choose k - (2 * k).choose (k + 1) := by
  have h1 : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
    have h := Nat.choose_succ_right_eq (2 * k) k
    simpa [show 2 * k - k = k by omega] using h
  have hle : (2 * k).choose (k + 1) ≤ (2 * k).choose k := by nlinarith
  have hmul : (k + 1) * ((2 * k).choose k - (2 * k).choose (k + 1)) = (2 * k).choose k := by
    zify [hle] at h1 ⊢; linarith
  have hdiv : catalanNat k = (2 * k).choose k - (2 * k).choose (k + 1) := by
    unfold catalanNat
    conv_lhs => rw [← hmul]
    exact Nat.mul_div_cancel_left _ (Nat.succ_pos k)
  exact ⟨by rw [hdiv]; exact hmul, hdiv⟩

/-- Exact Narayana determinant identity for `t ≤ n`:
`(n + 1) * narayanaNat (n + 1) (t + 1) = (n + 1).choose (t + 1) * (n + 1).choose t` and
`narayanaNat (n + 1) (t + 1) = n.choose t ^ 2 - (if t = 0 then 0 else n.choose (t - 1) * n.choose (t + 1))`. -/
theorem narayanaNat_eq_choose_sub {n t : ℕ} (ht : t ≤ n) :
    (n + 1) * narayanaNat (n + 1) (t + 1) = (n + 1).choose (t + 1) * (n + 1).choose t ∧
    narayanaNat (n + 1) (t + 1) =
      n.choose t ^ 2 - (if t = 0 then 0 else n.choose (t - 1) * n.choose (t + 1)) := by
  cases t with
  | zero =>
      simp [narayanaNat]
  | succ u =>
      have hu : u + 1 ≤ n := ht
      have hA : n.choose (u + 1) * (u + 1) = n.choose u * (n - u) := Nat.choose_succ_right_eq n u
      have hB : n.choose (u + 2) * (u + 2) = n.choose (u + 1) * (n - (u + 1)) :=
        Nat.choose_succ_right_eq n (u + 1)
      have hP1 : (n + 1).choose (u + 1) = n.choose u + n.choose (u + 1) :=
        Nat.choose_succ_succ n u
      have hP2 : (n + 1).choose (u + 2) = n.choose (u + 1) + n.choose (u + 2) :=
        Nat.choose_succ_succ n (u + 1)
      have hcross : n.choose u * n.choose (u + 2) * ((u + 2) * (n - u)) =
          n.choose (u + 1) ^ 2 * ((u + 1) * (n - (u + 1))) := by
        calc
          n.choose u * n.choose (u + 2) * ((u + 2) * (n - u))
              = (n.choose u * (n - u)) * (n.choose (u + 2) * (u + 2)) := by ring
          _ = (n.choose (u + 1) * (u + 1)) * (n.choose (u + 1) * (n - (u + 1))) := by rw [← hA, hB]
          _ = n.choose (u + 1) ^ 2 * ((u + 1) * (n - (u + 1))) := by ring
      have hle : n.choose u * n.choose (u + 2) ≤ n.choose (u + 1) ^ 2 := by
        have hpos : 0 < (u + 2) * (n - u) := Nat.mul_pos (by omega) (by omega)
        have hcmp : (u + 1) * (n - (u + 1)) ≤ (u + 2) * (n - u) := by
          have h1 : n - (u + 1) ≤ n - u := by omega
          have h2 : u + 1 ≤ u + 2 := by omega
          exact Nat.mul_le_mul h2 h1
        have hmul_le : n.choose u * n.choose (u + 2) * ((u + 2) * (n - u)) ≤
            n.choose (u + 1) ^ 2 * ((u + 2) * (n - u)) := by
          rw [hcross]; exact Nat.mul_le_mul_left _ hcmp
        exact Nat.le_of_mul_le_mul_right hmul_le hpos
      have hprod : (n + 1) * (n.choose (u + 1) ^ 2 - n.choose u * n.choose (u + 2)) =
          (n + 1).choose (u + 2) * (n + 1).choose (u + 1) := by
        have hpos : (u + 1) * (u + 2) ≠ 0 := by positivity
        apply mul_left_cancel₀ hpos
        have hAZ : (n.choose (u + 1) : ℤ) * (u + 1) = (n.choose u : ℤ) * ((n : ℤ) - u) := by
          zify [show u ≤ n by omega] at hA; exact hA
        have hBZ : (n.choose (u + 2) : ℤ) * (u + 2) = (n.choose (u + 1) : ℤ) * ((n : ℤ) - (u + 1)) := by
          zify [hu] at hB; exact hB
        have hP1Z : ((n + 1).choose (u + 1) : ℤ) = (n.choose u : ℤ) + (n.choose (u + 1) : ℤ) := by
          exact_mod_cast hP1
        have hP2Z : ((n + 1).choose (u + 2) : ℤ) = (n.choose (u + 1) : ℤ) + (n.choose (u + 2) : ℤ) := by
          exact_mod_cast hP2
        zify [hle]
        rw [hP1Z, hP2Z]
        have hL1 : ((u : ℤ) + 1) * ((n.choose u : ℤ) + (n.choose (u + 1) : ℤ)) =
            ((n : ℤ) + 1) * (n.choose u : ℤ) := by
          have : (n.choose (u + 1) : ℤ) * ((u : ℤ) + 1) = (n.choose u : ℤ) * ((n : ℤ) - u) := hAZ
          linarith
        have hL2 : ((u : ℤ) + 2) * ((n.choose (u + 1) : ℤ) + (n.choose (u + 2) : ℤ)) =
            ((n : ℤ) + 1) * (n.choose (u + 1) : ℤ) := by
          have : (n.choose (u + 2) : ℤ) * ((u : ℤ) + 2) =
              (n.choose (u + 1) : ℤ) * ((n : ℤ) - ((u : ℤ) + 1)) := hBZ
          linarith
        calc
          (((u : ℤ) + 1) * ((u : ℤ) + 2)) *
              (((n : ℤ) + 1) * ((n.choose (u + 1) : ℤ) ^ 2 - (n.choose u : ℤ) * (n.choose (u + 2) : ℤ)))
              = ((n : ℤ) + 1) * (((u : ℤ) + 2) * ((n.choose (u + 1) : ℤ) * ((u : ℤ) + 1)) *
                  (n.choose (u + 1) : ℤ) -
                  ((u : ℤ) + 1) * (n.choose u : ℤ) * ((n.choose (u + 2) : ℤ) * ((u : ℤ) + 2))) := by
                ring
          _ = ((n : ℤ) + 1) * (((u : ℤ) + 2) * ((n.choose u : ℤ) * ((n : ℤ) - u)) *
                  (n.choose (u + 1) : ℤ) -
                  ((u : ℤ) + 1) * (n.choose u : ℤ) *
                    ((n.choose (u + 1) : ℤ) * ((n : ℤ) - ((u : ℤ) + 1)))) := by
                rw [hAZ, hBZ]
          _ = (((n : ℤ) + 1) * (n.choose u : ℤ)) * (((n : ℤ) + 1) * (n.choose (u + 1) : ℤ)) := by
                ring
          _ = (((u : ℤ) + 1) * ((n.choose u : ℤ) + (n.choose (u + 1) : ℤ))) *
                (((u : ℤ) + 2) * ((n.choose (u + 1) : ℤ) + (n.choose (u + 2) : ℤ))) := by
                rw [← hL1, ← hL2]
          _ = (((u : ℤ) + 1) * ((u : ℤ) + 2)) *
                (((n.choose (u + 1) : ℤ) + (n.choose (u + 2) : ℤ)) *
                  ((n.choose u : ℤ) + (n.choose (u + 1) : ℤ))) := by
                ring
      have hdiv : narayanaNat (n + 1) (u + 2) =
          n.choose (u + 1) ^ 2 - n.choose u * n.choose (u + 2) := by
        unfold narayanaNat
        rw [show u + 2 - 1 = u + 1 by omega, ← hprod, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
      exact ⟨by rw [hdiv]; exact hprod, by simp [hdiv]⟩

/-- **Catalan Sum of Narayana Numbers (`sum_narayanaNat_eq_catalanNat`):**
For every `n : ℕ`, `∑ t ∈ Finset.range (n + 1), narayanaNat (n + 1) (t + 1) = catalanNat (n + 1)`. -/
theorem sum_narayanaNat_eq_catalanNat (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), narayanaNat (n + 1) (t + 1) = catalanNat (n + 1) := by
  have hmul1 : (n + 1) * ∑ t ∈ Finset.range (n + 1), narayanaNat (n + 1) (t + 1) =
      (2 * n + 2).choose n := by
    rw [Finset.mul_sum]
    have hstep : ∀ t ∈ Finset.range (n + 1),
        (n + 1) * narayanaNat (n + 1) (t + 1) = (n + 1).choose t * (n + 1).choose (n - t) := by
      intro t ht
      have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [(narayanaNat_eq_choose_sub htn).1, mul_comm]
      congr 1
      have hsym := Nat.choose_symm (by omega : t + 1 ≤ n + 1)
      rw [show n + 1 - (t + 1) = n - t by omega] at hsym
      exact hsym.symm
    rw [Finset.sum_congr rfl hstep]
    have hv := Nat.add_choose_eq (n + 1) (n + 1) n
    rw [show (n + 1) + (n + 1) = 2 * n + 2 by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n + 1).choose i * (n + 1).choose j) n] at hv
    exact hv.symm
  have hstep2 : (2 * n + 2).choose (n + 1) * (n + 1) = (2 * n + 2).choose n * (n + 2) := by
    have h := Nat.choose_succ_right_eq (2 * n + 2) n
    simpa [show 2 * n + 2 - n = n + 2 by omega] using h
  have hcat := (catalanNat_mul_succ (n + 1)).1
  have hpos : (n + 1) * (n + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  have heq2 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [heq2] at hcat
  nlinarith

/-! ### Section 3.2: Generic Symmetric Matrix, `sdetPoly`, `SL_n` Invariance, and `pderiv` -/

/-- Canonical symmetric matrix entry index `symIdx i j ∈ UpperLeIdx n` with `symIdx j i = symIdx i j`. -/
def symIdx {n : ℕ} (i j : Fin n) : UpperLeIdx n :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

/-- Symmetry of `symIdx`: `symIdx j i = symIdx i j`. -/
theorem symIdx_comm {n : ℕ} (i j : Fin n) : symIdx j i = symIdx i j := by
  unfold symIdx
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [dite_neg' (not_le_of_gt hlt), dite_pos' (le_of_lt hlt)]
  · simp
  · rw [dite_pos' (le_of_lt hgt), dite_neg' (not_le_of_gt hgt)]

/-- `symIdx i j = ⟨(i, j), hij⟩` when `i ≤ j`. -/
@[simp] theorem symIdx_of_le {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    symIdx i j = ⟨(i, j), hij⟩ := by
  simp [symIdx, hij]

/-- `symIdx i i = ⟨(i, i), le_refl i⟩`. -/
@[simp] theorem symIdx_self {n : ℕ} (i : Fin n) :
    symIdx i i = ⟨(i, i), le_refl i⟩ := by
  simp [symIdx]

/-- Equality criterion for `symIdx`: unordered pairs match iff `(i = a ∧ j = b) ∨ (i = b ∧ j = a)`. -/
theorem symIdx_eq_iff {n : ℕ} (i j a b : Fin n) :
    symIdx i j = symIdx a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    unfold symIdx at hv
    by_cases h1 : i ≤ j <;> by_cases h2 : a ≤ b
    · rw [dite_pos' h1, dite_pos' h2] at hv; dsimp only at hv
      exact Or.inl ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    · rw [dite_pos' h1, dite_neg' h2] at hv; dsimp only at hv
      exact Or.inr ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    · rw [dite_neg' h1, dite_pos' h2] at hv; dsimp only at hv
      exact Or.inr ⟨congrArg Prod.snd hv, congrArg Prod.fst hv⟩
    · rw [dite_neg' h1, dite_neg' h2] at hv; dsimp only at hv
      exact Or.inl ⟨congrArg Prod.snd hv, congrArg Prod.fst hv⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact symIdx_comm _ _

/-- Generic `n × n` symmetric matrix `X_{i,j} = X (symIdx i j)`. -/
noncomputable def symMat (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (UpperLeIdx n) R) :=
  Matrix.of fun i j => MvPolynomial.X (symIdx i j)

/-- Generic symmetric determinant `sdet_n = det(symMat R n)`. -/
noncomputable def sdetPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (UpperLeIdx n) R :=
  (symMat R n).det

/-- Arbitrary `t × t` symmetric submatrix determinant `det((symMat R n).submatrix f g)`. -/
noncomputable def sdetSubDet (R : Type*) [CommRing R] {n t : ℕ} (f g : Fin t → Fin n) :
    MvPolynomial (UpperLeIdx n) R :=
  ((symMat R n).submatrix f g).det

/-- Canonical `t × t` symmetric minor indexed by `I, J : Finset (Fin n)` of size `t`. -/
noncomputable def sdetMinor (R : Type*) [CommRing R] {n t : ℕ}
    (I J : Finset (Fin n)) (hI : I.card = t) (hJ : J.card = t) :
    MvPolynomial (UpperLeIdx n) R :=
  sdetSubDet R (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)

/-- Subspace of `S_t` spanned by all `t × t` minors of `symMat K n`. -/
noncomputable def sdetMinorSpace (K : Type*) [Field K] (n t : ℕ) :
    Submodule K (MvPolynomial (UpperLeIdx n) K) :=
  Submodule.span K { p | ∃ (I J : Finset (Fin n)) (hI : I.card = t) (hJ : J.card = t),
    p = sdetMinor K I J hI hJ }

/-- Every `sdetSubDet R f g` is homogeneous of degree `t`. -/
theorem sdetSubDet_isHomogeneous (R : Type*) [CommRing R] {n t : ℕ} (f g : Fin t → Fin n) :
    (sdetSubDet R f g).IsHomogeneous t := by
  unfold sdetSubDet
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : (∏ i : Fin t, (symMat R n).submatrix f g (σ i) i).IsHomogeneous t := by
    have hgen : ∀ s : Finset (Fin t),
        (∏ i ∈ s, (MvPolynomial.X (symIdx (f (σ i)) (g i)) :
          MvPolynomial (UpperLeIdx n) R)).IsHomogeneous s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hm := (MvPolynomial.isHomogeneous_X R (symIdx (f (σ a)) (g a))).mul ih
          rwa [add_comm] at hm
    change (∏ i : Fin t, MvPolynomial.X (symIdx (f (σ i)) (g i))).IsHomogeneous t
    simpa using hgen Finset.univ
  rw [Units.smul_def, zsmul_eq_mul,
    ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (UpperLeIdx n) R)]
  have hm := (MvPolynomial.isHomogeneous_C (UpperLeIdx n) ((Equiv.Perm.sign σ : ℤ) : R)).mul hprod
  rwa [zero_add] at hm

/-- `sdetPoly R n` is homogeneous of degree `n`. -/
theorem sdetPoly_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (sdetPoly R n).IsHomogeneous n :=
  sdetSubDet_isHomogeneous R id id

/-- Linear congruence matrix on `UpperLeIdx n` induced by `X ↦ A * X * Aᵀ`. -/
def symCongMat {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (UpperLeIdx n) (UpperLeIdx n) R :=
  Matrix.of fun e' e =>
    if e'.1.1 = e'.1.2 then A e.1.1 e'.1.1 * A e.1.2 e'.1.1
    else A e.1.1 e'.1.1 * A e.1.2 e'.1.2 + A e.1.1 e'.1.2 * A e.1.2 e'.1.1

/-- `actForm (symCongMat A)` evaluates on `X (symIdx i j)` as `(A * X * Aᵀ)_{i, j}`. -/
theorem actForm_symCongMat_X {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    actForm (symCongMat A) (MvPolynomial.X (symIdx i j)) =
      (A.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) * symMat R n *
        A.transpose.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R)) i j := by
  -- Expand RHS as `∑ r s, (A i r * A j s) • X (symIdx r s)` and group by `symIdx r s`
  have hrhs : (A.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) * symMat R n *
      A.transpose.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R)) i j =
      ∑ r : Fin n, ∑ s : Fin n, (A i r * A j s) • MvPolynomial.X (symIdx r s) := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, symMat, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]; ring
  rw [hrhs, ← Fintype.sum_prod_type']
  have hsplit : (Finset.univ : Finset (Fin n × Fin n)) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) ∪
      ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
       (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1)) := by
    ext ⟨r, s⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy r s with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hsum_le : ∑ p : Fin n × Fin n, (A i p.1 * A j p.2) • MvPolynomial.X (symIdx p.1 p.2) =
      ∑ e' : UpperLeIdx n,
        (if e'.1.1 = e'.1.2 then A i e'.1.1 * A j e'.1.1
         else A i e'.1.1 * A j e'.1.2 + A i e'.1.2 * A j e'.1.1) •
          (MvPolynomial.X e' : MvPolynomial (UpperLeIdx n) R) := by
    rw [hsplit, Finset.sum_union, Finset.sum_union]
    · have hEq : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
          (A i p.1 * A j p.2) • (MvPolynomial.X (symIdx p.1 p.2) : MvPolynomial (UpperLeIdx n) R) =
          ∑ e' ∈ Finset.univ.filter (fun e' : UpperLeIdx n => e'.1.1 = e'.1.2),
            (A i e'.1.1 * A j e'.1.1) • (MvPolynomial.X e' : MvPolynomial (UpperLeIdx n) R) := by
        refine Finset.sum_bij
          (fun p hp => (⟨p, le_of_eq (Finset.mem_filter.mp hp).2⟩ : UpperLeIdx n))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e' he' => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩, rfl⟩)
          (fun p hp => by
            rcases p with ⟨r, s⟩
            have h : r = s := (Finset.mem_filter.mp hp).2
            subst h; rw [symIdx_self])
      have hLt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
          (A i p.1 * A j p.2) • (MvPolynomial.X (symIdx p.1 p.2) : MvPolynomial (UpperLeIdx n) R) =
          ∑ e' ∈ Finset.univ.filter (fun e' : UpperLeIdx n => e'.1.1 ≠ e'.1.2),
            (A i e'.1.1 * A j e'.1.2) • (MvPolynomial.X e' : MvPolynomial (UpperLeIdx n) R) := by
        refine Finset.sum_bij
          (fun p hp => (⟨p, le_of_lt (Finset.mem_filter.mp hp).2⟩ : UpperLeIdx n))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e' he' => ⟨e'.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_ne e'.2 (Finset.mem_filter.mp he').2⟩, rfl⟩)
          (fun p hp => by rw [symIdx_of_le (le_of_lt (Finset.mem_filter.mp hp).2)])
      have hGt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
          (A i p.1 * A j p.2) • (MvPolynomial.X (symIdx p.1 p.2) : MvPolynomial (UpperLeIdx n) R) =
          ∑ e' ∈ Finset.univ.filter (fun e' : UpperLeIdx n => e'.1.1 ≠ e'.1.2),
            (A i e'.1.2 * A j e'.1.1) • (MvPolynomial.X e' : MvPolynomial (UpperLeIdx n) R) := by
        refine Finset.sum_bij
          (fun p hp => (⟨(p.2, p.1), le_of_lt (Finset.mem_filter.mp hp).2⟩ : UpperLeIdx n))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => by
            have hv := congrArg Subtype.val h
            exact Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv))
          (fun e' he' => ⟨(e'.1.2, e'.1.1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_le_of_ne e'.2 (Finset.mem_filter.mp he').2⟩, by ext <;> rfl⟩)
          (fun p hp => by rw [symIdx_comm, symIdx_of_le (le_of_lt (Finset.mem_filter.mp hp).2)])
      rw [hEq, hLt, hGt, ← Finset.sum_add_distrib]
      have hpart : (Finset.univ : Finset (UpperLeIdx n)) =
          (Finset.univ.filter fun e' : UpperLeIdx n => e'.1.1 = e'.1.2) ∪
          (Finset.univ.filter fun e' : UpperLeIdx n => e'.1.1 ≠ e'.1.2) := by
        ext e'; simp [em]
      conv_rhs => rw [hpart, Finset.sum_union (by rw [Finset.disjoint_filter]; intro e' _ h1 h2; exact h2 h1)]
      congr 1
      · refine Finset.sum_congr rfl fun e' he' => by rw [ite_pos' (Finset.mem_filter.mp he').2]
      · refine Finset.sum_congr rfl fun e' he' => by
          rw [ite_neg' (Finset.mem_filter.mp he').2, add_smul]
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    · rw [Finset.disjoint_union_right]
      exact ⟨by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact ne_of_lt h2 h1,
             by rw [Finset.disjoint_filter]; intro p _ h1 h2; exact ne_of_gt h2 h1⟩
  rw [hsum_le, actForm_X]
  refine Finset.sum_congr rfl fun e' _ => ?_
  congr 1
  simp only [symCongMat, Matrix.of_apply]
  by_cases hij : i ≤ j
  · simp [symIdx_of_le hij]
  · simp only [symIdx, dite_neg' hij]
    split_ifs <;> ring

/-- Composition law for `symCongMat`: `symCongMat A * symCongMat B = symCongMat (B * A)`. -/
theorem symCongMat_mul {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    symCongMat A * symCongMat B = symCongMat (B * A) := by
  have hact : ∀ e : UpperLeIdx n,
      actForm (symCongMat A * symCongMat B) (MvPolynomial.X e) =
        actForm (symCongMat (B * A)) (MvPolynomial.X e) := by
    intro e
    have he : symIdx e.1.1 e.1.2 = e := symIdx_of_le e.2
    rw [← he, ← actForm_actForm, actForm_symCongMat_X, actForm_symCongMat_X]
    have hmap : ((B.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) * symMat R n *
        B.transpose.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R)).map
          (actForm (symCongMat A))) =
        ((B * A).map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) * symMat R n *
          (B * A).transpose.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R)) := by
      have hC : ∀ M : Matrix (Fin n) (Fin n) R,
          (M.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R)).map
            (actForm (symCongMat A)) =
          M.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) := by
        intro M; ext r s
        simp only [Matrix.map_apply]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
      have hX : (symMat R n).map (actForm (symCongMat A)) =
          A.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) * symMat R n *
            A.transpose.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) := by
        apply Matrix.ext; intro r s
        simp only [Matrix.map_apply, symMat, Matrix.of_apply]
        exact actForm_symCongMat_X A r s
      have hmapC : ∀ M N : Matrix (Fin n) (Fin n) R,
          (M * N).map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) =
            M.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) *
              N.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) := fun M N =>
        Matrix.map_mul (f := (MvPolynomial.C : R →+* MvPolynomial (UpperLeIdx n) R))
      rw [Matrix.map_mul, Matrix.map_mul, hC, hC, hX, Matrix.transpose_mul, hmapC, hmapC]
      simp [Matrix.mul_assoc]
    have hij := congrArg (fun M => M e.1.1 e.1.2) hmap
    simpa [Matrix.map_apply] using hij
  ext e' e
  have h := congrArg (fun p : MvPolynomial (UpperLeIdx n) R => p.coeff (Finsupp.single e' 1)) (hact e)
  simp only [actForm_X, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_X,
    smul_eq_mul] at h
  rw [Finset.sum_eq_single e', Finset.sum_eq_single e'] at h
  · simpa using h
  · intro f _ hne
    have : Finsupp.single f 1 ≠ Finsupp.single e' 1 := fun heq =>
      hne ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)
    simp [ite_neg' this]
  · intro hm; exact absurd (Finset.mem_univ e') hm
  · intro f _ hne
    have : Finsupp.single f 1 ≠ Finsupp.single e' 1 := fun heq =>
      hne ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)
    simp [ite_neg' this]
  · intro hm; exact absurd (Finset.mem_univ e') hm

/-- `symCongMat 1 = 1`. -/
@[simp] theorem symCongMat_one {n : ℕ} {R : Type*} [CommRing R] :
    symCongMat (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext e' e
  simp only [symCongMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hdiag : e'.1.1 = e'.1.2
  · rw [ite_pos' hdiag]
    by_cases he : e' = e
    · subst he; simp [hdiag]
    · rw [ite_neg' he]
      have hne : e.1.1 ≠ e'.1.1 ∨ e.1.2 ≠ e'.1.1 := by
        by_contra hall; push Not at hall
        exact he (Subtype.ext (Prod.ext hall.1.symm (hdiag.symm.trans hall.2.symm)))
      rcases hne with h1 | h2
      · simp [h1]
      · simp [h2]
  · rw [ite_neg' hdiag]
    by_cases he : e' = e
    · subst he; simp [hdiag, Ne.symm hdiag]
    · rw [ite_neg' he]
      have hne1 : ¬ (e.1.1 = e'.1.1 ∧ e.1.2 = e'.1.2) := fun ⟨h1, h2⟩ =>
        he (Subtype.ext (Prod.ext h1.symm h2.symm))
      have hne2 : ¬ (e.1.1 = e'.1.2 ∧ e.1.2 = e'.1.1) := fun ⟨h1, h2⟩ => by
        have hlt : e'.1.1 < e'.1.2 := lt_of_le_of_ne e'.2 hdiag
        exact not_le_of_gt hlt (h1 ▸ h2 ▸ e.2)
      by_cases h1 : e.1.1 = e'.1.1 <;> by_cases h2 : e.1.2 = e'.1.2 <;>
        by_cases h3 : e.1.1 = e'.1.2 <;> by_cases h4 : e.1.2 = e'.1.1 <;>
        simp_all

/-- **`SL_n` Congruence Transformation Law for `sdetPoly` (`actForm_symCongMat_sdetPoly`):**
`actForm (symCongMat A) (sdetPoly R n) = (A.det * A.det) • sdetPoly R n`. -/
theorem actForm_symCongMat_sdetPoly {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    actForm (symCongMat A) (sdetPoly R n) = (A.det * A.det) • sdetPoly R n := by
  unfold sdetPoly
  rw [AlgHom.map_det]
  have hmat : (symMat R n).map (actForm (symCongMat A)) =
      A.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) * symMat R n *
        A.transpose.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, symMat, Matrix.of_apply]
    exact actForm_symCongMat_X A i j
  have hdetC : ∀ M : Matrix (Fin n) (Fin n) R,
      (M.map (MvPolynomial.C : R → MvPolynomial (UpperLeIdx n) R)).det =
        MvPolynomial.C M.det := fun M =>
    (RingHom.map_det (MvPolynomial.C : R →+* MvPolynomial (UpperLeIdx n) R) M).symm
  change ((symMat R n).map (actForm (symCongMat A))).det = _
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hdetC, hdetC,
    Matrix.det_transpose, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]
  ring

/-- Canonical inclusion `UpperLeIdx m → UpperLeIdx (m + 1)` via `Fin.castSucc`. -/
def sdetCastEmb (m : ℕ) : UpperLeIdx m → UpperLeIdx (m + 1) :=
  fun e => ⟨(e.1.1.castSucc, e.1.2.castSucc), e.2⟩

/-- `sdetCastEmb m` is injective. -/
theorem sdetCastEmb_injective (m : ℕ) : Function.Injective (sdetCastEmb m) := by
  intro e₁ e₂ h
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  exact Prod.ext (Fin.castSucc_injective m (congrArg Prod.fst hv))
    (Fin.castSucc_injective m (congrArg Prod.snd hv))

/-- Last diagonal entry `(m, m)` in `UpperLeIdx (m + 1)`. -/
def sdetLastDiag (m : ℕ) : UpperLeIdx (m + 1) :=
  ⟨(Fin.last m, Fin.last m), le_refl _⟩

/-- Exact cofactor derivative formula for any `(t + 1) × (t + 1)` matrix of polynomials. -/
theorem pderiv_matrix_det {σ R : Type*} [CommRing R] {t : ℕ} (e : σ)
    (M : Matrix (Fin (t + 1)) (Fin (t + 1)) (MvPolynomial σ R)) :
    MvPolynomial.pderiv e M.det =
      ∑ r : Fin (t + 1), ∑ c : Fin (t + 1),
        ((-1 : ℤ) ^ (r.1 + c.1) : R) •
          (MvPolynomial.pderiv e (M r c) * (M.submatrix r.succAbove c.succAbove).det) := by
  -- Express `M.det` via `Matrix.det_apply` and differentiate term by term
  have hcof : ∀ (r c : Fin (t + 1)),
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (t + 1)) => σ r = c),
        (Equiv.Perm.sign σ : R) • ∏ i ∈ Finset.univ.erase r, M i (σ i) =
      ((-1 : ℤ) ^ (r.1 + c.1) : R) • (M.submatrix r.succAbove c.succAbove).det := by
    intro r c
    -- Build the matrix `M'` agreeing with `M` outside row `r`, with row `r` equal to `e_c`
    let M' : Matrix (Fin (t + 1)) (Fin (t + 1)) (MvPolynomial σ R) :=
      Matrix.of fun i j => if i = r then (if j = c then 1 else 0) else M i j
    have hL : M'.det = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (t + 1)) => σ r = c),
        (Equiv.Perm.sign σ : R) • ∏ i ∈ Finset.univ.erase r, M i (σ i) := by
      rw [← Matrix.det_transpose, Matrix.det_apply']
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.transpose_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have hrest : ∏ i ∈ Finset.univ.erase r, M' i (σ i) =
          ∏ i ∈ Finset.univ.erase r, M i (σ i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [M', Finset.ne_of_mem_erase hi]
      rw [hrest]
      by_cases hrc : σ r = c
      · simp [M', hrc, MvPolynomial.smul_eq_C_mul]
      · simp [M', hrc]
    have hR : M'.det = ((-1 : ℤ) ^ (r.1 + c.1) : R) • (M.submatrix r.succAbove c.succAbove).det := by
      rw [Matrix.det_succ_row M' r, Finset.sum_eq_single c]
      · have hsub : M'.submatrix r.succAbove c.succAbove = M.submatrix r.succAbove c.succAbove := by
          ext i j; simp [M', Fin.succAbove_ne]
        rw [hsub]
        simp [M', MvPolynomial.smul_eq_C_mul]
      · intro j _ hj; simp [M', hj]
      · intro h; exact absurd (Finset.mem_univ c) h
    exact hL.symm.trans hR
  rw [← Matrix.det_transpose, Matrix.det_apply', map_sum]
  have hterm : ∀ π : Equiv.Perm (Fin (t + 1)),
      MvPolynomial.pderiv e (((Equiv.Perm.sign π : ℤ) : MvPolynomial σ R) *
          ∏ i : Fin (t + 1), M.transpose (π i) i) =
        ∑ r : Fin (t + 1), ∑ c : Fin (t + 1),
          if π r = c then
            ((Equiv.Perm.sign π : R) • ∏ i ∈ Finset.univ.erase r, M i (π i)) *
              MvPolynomial.pderiv e (M r c)
          else 0 := by
    intro π
    simp only [Matrix.transpose_apply]
    rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R),
      ← MvPolynomial.smul_eq_C_mul, Derivation.map_smul, pderiv_finset_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (π r)]
    · rw [ite_pos' rfl, smul_mul_assoc, mul_comm (MvPolynomial.pderiv e _)]
    · intro c _ hc; rw [ite_neg' hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : ∑ π : Equiv.Perm (Fin (t + 1)),
        MvPolynomial.pderiv e (((Equiv.Perm.sign π : ℤ) : MvPolynomial σ R) *
          ∏ i : Fin (t + 1), M.transpose (π i) i) =
      ∑ π : Equiv.Perm (Fin (t + 1)), ∑ r : Fin (t + 1), ∑ c : Fin (t + 1),
        if π r = c then
          ((Equiv.Perm.sign π : R) • ∏ i ∈ Finset.univ.erase r, M i (π i)) *
            MvPolynomial.pderiv e (M r c)
        else 0 := Finset.sum_congr rfl fun π _ => hterm π
  rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul, hcof r c, smul_mul_assoc, mul_comm]

/-- Exact partial derivative of `sdetSubDet R f g` in variable `e : UpperLeIdx n`. -/
theorem pderiv_sdetSubDet (R : Type*) [CommRing R] {n t : ℕ} (e : UpperLeIdx n)
    (f g : Fin (t + 1) → Fin n) :
    MvPolynomial.pderiv e (sdetSubDet R f g) =
      ∑ r : Fin (t + 1), ∑ c : Fin (t + 1),
        if symIdx (f r) (g c) = e then
          ((-1 : ℤ) ^ (r.1 + c.1) : R) • sdetSubDet R (f ∘ r.succAbove) (g ∘ c.succAbove)
        else 0 := by
  unfold sdetSubDet
  rw [pderiv_matrix_det]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.submatrix_apply, symMat, Matrix.of_apply, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : symIdx (f r) (g c) = e
  · subst h
    simp only [↓reduceIte, one_mul]
    congr 2
  · simp [h]

/-- Exact partial derivative `∂_{m, m} sdet_{m+1} = rename (sdetCastEmb m) (sdet_m)`. -/
theorem pderiv_lastDiag_sdetPoly_succ (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial.pderiv (sdetLastDiag m) (sdetPoly R (m + 1)) =
      MvPolynomial.rename (sdetCastEmb m) (sdetPoly R m) := by
  have h1 : sdetPoly R (m + 1) = sdetSubDet R id id := rfl
  rw [h1, pderiv_sdetSubDet]
  simp only [id_eq]
  rw [Finset.sum_eq_single (Fin.last m)]
  · rw [Finset.sum_eq_single (Fin.last m)]
    · have hsign : ((-1 : ℤ) ^ ((Fin.last m).1 + (Fin.last m).1) : R) = 1 := by
        rw [show (Fin.last m).1 + (Fin.last m).1 = 2 * m by simp [Fin.last]; omega, pow_mul]
        norm_num
      have hself : symIdx (Fin.last m) (Fin.last m) = sdetLastDiag m := symIdx_self (Fin.last m)
      rw [ite_pos' hself, hsign, one_smul]
      unfold sdetSubDet sdetPoly
      rw [AlgHom.map_det]
      congr 1
      apply Matrix.ext; intro i j
      simp only [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, symMat,
        Matrix.of_apply, Fin.succAbove_last, Function.comp_apply, id_eq, MvPolynomial.rename_X]
      congr 1
      unfold symIdx sdetCastEmb
      by_cases hle : i ≤ j
      · have hle' : i.castSucc ≤ j.castSucc := hle
        rw [dite_pos' hle', dite_pos' hle]
      · have hle' : ¬ i.castSucc ≤ j.castSucc := hle
        rw [dite_neg' hle', dite_neg' hle]
    · intro c _ hc
      have hne : symIdx (Fin.last m) c ≠ sdetLastDiag m := by
        intro heq
        have hself : symIdx (Fin.last m) (Fin.last m) = sdetLastDiag m := symIdx_self (Fin.last m)
        rw [← hself] at heq
        rcases (symIdx_eq_iff (Fin.last m) c (Fin.last m) (Fin.last m)).mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hc h2
        · exact hc h2
      rw [ite_neg' hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne : symIdx r c ≠ sdetLastDiag m := by
      intro heq
      have hself : symIdx (Fin.last m) (Fin.last m) = sdetLastDiag m := symIdx_self (Fin.last m)
      rw [← hself] at heq
      rcases (symIdx_eq_iff r c (Fin.last m) (Fin.last m)).mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hr h1
      · exact hr h1
    rw [ite_neg' hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any `sdetSubDet K f g` lies in `sdetMinorSpace K n t`. -/
theorem sdetSubDet_mem_sdetMinorSpace (K : Type*) [Field K] {n t : ℕ} (f g : Fin t → Fin n) :
    sdetSubDet K f g ∈ sdetMinorSpace K n t := by
  classical
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · let I : Finset (Fin n) := Finset.univ.image f
      let J : Finset (Fin n) := Finset.univ.image g
      have hI : I.card = t := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      have hJ : J.card = t := by
        rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
      -- Find permutations `σ_f, σ_g : Perm (Fin t)` sorting `f` and `g` to `orderEmbOfFin`
      have hsf : ∀ i : Fin t, ∃ k : Fin t, I.orderEmbOfFin hI k = f i := fun i => by
        have hm : f i ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ i)
        have hmem : f i ∈ Set.range (I.orderEmbOfFin hI) := by
          rw [Finset.range_orderEmbOfFin]; exact hm
        exact hmem
      have hsg : ∀ j : Fin t, ∃ k : Fin t, J.orderEmbOfFin hJ k = g j := fun j => by
        have hm : g j ∈ J := Finset.mem_image_of_mem g (Finset.mem_univ j)
        have hmem : g j ∈ Set.range (J.orderEmbOfFin hJ) := by
          rw [Finset.range_orderEmbOfFin]; exact hm
        exact hmem
      choose pFun hpFun using hsf
      choose qFun hqFun using hsg
      have hp_inj : Function.Injective pFun := fun i₁ i₂ h =>
        hf ((hpFun i₁).symm.trans ((congrArg (I.orderEmbOfFin hI) h).trans (hpFun i₂)))
      have hq_inj : Function.Injective qFun := fun j₁ j₂ h =>
        hg ((hqFun j₁).symm.trans ((congrArg (J.orderEmbOfFin hJ) h).trans (hqFun j₂)))
      let σf : Equiv.Perm (Fin t) := Equiv.ofBijective pFun ((Finite.injective_iff_bijective).mp hp_inj)
      let σg : Equiv.Perm (Fin t) := Equiv.ofBijective qFun ((Finite.injective_iff_bijective).mp hq_inj)
      have hdet : sdetSubDet K f g =
          (((Equiv.Perm.sign σf * Equiv.Perm.sign σg : ℤˣ) : ℤ) : K) •
            sdetMinor K I J hI hJ := by
        unfold sdetMinor
        unfold sdetSubDet
        have hmat : (symMat K n).submatrix f g =
            (((symMat K n).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).submatrix σf id).submatrix
              id σg := by
          apply Matrix.ext; intro i j
          simp only [Matrix.submatrix_apply, id_eq]
          change (symMat K n) (f i) (g j) = (symMat K n) (I.orderEmbOfFin hI (pFun i))
            (J.orderEmbOfFin hJ (qFun j))
          rw [hpFun i, hqFun j]
        rw [hmat, Matrix.det_permute', Matrix.det_permute]
        simp only [Units.val_mul, Int.cast_mul, MvPolynomial.smul_eq_C_mul,
          ← map_intCast (MvPolynomial.C : K →+* MvPolynomial (UpperLeIdx n) K), map_mul]
        ring
      rw [hdet]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, J, hI, hJ, rfl⟩)
    · -- Non-injective `g`: two equal columns → `det = 0`
      rw [Function.Injective] at hg; push Not at hg
      rcases hg with ⟨j₁, j₂, hgj, hne⟩
      have h0 : sdetSubDet K f g = 0 :=
        Matrix.det_zero_of_column_eq hne (fun i => by simp [Matrix.submatrix_apply, hgj])
      rw [h0]; exact Submodule.zero_mem _
  · rw [Function.Injective] at hf; push Not at hf
    rcases hf with ⟨i₁, i₂, hfi, hne⟩
    have h0 : sdetSubDet K f g = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j => by simp [Matrix.submatrix_apply, hfi])
    rw [h0]; exact Submodule.zero_mem _

/-- Every partial derivative of a `(t + 1)`-minor lies in `sdetMinorSpace K n t`. -/
theorem pderiv_mem_sdetMinorSpace {K : Type*} [Field K] {n t : ℕ} (e : UpperLeIdx n)
    {p : MvPolynomial (UpperLeIdx n) K} (hp : p ∈ sdetMinorSpace K n (t + 1)) :
    MvPolynomial.pderiv e p ∈ sdetMinorSpace K n t := by
  have hgen : ∀ q ∈ sdetMinorSpace K n (t + 1), MvPolynomial.pderiv e q ∈ sdetMinorSpace K n t := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨I, J, hI, hJ, rfl⟩
      unfold sdetMinor
      rw [pderiv_sdetSubDet]
      refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun c _ => ?_
      split_ifs
      · exact Submodule.smul_mem _ _ (sdetSubDet_mem_sdetMinorSpace K _ _)
      · exact Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
    · intro c x _ ihx; rw [Derivation.map_smul]; exact Submodule.smul_mem _ c ihx
  exact hgen p hp

/-- Homogeneous order-`k` differential operators map `sdetPoly K n` into `sdetMinorSpace K n (n - k)`. -/
theorem diffAction_sdetPoly_mem_sdetMinorSpace (K : Type*) [Field K] {n k : ℕ} (hk : k ≤ n)
    {Θ : MvPolynomial (UpperLeIdx n) K} (hΘ : Θ.IsHomogeneous k) :
    diffAction Θ (sdetPoly K n) ∈ sdetMinorSpace K n (n - k) := by
  induction k generalizing Θ with
  | zero =>
      rw [Nat.sub_zero]
      have hconst : Θ = MvPolynomial.C (Θ.coeff 0) := by
        ext μ
        by_cases hμ : μ = 0
        · subst hμ; simp
        · rw [MvPolynomial.coeff_C, ite_neg' (Ne.symm hμ)]
          by_contra hne
          have h0 : μ.degree = 0 := (weight_one_eq_degree μ).symm.trans (hΘ hne)
          apply hμ; ext i
          have hle : μ i ≤ ∑ j ∈ μ.support, μ j := by
            by_cases hi : i ∈ μ.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            · simp [Finsupp.notMem_support_iff.mp hi]
          change ∑ j ∈ μ.support, μ j = 0 at h0; simp; omega
      rw [hconst, diffAction_C_left]
      exact Submodule.smul_mem _ _ (sdetSubDet_mem_sdetMinorSpace K id id)
  | succ k ih =>
      rw [Θ.as_sum, diffAction_sum_left]
      refine Submodule.sum_mem _ fun μ hμ => ?_
      have hdeg : μ.degree = k + 1 := (weight_one_eq_degree μ).symm.trans
        (hΘ (MvPolynomial.mem_support_iff.mp hμ))
      have hne_supp : μ.support.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : μ.degree = 0 := by change ∑ i ∈ μ.support, μ i = 0; simp [hemp]
        omega
      obtain ⟨e, he⟩ := hne_supp
      have hpos : 1 ≤ μ e := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
      let μ' : UpperLeIdx n →₀ ℕ := μ - Finsupp.single e 1
      have hμ_eq : μ = Finsupp.single e 1 + μ' := by
        ext x; simp only [μ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hx : e = x
        · subst hx; simp; omega
        · simp [hx]
      have hdeg' : μ'.degree = k := by
        have hadd := congrArg Finsupp.degree hμ_eq
        rw [map_add, Finsupp.degree_single] at hadd; omega
      have hmono : MvPolynomial.monomial μ (Θ.coeff μ) =
          MvPolynomial.X e * MvPolynomial.monomial μ' (Θ.coeff μ) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hμ_eq]
      rw [hmono, diffAction_mul, diffAction_X_eq_pderiv]
      have hμ'_hom : (MvPolynomial.monomial μ' (Θ.coeff μ)).IsHomogeneous k := by
        intro γ hγ
        rw [MvPolynomial.coeff_monomial] at hγ
        have hEq : μ' = γ := by by_contra hne; exact hγ (ite_neg' hne)
        subst hEq; exact (weight_one_eq_degree μ').trans hdeg'
      have hmem_k : diffAction (MvPolynomial.monomial μ' (Θ.coeff μ)) (sdetPoly K n) ∈
          sdetMinorSpace K n (n - k) := ih (by omega) hμ'_hom
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub] at hmem_k
      exact pderiv_mem_sdetMinorSpace e hmem_k

/-- Upper inclusion: `diffDegSpace K (K ∙ sdetPoly K n) t ≤ sdetMinorSpace K n t` for `t ≤ n`. -/
theorem diffDegSpace_sdetPoly_le_sdetMinorSpace (K : Type*) [Field K] {n t : ℕ} (ht : t ≤ n) :
    diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set (MvPolynomial (UpperLeIdx n) K))) t ≤
      sdetMinorSpace K n t := by
  intro p ⟨hp_tot, hp_hom⟩
  have hp_eq : MvPolynomial.homogeneousComponent t p = p := by
    ext γ
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hγ : γ.degree = t
    · rw [ite_pos' hγ]
    · rw [ite_neg' hγ]; symm
      by_contra hne
      exact hγ ((weight_one_eq_degree γ).symm.trans ((MvPolynomial.mem_homogeneousSubmodule t p).mp hp_hom hne))
  rw [← hp_eq]
  have hle : diffSpaceTotal K (Submodule.span K ({sdetPoly K n} : Set _)) ≤
      (sdetMinorSpace K n t).comap (MvPolynomial.homogeneousComponent t) := by
    refine iSup_le fun g => ?_
    rintro _ ⟨f, hf, rfl⟩
    rcases Submodule.mem_span_singleton.mp hf with ⟨c, rfl⟩
    change MvPolynomial.homogeneousComponent t (diffAction g (c • sdetPoly K n)) ∈ sdetMinorSpace K n t
    rw [diffAction_smul_right, LinearMap.map_smul]
    refine Submodule.smul_mem _ c ?_
    have heq : MvPolynomial.homogeneousComponent t (diffAction g (sdetPoly K n)) =
        diffAction (MvPolynomial.homogeneousComponent (n - t) g) (sdetPoly K n) := by
      ext γ
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hγ : γ.degree = t
      · rw [ite_pos' hγ, coeff_diffAction_homogeneousComponent (sdetPoly_isHomogeneous K n) g γ,
          ite_pos' (by omega), hγ]
      · rw [ite_neg' hγ]; symm
        by_contra hne
        have hhom := diffAction_isHomogeneous
          (MvPolynomial.homogeneousComponent_isHomogeneous (n - t) g)
          (sdetPoly_isHomogeneous K n) (by omega) hne
        have hdeg : γ.degree = n - (n - t) := (weight_one_eq_degree γ).symm.trans hhom
        omega
    rw [heq]
    have hmem := diffAction_sdetPoly_mem_sdetMinorSpace K (by omega : n - t ≤ n)
      (MvPolynomial.homogeneousComponent_isHomogeneous (n - t) g)
    rwa [Nat.sub_sub_self ht] at hmem
  exact hle hp_tot

/-! ### Section 3.3: Path-Reversing Involution (`diffDegSpace = sdetMinorSpace`) -/

/-- Cyclic permutation of `Fin L` embedded into `α` via `f : Fin L ↪ α`:
maps `f i ↦ f (i + 1)` (`mod L`) and fixes all elements outside `range f`. -/
noncomputable def cycleOfEmb {α : Type*} [DecidableEq α] {L : ℕ} (hL : 1 ≤ L) (f : Fin L ↪ α) :
    Equiv.Perm α where
  toFun x :=
    if h : ∃ i : Fin L, f i = x then
      let i := Classical.choose h
      f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    else x
  invFun x :=
    if h : ∃ i : Fin L, f i = x then
      let i := Classical.choose h
      f ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    else x
  left_inv x := by
    dsimp only
    by_cases h : ∃ i : Fin L, f i = x
    · rcases h with ⟨i, rfl⟩
      have hex1 : ∃ j : Fin L, f j = f i := ⟨i, rfl⟩
      have hc1 : Classical.choose hex1 = i := f.injective (Classical.choose_spec hex1)
      let i' : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      have hex2 : ∃ j : Fin L, f j = f i' := ⟨i', rfl⟩
      have hc2 : Classical.choose hex2 = i' := f.injective (Classical.choose_spec hex2)
      rw [dite_pos' hex1, hc1]
      change (if h : ∃ j : Fin L, f j = f i' then _ else _) = f i
      rw [dite_pos' hex2, hc2]
      congr 1; apply Fin.ext
      dsimp only [i']
      by_cases hilt : i.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hilt, show i.1 + 1 + L - 1 = i.1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      · have hiL : i.1 + 1 = L := by omega
        rw [hiL, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        omega
    · rw [dite_neg' h, dite_neg' h]
  right_inv x := by
    dsimp only
    by_cases h : ∃ i : Fin L, f i = x
    · rcases h with ⟨i, rfl⟩
      have hex1 : ∃ j : Fin L, f j = f i := ⟨i, rfl⟩
      have hc1 : Classical.choose hex1 = i := f.injective (Classical.choose_spec hex1)
      let i' : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
      have hex2 : ∃ j : Fin L, f j = f i' := ⟨i', rfl⟩
      have hc2 : Classical.choose hex2 = i' := f.injective (Classical.choose_spec hex2)
      rw [dite_pos' hex1, hc1]
      change (if h : ∃ j : Fin L, f j = f i' then _ else _) = f i
      rw [dite_pos' hex2, hc2]
      congr 1; apply Fin.ext
      dsimp only [i']
      by_cases hi0 : i.1 = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
          show L - 1 + 1 = L by omega, Nat.mod_self]
      · rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.1 - 1 < L), show i.1 - 1 + 1 = i.1 by omega,
          Nat.mod_eq_of_lt i.2]
    · rw [dite_neg' h, dite_neg' h]

/-- Evaluation of `(cycleOfEmb hL f)⁻¹` on `f i` and outside `range f`. -/
theorem cycleOfEmb_symm_apply {α : Type*} [DecidableEq α] {L : ℕ} (hL : 1 ≤ L) (f : Fin L ↪ α) :
    (∀ i : Fin L, (cycleOfEmb hL f)⁻¹ (f i) = f ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩) ∧
    (∀ x : α, (∀ i : Fin L, f i ≠ x) → (cycleOfEmb hL f)⁻¹ x = x) := by
  constructor
  · intro i
    change (cycleOfEmb hL f).invFun (f i) = _
    dsimp only [cycleOfEmb]
    have hex : ∃ j : Fin L, f j = f i := ⟨i, rfl⟩
    rw [dite_pos' hex]
    congr 1; apply Fin.ext
    have hc : Classical.choose hex = i := f.injective (Classical.choose_spec hex)
    dsimp only; rw [hc]
  · intro x hx
    change (cycleOfEmb hL f).invFun x = x
    dsimp only [cycleOfEmb]
    rw [dite_neg' (by rintro ⟨i, hi⟩; exact hx i hi)]

/-- Position of `x ≠ j` in the image of `j.succAbove : Fin m → Fin (m + 1)`. -/
def slotOf {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) : Fin m :=
  if h : x < j then ⟨x.1, by have := j.2; simp only [Fin.lt_def] at h; omega⟩
  else ⟨x.1 - 1, by
    have hgt : j < x := lt_of_le_of_ne (le_of_not_gt h) hx.symm
    have := x.2; simp only [Fin.lt_def] at hgt; omega⟩

/-- `j.succAbove (slotOf j x hx) = x`. -/
@[simp] theorem succAbove_slotOf {m : ℕ} (j x : Fin (m + 1)) (hx : x ≠ j) :
    j.succAbove (slotOf j x hx) = x := by
  apply Fin.ext
  unfold slotOf Fin.succAbove
  by_cases h : x < j
  · rw [dite_pos' h]
    have hlt : (⟨x.1, by have := j.2; simp only [Fin.lt_def] at h; omega⟩ : Fin m).castSucc < j := h
    rw [ite_pos' hlt]; rfl
  · rw [dite_neg' h]
    have hgt : j < x := lt_of_le_of_ne (le_of_not_gt h) hx.symm
    have hnot : ¬ (⟨x.1 - 1, by
        have := x.2; simp only [Fin.lt_def] at hgt; omega⟩ : Fin m).castSucc < j := by
      simp only [Fin.lt_def, Fin.val_castSucc] at hgt ⊢; omega
    rw [ite_neg' hnot]; simp only [Fin.val_succ]
    simp only [Fin.lt_def] at hgt; omega

/-- `slotOf j (j.succAbove r) (Fin.succAbove_ne j r) = r`. -/
@[simp] theorem slotOf_succAbove {m : ℕ} (j : Fin (m + 1)) (r : Fin m) :
    slotOf j (j.succAbove r) (Fin.succAbove_ne j r) = r :=
  Fin.succAbove_right_injective (succAbove_slotOf j (j.succAbove r) (Fin.succAbove_ne j r))

/-- Cyclic shift permutation `shiftSuccAbove j j' : Equiv.Perm (Fin m)` for `j ≠ j'` in
`Fin (m + 1)` transporting every `j.succAbove r ≠ j'` to its slot in `j'.succAbove`, and sending
`slotOf j j'` to `slotOf j' j`. -/
def shiftSuccAbove {m : ℕ} (j j' : Fin (m + 1)) (hne : j ≠ j') : Equiv.Perm (Fin m) where
  toFun r := if h : j.succAbove r = j' then slotOf j' j hne else slotOf j' (j.succAbove r) h
  invFun s := if h : j'.succAbove s = j then slotOf j j' hne.symm else slotOf j (j'.succAbove s) h
  left_inv r := by
    dsimp only
    by_cases h : j.succAbove r = j'
    · rw [dite_pos' h, succAbove_slotOf, dite_pos' rfl]
      exact Fin.succAbove_right_injective ((succAbove_slotOf j j' hne.symm).trans h.symm)
    · rw [dite_neg' h, succAbove_slotOf, dite_neg' (Fin.succAbove_ne j r), slotOf_succAbove]
  right_inv s := by
    dsimp only
    by_cases h : j'.succAbove s = j
    · rw [dite_pos' h, succAbove_slotOf, dite_pos' rfl]
      exact Fin.succAbove_right_injective ((succAbove_slotOf j' j hne).trans h.symm)
    · rw [dite_neg' h, succAbove_slotOf, dite_neg' (Fin.succAbove_ne j' s), slotOf_succAbove]

/-- Action of `shiftSuccAbove j j'` on `j'.succAbove`. -/
theorem succAbove_shiftSuccAbove {m : ℕ} {j j' : Fin (m + 1)} (hne : j ≠ j') (r : Fin m) :
    j'.succAbove (shiftSuccAbove j j' hne r) =
      if j.succAbove r = j' then j else j.succAbove r := by
  dsimp only [shiftSuccAbove, Equiv.coe_fn_mk]
  by_cases h : j.succAbove r = j'
  · rw [dite_pos' h, ite_pos' h, succAbove_slotOf]
  · rw [dite_neg' h, ite_neg' h, succAbove_slotOf]

/-- Exact sign formula for `shiftSuccAbove`:
`Equiv.Perm.sign (shiftSuccAbove j j' hne) = - (-1) ^ j.1 * (-1) ^ j'.1` in `ℤˣ`. -/
theorem sign_shiftSuccAbove {m : ℕ} {j j' : Fin (m + 1)} (hne : j ≠ j') :
    ((Equiv.Perm.sign (shiftSuccAbove j j' hne) : ℤ) : ℤ) =
      -((-1 : ℤ) ^ j.1 * (-1 : ℤ) ^ j'.1) := by
  have hlt_case : ∀ (a b : Fin (m + 1)) (hab : a < b),
      (Equiv.Perm.sign (shiftSuccAbove a b (ne_of_lt hab)) : ℤ) =
        (-1 : ℤ) ^ (b.1 - a.1 - 1) := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by
      simp only [Fin.lt_def] at hab; omega⟩
    induction d generalizing b with
    | zero =>
        have hid : shiftSuccAbove a b (ne_of_lt hab) = 1 := by
          apply Equiv.ext; intro r
          apply Fin.succAbove_right_injective (p := b)
          rw [succAbove_shiftSuccAbove, Equiv.Perm.one_apply]
          unfold Fin.succAbove
          by_cases hr : r.castSucc < a
          · have hr1 : r.castSucc < b := lt_trans hr hab
            have hne' : r.castSucc ≠ b := ne_of_lt hr1
            simp only [ite_pos' hr, ite_pos' hr1, ite_neg' hne']
          · by_cases hre : r.1 = a.1
            · have hrb : r.succ = b := Fin.ext (by simp only [Fin.val_succ]; omega)
              have hltb : r.castSucc < b := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
              rw [ite_neg' hr, ite_pos' hrb, ite_pos' hltb]
              exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
            · have hgt : a.1 < r.1 := by simp only [Fin.lt_def, Fin.val_castSucc] at hr; omega
              have hnotb : ¬ r.castSucc < b := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
              have hneb : r.succ ≠ b := fun h => by
                have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
              rw [ite_neg' hr, ite_neg' hneb, ite_neg' hnotb]
        rw [hid, map_one, show b.1 - a.1 - 1 = 0 by omega]; rfl
    | succ d ih =>
        let c : Fin (m + 1) := ⟨a.1 + d + 1, by have := b.2; omega⟩
        have hcb_val : b.1 = c.1 + 1 := by simp only [c]; omega
        have hac : a < c := by simp only [Fin.lt_def, c]; omega
        have hstep := ih c hac (by simp [c])
        -- `shiftSuccAbove a b = shiftSuccAbove a c * Equiv.swap ⟨c.1 - 1, _⟩ ⟨c.1, _⟩`
        let p₁ : Fin m := ⟨c.1 - 1, by have := b.2; simp only [c]; omega⟩
        let p₂ : Fin m := ⟨c.1, by have := b.2; simp only [c]; omega⟩
        have hpne : p₁ ≠ p₂ := fun h => by have := congrArg Fin.val h; simp [p₁, p₂, c] at this
        have hfac : shiftSuccAbove a b (ne_of_lt hab) =
            shiftSuccAbove a c (ne_of_lt hac) * Equiv.swap p₁ p₂ := by
          apply Equiv.ext; intro r
          apply Fin.succAbove_right_injective (p := b)
          rw [succAbove_shiftSuccAbove, Equiv.Perm.coe_mul, Function.comp_apply]
          have hcb : ∀ s : Fin m, b.succAbove s =
              if s = p₂ then c else if c.succAbove s = b then b else c.succAbove s := by
            intro s
            apply Fin.ext
            by_cases hs : s.1 < c.1
            · have h1 : s.castSucc < b := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
              have h2 : s.castSucc < c := by simp only [Fin.lt_def, Fin.val_castSucc]; exact hs
              have hsp : s ≠ p₂ := fun h => by have := congrArg Fin.val h; simp [p₂] at this; omega
              have hcb' : c.succAbove s ≠ b := fun h => by
                unfold Fin.succAbove at h; rw [ite_pos' h2] at h
                have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega
              rw [ite_neg' hsp, ite_neg' hcb']
              unfold Fin.succAbove
              rw [ite_pos' h1, ite_pos' h2]
            · by_cases hse : s = p₂
              · subst hse
                have h1 : p₂.castSucc < b := by simp only [Fin.lt_def, Fin.val_castSucc, p₂, c]; omega
                rw [ite_pos' rfl]; unfold Fin.succAbove; rw [ite_pos' h1]; rfl
              · have hgt : c.1 < s.1 := by
                  have hne' : s.1 ≠ c.1 := fun h => hse (Fin.ext h)
                  omega
                have h1 : ¬ s.castSucc < b := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
                have h2 : ¬ s.castSucc < c := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
                have hcb' : c.succAbove s ≠ b := fun h => by
                  unfold Fin.succAbove at h; rw [ite_neg' h2] at h
                  have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
                rw [ite_neg' hse, ite_neg' hcb']
                unfold Fin.succAbove
                rw [ite_neg' h1, ite_neg' h2]
          have ha_p1 : a.succAbove p₁ = c := by
            apply Fin.ext; unfold Fin.succAbove
            have hnot : ¬ p₁.castSucc < a := by simp only [Fin.lt_def, Fin.val_castSucc, p₁, c]; omega
            rw [ite_neg' hnot]; simp only [Fin.val_succ, p₁, c]; omega
          have ha_p2 : a.succAbove p₂ = b := by
            apply Fin.ext; unfold Fin.succAbove
            have hnot : ¬ p₂.castSucc < a := by simp only [Fin.lt_def, Fin.val_castSucc, p₂, c]; omega
            rw [ite_neg' hnot]; simp only [Fin.val_succ, p₂, c]; omega
          have hc_p2 : c.succAbove p₂ = b := by
            apply Fin.ext; unfold Fin.succAbove
            have hnot : ¬ p₂.castSucc < c := by simp only [Fin.lt_def, Fin.val_castSucc, p₂]; omega
            rw [ite_neg' hnot]; simp only [Fin.val_succ, p₂]; omega
          by_cases hr1 : r = p₁
          · subst hr1
            rw [Equiv.swap_apply_left]
            have hsc : shiftSuccAbove a c (ne_of_lt hac) p₂ = p₂ := by
              apply Fin.succAbove_right_injective (p := c)
              rw [succAbove_shiftSuccAbove, ha_p2,
                ite_neg' (by intro h; have := congrArg Fin.val h; omega), hc_p2]
            rw [ha_p1, ite_neg' (by intro h; have := congrArg Fin.val h; omega),
              hsc, hcb p₂, ite_pos' rfl]
          · by_cases hr2 : r = p₂
            · subst hr2
              rw [Equiv.swap_apply_right]
              have hsc : c.succAbove (shiftSuccAbove a c (ne_of_lt hac) p₁) = a := by
                rw [succAbove_shiftSuccAbove, ha_p1, ite_pos' rfl]
              have hnep2 : shiftSuccAbove a c (ne_of_lt hac) p₁ ≠ p₂ := by
                intro h; rw [h, hc_p2] at hsc; exact ne_of_lt hab hsc.symm
              rw [ha_p2, ite_pos' rfl, hcb, ite_neg' hnep2, hsc, ite_neg' (ne_of_lt hab)]
            · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
              have hne_c : a.succAbove r ≠ c := fun h =>
                hr1 (Fin.succAbove_right_injective (h.trans ha_p1.symm))
              have hne_b : a.succAbove r ≠ b := fun h =>
                hr2 (Fin.succAbove_right_injective (h.trans ha_p2.symm))
              have hsc : c.succAbove (shiftSuccAbove a c (ne_of_lt hac) r) = a.succAbove r := by
                rw [succAbove_shiftSuccAbove, ite_neg' hne_c]
              have hnep2 : shiftSuccAbove a c (ne_of_lt hac) r ≠ p₂ := by
                intro h; rw [h, hc_p2] at hsc; exact hne_b hsc.symm
              rw [ite_neg' hne_b, hcb, ite_neg' hnep2, hsc, ite_neg' hne_b]
        rw [hfac, map_mul, Equiv.Perm.sign_swap hpne, Units.val_mul, Units.val_neg, Units.val_one,
          hstep, show b.1 - a.1 - 1 = (c.1 - a.1 - 1) + 1 by simp only [c]; omega, pow_succ]
  have hparity : ∀ (x y : ℕ), x < y →
      (-1 : ℤ) ^ (y - x - 1) = -((-1 : ℤ) ^ x * (-1 : ℤ) ^ y) := by
    intro x y hxy
    have hmul : (-1 : ℤ) ^ x * (-1 : ℤ) ^ y = (-1 : ℤ) ^ (2 * x + (y - x)) := by
      rw [← pow_add]; congr 1; omega
    have hsub : y - x = (y - x - 1) + 1 := by omega
    conv_rhs => rw [hmul, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul,
      hsub, pow_succ]
    ring
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · rw [hlt_case j j' hlt, hparity j.1 j'.1 hlt]
  · exact absurd rfl hne
  · have hinv : shiftSuccAbove j j' hne = (shiftSuccAbove j' j (ne_of_lt hgt))⁻¹ := by
      apply Equiv.ext; intro r; rfl
    have hinv_sign : ∀ u : ℤˣ, u⁻¹ = u := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
    rw [hinv, map_inv, hinv_sign, hlt_case j' j hgt, hparity j'.1 j.1 hgt, mul_comm]

/-- Row-index family for the path-reversing involution (`path_reversing_det_sum_eq_zero`). -/
def pathRevR {n m : ℕ} {C : Type*} (cVal : C → Fin n) (U : Fin (m + 2) → Fin n)
    (A' : Fin m → Fin n) (j : Fin (m + 2)) : (C ⊕ Fin (m + 1)) → Fin n
  | Sum.inl c => cVal c
  | Sum.inr r => if hr : r.1 = 0 then U j else A' ⟨r.1 - 1, by omega⟩

/-- Column-index family for the path-reversing involution (`path_reversing_det_sum_eq_zero`). -/
def pathRevL {n m : ℕ} {C : Type*} (cVal : C → Fin n) (U : Fin (m + 2) → Fin n)
    (j : Fin (m + 2)) : (C ⊕ Fin (m + 1)) → Fin n
  | Sum.inl c => cVal c
  | Sum.inr p => U (j.succAbove p)

/-- **Path-Reversing Involution Identity (`path_reversing_det_sum_eq_zero`):**
Given `m : ℕ`, finite index set `C`, `U : Fin (m + 2) → Fin n`, and `A' : Fin m → Fin n`, the
alternating determinant sum of `pathRevR`/`pathRevL` vanishes over every `[Field K] [CharZero K]`:
`∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.1 : K) • ((symMat K n).submatrix (pathRevR cVal U A' j)
(pathRevL cVal U j)).det = 0`. -/
theorem path_reversing_det_sum_eq_zero {n m : ℕ} (C : Type*) [Fintype C] [DecidableEq C]
    {K : Type*} [Field K] [CharZero K]
    (cVal : C → Fin n) (U : Fin (m + 2) → Fin n) (A' : Fin m → Fin n) :
    ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.1 : K) •
      ((symMat K n).submatrix (pathRevR cVal U A' j) (pathRevL cVal U j)).det = 0 := by
  classical
  let R := pathRevR cVal U A'
  let L := pathRevL cVal U
  let α := C ⊕ Fin (m + 1)
  let x₀ : α := Sum.inr 0
  have hex_hit : ∀ σ : Equiv.Perm α, ∃ k : ℕ, 1 ≤ k ∧ (σ ^ k) x₀ ∈ { y : α | ∃ p : Fin (m + 1), y = Sum.inr p } := by
    intro σ
    have hfin : ∃ k : ℕ, 0 < k ∧ (σ ^ k) = 1 :=
      ⟨orderOf σ, orderOf_pos σ, pow_orderOf_eq_one σ⟩
    rcases hfin with ⟨k, hk, h1⟩
    exact ⟨k, hk, ⟨0, by rw [h1]; rfl⟩⟩
  let hitLen : Equiv.Perm α → ℕ := fun σ => Nat.find (hex_hit σ)
  have hhit_spec : ∀ σ : Equiv.Perm α,
      1 ≤ hitLen σ ∧ (∃ p : Fin (m + 1), (σ ^ hitLen σ) x₀ = Sum.inr p) ∧
      ∀ k : ℕ, 1 ≤ k → k < hitLen σ → ∃ c : C, (σ ^ k) x₀ = Sum.inl c := by
    intro σ
    have h1 := Nat.find_spec (hex_hit σ)
    refine ⟨h1.1, h1.2, fun k hk hlt => ?_⟩
    cases hy : (σ ^ k) x₀ with
    | inl c => exact ⟨c, rfl⟩
    | inr p => exact absurd ⟨hk, ⟨p, hy⟩⟩ (Nat.find_min (hex_hit σ) hlt)
  have hpath_inj : ∀ σ : Equiv.Perm α,
      Function.Injective (fun i : Fin (hitLen σ) => (σ ^ i.1) x₀) := by
    intro σ
    have hlt_ne : ∀ i₁ i₂ : Fin (hitLen σ), i₁.1 < i₂.1 → (σ ^ i₁.1) x₀ ≠ (σ ^ i₂.1) x₀ := by
      intro i₁ i₂ hlt hEq
      have hdiff : (σ ^ (i₂.1 - i₁.1)) x₀ = x₀ := by
        apply (σ ^ i₁.1).injective
        change ((σ ^ i₁.1) * (σ ^ (i₂.1 - i₁.1))) x₀ = (σ ^ i₁.1) x₀
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hEq.symm
      rcases (hhit_spec σ).2.2 (i₂.1 - i₁.1) (by omega) (by omega) with ⟨c, hc⟩
      rw [hdiff] at hc; dsimp only [x₀] at hc; cases hc
    intro i₁ i₂ hEq
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · exact absurd hEq (hlt_ne i₁ i₂ hlt)
    · exact Fin.ext heq
    · exact absurd hEq.symm (hlt_ne i₂ i₁ hgt)
  let endSlot : Equiv.Perm α → Fin (m + 1) := fun σ => Classical.choose (hhit_spec σ).2.1
  have hendSlot : ∀ σ : Equiv.Perm α, (σ ^ hitLen σ) x₀ = Sum.inr (endSlot σ) :=
    fun σ => Classical.choose_spec (hhit_spec σ).2.1
  let nextJ : Fin (m + 2) → Equiv.Perm α → Fin (m + 2) :=
    fun j σ => j.succAbove (endSlot σ)
  have hnextJ_ne : ∀ j σ, j ≠ nextJ j σ := fun j σ => (Fin.succAbove_ne j (endSlot σ)).symm
  let π₁ : Fin (m + 2) → Equiv.Perm α → Equiv.Perm α := fun j σ =>
    Equiv.sumCongr (Equiv.refl C) (shiftSuccAbove j (nextJ j σ) (hnextJ_ne j σ))
  let γEmb (j : Fin (m + 2)) (σ : Equiv.Perm α) : Fin (hitLen σ) ↪ α :=
    ⟨fun i => if i.1 = 0 then Sum.inr (slotOf (nextJ j σ) j (hnextJ_ne j σ)) else (σ ^ i.1) x₀, by
      intro i₁ i₂ hEq
      dsimp only at hEq
      by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0
      · exact Fin.ext (h1.trans h2.symm)
      · rw [ite_pos' h1, ite_neg' h2] at hEq
        rcases (hhit_spec σ).2.2 i₂.1 (by omega) i₂.2 with ⟨c, hc⟩
        rw [hc] at hEq; cases hEq
      · rw [ite_neg' h1, ite_pos' h2] at hEq
        rcases (hhit_spec σ).2.2 i₁.1 (by omega) i₁.2 with ⟨c, hc⟩
        rw [hc] at hEq; cases hEq
      · rw [ite_neg' h1, ite_neg' h2] at hEq
        exact hpath_inj σ hEq⟩
  let nextσ : Fin (m + 2) → Equiv.Perm α → Equiv.Perm α := fun j σ =>
    let γ := cycleOfEmb (hhit_spec σ).1 (γEmb j σ)
    γ⁻¹ * γ⁻¹ * π₁ j σ * σ
  have hnextσ_val : ∀ (j : Fin (m + 2)) (σ : Equiv.Perm α),
      (∀ i : Fin (hitLen σ),
        nextσ j σ ((σ ^ i.1) x₀) =
          if i.1 = 0 then
            if hL : 1 < hitLen σ then (σ ^ (hitLen σ - 1)) x₀
            else Sum.inr (slotOf (nextJ j σ) j (hnextJ_ne j σ))
          else if i.1 = 1 then Sum.inr (slotOf (nextJ j σ) j (hnextJ_ne j σ))
          else (σ ^ (i.1 - 1)) x₀) ∧
      (∀ x : α, (∀ i : Fin (hitLen σ), (σ ^ i.1) x₀ ≠ x) →
        nextσ j σ x = π₁ j σ (σ x)) := by
    intro j σ
    let L0 := hitLen σ
    have hL1 : 1 ≤ L0 := (hhit_spec σ).1
    let γ := cycleOfEmb hL1 (γEmb j σ)
    let q : Fin (m + 1) := slotOf (nextJ j σ) j (hnextJ_ne j σ)
    have hπ₁_end : π₁ j σ (Sum.inr (endSlot σ)) = Sum.inr q := by
      change Sum.inr (shiftSuccAbove j (nextJ j σ) (hnextJ_ne j σ) (endSlot σ)) = Sum.inr q
      congr 1; dsimp only [shiftSuccAbove, Equiv.coe_fn_mk, q, nextJ]
      rw [dite_pos' rfl]
    have hπ₁_inl : ∀ c : C, π₁ j σ (Sum.inl c) = Sum.inl c := fun c => rfl
    have hρ_path : ∀ i : Fin L0,
        (π₁ j σ * σ) ((σ ^ i.1) x₀) =
          γEmb j σ ⟨(i.1 + 1) % L0, Nat.mod_lt _ (by omega)⟩ := by
      intro i
      change π₁ j σ (σ ((σ ^ i.1) x₀)) = _
      have hpow : σ ((σ ^ i.1) x₀) = (σ ^ (i.1 + 1)) x₀ := by
        rw [pow_succ']; rfl
      rw [hpow]
      by_cases hlast : i.1 + 1 = L0
      · have hfin : (⟨(i.1 + 1) % L0, Nat.mod_lt _ (by omega)⟩ : Fin L0) = ⟨0, hL1⟩ :=
          Fin.ext (by dsimp only; rw [hlast, Nat.mod_self])
        rw [hfin, hlast, hendSlot σ, hπ₁_end]
        rfl
      · have hlt : i.1 + 1 < L0 := by omega
        have hfin : (⟨(i.1 + 1) % L0, Nat.mod_lt _ (by omega)⟩ : Fin L0) = ⟨i.1 + 1, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rcases (hhit_spec σ).2.2 (i.1 + 1) (by omega) hlt with ⟨c, hc⟩
        rw [hfin, hc, hπ₁_inl]
        change Sum.inl c = if i.1 + 1 = 0 then Sum.inr q else (σ ^ (i.1 + 1)) x₀
        rw [ite_neg' (by omega), hc]
    constructor
    · intro i
      change γ⁻¹ (γ⁻¹ ((π₁ j σ * σ) ((σ ^ i.1) x₀))) = _
      rw [hρ_path i, (cycleOfEmb_symm_apply hL1 (γEmb j σ)).1,
        (cycleOfEmb_symm_apply hL1 (γEmb j σ)).1]
      have hidx : (((i.1 + 1) % L0 + L0 - 1) % L0 + L0 - 1) % L0 = (i.1 + L0 - 1) % L0 := by
        have hstep1 : ((i.1 + 1) % L0 + L0 - 1) % L0 = i.1 := by
          by_cases hlt : i.1 + 1 < L0
          · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + L0 - 1 = i.1 + L0 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have heq : i.1 + 1 = L0 := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L0 - 1 < L0)]; omega
        rw [hstep1]
      have hfin : (⟨(((i.1 + 1) % L0 + L0 - 1) % L0 + L0 - 1) % L0, Nat.mod_lt _ (by omega)⟩ : Fin L0) =
          ⟨(i.1 + L0 - 1) % L0, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
      rw [hfin]
      change (if (i.1 + L0 - 1) % L0 = 0 then Sum.inr q else (σ ^ ((i.1 + L0 - 1) % L0)) x₀) = _
      by_cases hi0 : i.1 = 0
      · rw [ite_pos' hi0, hi0, zero_add, Nat.mod_eq_of_lt (by omega : L0 - 1 < L0)]
        by_cases hLgt : 1 < L0
        · rw [dite_pos' hLgt, ite_neg' (by omega)]
        · have hLeq : L0 = 1 := by omega
          rw [dite_neg' hLgt, ite_pos' (by omega)]
      · rw [ite_neg' hi0, show i.1 + L0 - 1 = (i.1 - 1) + L0 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.1 - 1 < L0)]
        by_cases hi1 : i.1 = 1
        · rw [ite_pos' hi1, ite_pos' (by omega)]
        · rw [ite_neg' hi1, ite_neg' (by omega)]
    · intro x hx
      change γ⁻¹ (γ⁻¹ (π₁ j σ (σ x))) = _
      have hnot : ∀ i : Fin L0, γEmb j σ i ≠ π₁ j σ (σ x) := by
        intro i hEq
        have hprev := hρ_path ⟨(i.1 + L0 - 1) % L0, Nat.mod_lt _ (by omega)⟩
        have hmod : ((i.1 + L0 - 1) % L0 + 1) % L0 = i.1 := by
          by_cases hi0 : i.1 = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : L0 - 1 < L0),
              show L0 - 1 + 1 = L0 by omega, Nat.mod_self]
          · rw [show i.1 + L0 - 1 = (i.1 - 1) + L0 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.1 - 1 < L0), show i.1 - 1 + 1 = i.1 by omega,
              Nat.mod_eq_of_lt i.2]
        have hfin : (⟨((i.1 + L0 - 1) % L0 + 1) % L0, Nat.mod_lt _ (by omega)⟩ : Fin L0) = i :=
          Fin.ext hmod
        rw [hfin] at hprev
        exact hx ⟨(i.1 + L0 - 1) % L0, Nat.mod_lt _ (by omega)⟩ ((π₁ j σ * σ).injective (hprev.trans hEq))
      rw [(cycleOfEmb_symm_apply hL1 (γEmb j σ)).2 _ hnot,
        (cycleOfEmb_symm_apply hL1 (γEmb j σ)).2 _ hnot]
  have hinv_invol : ∀ (j : Fin (m + 2)) (σ : Equiv.Perm α),
      nextJ (nextJ j σ) (nextσ j σ) = j ∧ nextσ (nextJ j σ) (nextσ j σ) = σ := by
    intro j σ
    let L0 := hitLen σ
    have hL0_pos : 1 ≤ L0 := (hhit_spec σ).1
    let j' := nextJ j σ
    let σ' := nextσ j σ
    let q : Fin (m + 1) := slotOf j' j (hnextJ_ne j σ)
    have hpow' : ∀ k : ℕ, k ≤ L0 →
        (σ' ^ k) x₀ =
          if k = 0 then x₀
          else if k = L0 then Sum.inr q
          else (σ ^ (L0 - k)) x₀ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih (by omega),
            ite_neg' (Nat.succ_ne_zero k)]
          by_cases hk0 : k = 0
          · subst hk0
            rw [ite_pos' rfl]
            have h0 := (hnextσ_val j σ).1 ⟨0, hL0_pos⟩
            simp only [pow_zero, Equiv.Perm.one_apply, ↓reduceIte] at h0
            change nextσ j σ x₀ = _
            rw [h0]
            by_cases hL1 : 1 = L0
            · rw [ite_pos' hL1, dite_neg' (by omega)]
            · rw [ite_neg' hL1, dite_pos' (by omega)]
          · rw [ite_neg' hk0, ite_neg' (by omega)]
            have hstep := (hnextσ_val j σ).1 ⟨L0 - k, by omega⟩
            dsimp only at hstep
            change nextσ j σ ((σ ^ (L0 - k)) x₀) = _
            rw [hstep, ite_neg' (by omega)]
            by_cases hklast : k + 1 = L0
            · rw [ite_pos' hklast, ite_pos' (by omega)]
            · rw [ite_neg' hklast, ite_neg' (by omega), show L0 - k - 1 = L0 - (k + 1) by omega]
    have hL'_eq : hitLen σ' = L0 := by
      apply le_antisymm
      · exact Nat.find_min' (hex_hit σ') ⟨hL0_pos, ⟨q, by
          rw [hpow' L0 le_rfl, ite_neg' (by omega), ite_pos' rfl]⟩⟩
      · by_contra hlt
        push Not at hlt
        obtain ⟨h1, ⟨p', hp'⟩, _⟩ := hhit_spec σ'
        rw [hpow' (hitLen σ') (le_of_lt hlt), ite_neg' (by omega), ite_neg' (ne_of_lt hlt)] at hp'
        rcases (hhit_spec σ).2.2 (L0 - hitLen σ') (by omega) (by omega) with ⟨c, hc⟩
        rw [hc] at hp'; cases hp'
    have hend' : endSlot σ' = q := by
      have h := hendSlot σ'
      rw [hL'_eq, hpow' L0 le_rfl, ite_neg' (by omega), ite_pos' rfl] at h
      exact Sum.inr.inj h.symm
    have hj'' : nextJ j' σ' = j := by
      dsimp only [nextJ]; rw [hend']; exact succAbove_slotOf j' j (hnextJ_ne j σ)
    have hsucc_eq : ∀ (a b : Fin (m + 2)), a = b → ∀ r : Fin (m + 1), a.succAbove r = b.succAbove r := by
      rintro a _ rfl _; rfl
    have heq_slot : slotOf (nextJ j' σ') j' (hnextJ_ne j' σ') = endSlot σ := by
      apply Fin.succAbove_right_injective (p := j)
      calc j.succAbove (slotOf (nextJ j' σ') j' (hnextJ_ne j' σ'))
          = (nextJ j' σ').succAbove (slotOf (nextJ j' σ') j' (hnextJ_ne j' σ')) :=
            hsucc_eq j (nextJ j' σ') hj''.symm _
        _ = j' := succAbove_slotOf _ _ _
        _ = j.succAbove (endSlot σ) := rfl
    refine ⟨hj'', ?_⟩
    apply Equiv.ext; intro x
    by_cases hon : ∃ i : Fin L0, (σ ^ i.1) x₀ = x
    · rcases hon with ⟨i, rfl⟩
      have hi_lt : i.1 < L0 := i.2
      by_cases hi0 : i.1 = 0
      · have h0 := (hnextσ_val j' σ').1 ⟨0, (hhit_spec σ').1⟩
        simp only [pow_zero, Equiv.Perm.one_apply, ↓reduceIte] at h0
        rw [hi0, pow_zero, Equiv.Perm.one_apply, h0]
        by_cases hLgt : 1 < hitLen σ'
        · rw [dite_pos' hLgt, hL'_eq, hpow' (L0 - 1) (by omega), ite_neg' (by omega),
            ite_neg' (by omega), show L0 - (L0 - 1) = 1 by omega, pow_one]
        · have hLeq : hitLen σ = 1 := by omega
          rw [dite_neg' hLgt, heq_slot, ← hendSlot σ, hLeq, pow_one]
      · have hrev : (σ ^ i.1) x₀ = (σ' ^ (L0 - i.1)) x₀ := by
          rw [hpow' (L0 - i.1) (by omega), ite_neg' (by omega), ite_neg' (by omega),
            show L0 - (L0 - i.1) = i.1 by omega]
        conv_lhs => rw [hrev]
        have hstep := (hnextσ_val j' σ').1 ⟨L0 - i.1, by omega⟩
        dsimp only at hstep
        rw [hstep, ite_neg' (by omega)]
        by_cases hilast : i.1 + 1 = L0
        · rw [ite_pos' (by omega), heq_slot, ← hendSlot σ]
          have hL_eq : hitLen σ = i.1 + 1 := hilast.symm
          rw [hL_eq, pow_succ']; rfl
        · rw [ite_neg' (by omega), hpow' (L0 - i.1 - 1) (by omega), ite_neg' (by omega),
            ite_neg' (by omega), show L0 - (L0 - i.1 - 1) = i.1 + 1 by omega, pow_succ']; rfl
    · push Not at hon
      have hon' : ∀ i : Fin (hitLen σ'), (σ' ^ i.1) x₀ ≠ x := by
        intro i hEq
        have hi_lt : i.1 < L0 := by omega
        rw [hpow' i.1 (by omega)] at hEq
        by_cases hi0 : i.1 = 0
        · rw [ite_pos' hi0] at hEq; exact hon ⟨0, hL0_pos⟩ (by simpa using hEq)
        · rw [ite_neg' hi0, ite_neg' (by omega)] at hEq
          exact hon ⟨L0 - i.1, by omega⟩ hEq
      rw [(hnextσ_val j' σ').2 x hon', (hnextσ_val j σ).2 x hon]
      dsimp only [π₁]
      have hsym : shiftSuccAbove j' (nextJ j' σ') (hnextJ_ne j' σ') =
          (shiftSuccAbove j j' (hnextJ_ne j σ))⁻¹ := by
        apply Equiv.ext; intro r; apply Fin.succAbove_right_injective (p := j)
        have h1 : j.succAbove (shiftSuccAbove j' (nextJ j' σ') (hnextJ_ne j' σ') r) =
            if j'.succAbove r = j then j' else j'.succAbove r := by
          calc j.succAbove (shiftSuccAbove j' (nextJ j' σ') (hnextJ_ne j' σ') r)
              = (nextJ j' σ').succAbove (shiftSuccAbove j' (nextJ j' σ') (hnextJ_ne j' σ') r) :=
                hsucc_eq j (nextJ j' σ') hj''.symm _
            _ = if j'.succAbove r = nextJ j' σ' then j' else j'.succAbove r :=
                succAbove_shiftSuccAbove (hnextJ_ne j' σ') r
            _ = if j'.succAbove r = j then j' else j'.succAbove r := by rw [hj'']
        rw [h1]
        by_cases hr : j'.succAbove r = j
        · rw [ite_pos' hr]; symm
          change j.succAbove ((shiftSuccAbove j j' (hnextJ_ne j σ)).invFun r) = j'
          dsimp only [shiftSuccAbove]; rw [dite_pos' hr, succAbove_slotOf]
        · rw [ite_neg' hr]; symm
          change j.succAbove ((shiftSuccAbove j j' (hnextJ_ne j σ)).invFun r) = j'.succAbove r
          dsimp only [shiftSuccAbove]; rw [dite_neg' hr, succAbove_slotOf]
      cases hσx : σ x with
      | inl c => rfl
      | inr p =>
          change Sum.inr (shiftSuccAbove j' (nextJ j' σ') (hnextJ_ne j' σ')
            (shiftSuccAbove j j' (hnextJ_ne j σ) p)) = Sum.inr p
          rw [hsym]
          exact congrArg Sum.inr (Equiv.symm_apply_apply _ p)
  have hmono_eq : ∀ (j : Fin (m + 2)) (σ : Equiv.Perm α),
      ∏ x : α, (MvPolynomial.X (symIdx (R (nextJ j σ) x) (L (nextJ j σ) (nextσ j σ x))) :
          MvPolynomial (UpperLeIdx n) K) =
        ∏ x : α, MvPolynomial.X (symIdx (R j x) (L j (σ x))) := by
    intro j σ
    let L0 := hitLen σ
    have hL0_pos : 1 ≤ L0 := (hhit_spec σ).1
    let j' := nextJ j σ
    let σ' := nextσ j σ
    let shiftPath : Equiv.Perm α := cycleOfEmb hL0_pos ⟨fun i => (σ ^ i.1) x₀, hpath_inj σ⟩
    rw [← Equiv.prod_comp shiftPath]
    refine Finset.prod_congr rfl fun x _ => ?_
    congr 1
    by_cases hon : ∃ i : Fin L0, (σ ^ i.1) x₀ = x
    · rcases hon with ⟨i, rfl⟩
      have hsp : shiftPath ((σ ^ i.1) x₀) = (σ ^ ((i.1 + 1) % L0)) x₀ := by
        dsimp only [shiftPath, cycleOfEmb, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk]
        have hex : ∃ k : Fin L0, (σ ^ k.1) x₀ = (σ ^ i.1) x₀ := ⟨i, rfl⟩
        rw [dite_pos' hex, hpath_inj σ (Classical.choose_spec hex)]
      rw [hsp]
      by_cases hlast : i.1 + 1 = L0
      · have hmod0 : (i.1 + 1) % L0 = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod0]
        have hnext := (hnextσ_val j σ).1 ⟨0, hL0_pos⟩
        dsimp only at hnext
        rw [hnext, ite_pos' rfl]
        have hR' : R j' ((σ ^ 0) x₀) = U j' := by simp [R, pathRevR, x₀]
        have hL_old : L j (σ ((σ ^ i.1) x₀)) = U j' := by
          have : σ ((σ ^ i.1) x₀) = (σ ^ L0) x₀ := by
            change (σ * σ ^ i.1) x₀ = _; rw [← pow_succ', hlast]
          rw [this, hendSlot σ]; rfl
        rw [hR', hL_old]
        by_cases hLgt : 1 < L0
        · rw [dite_pos' hLgt]
          have hi_eq : i.1 = L0 - 1 := by omega
          rcases (hhit_spec σ).2.2 (L0 - 1) (by omega) (by omega) with ⟨c, hc⟩
          rw [hi_eq, hc]; exact symIdx_comm _ _
        · have hL1 : L0 = 1 := by omega
          have hi0 : i.1 = 0 := by omega
          rw [dite_neg' hLgt, hi0]
          have hL' : L j' (Sum.inr (slotOf j' j (hnextJ_ne j σ))) = U j := by
            dsimp only [L, pathRevL]; rw [succAbove_slotOf]
          have hR_old : R j ((σ ^ 0) x₀) = U j := by simp [R, pathRevR, x₀]
          rw [hL', hR_old]; exact symIdx_comm _ _
      · have hlt : i.1 + 1 < L0 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hnext := (hnextσ_val j σ).1 ⟨i.1 + 1, hlt⟩
        dsimp only at hnext
        rw [hnext, ite_neg' (by omega)]
        rcases (hhit_spec σ).2.2 (i.1 + 1) (by omega) hlt with ⟨c, hc⟩
        have hpow_i : σ ((σ ^ i.1) x₀) = Sum.inl c := by
          have : σ ((σ ^ i.1) x₀) = (σ ^ (i.1 + 1)) x₀ := by rw [pow_succ']; rfl
          rw [this, hc]
        rw [hc, hpow_i]
        by_cases hi0 : i.1 = 0
        · have hi1 : i.1 + 1 = 1 := by omega
          have hv0 : (σ ^ i.1) x₀ = (σ ^ 0) x₀ := by rw [hi0]
          rw [ite_pos' hi1, hv0]
          have hL' : L j' (Sum.inr (slotOf j' j (hnextJ_ne j σ))) = U j := by
            dsimp only [L, pathRevL]; rw [succAbove_slotOf]
          have hR_old : R j ((σ ^ 0) x₀) = U j := by simp [R, pathRevR, x₀]
          rw [hL', hR_old]; exact symIdx_comm _ _
        · rw [ite_neg' (by omega), show i.1 + 1 - 1 = i.1 by omega]
          rcases (hhit_spec σ).2.2 i.1 (by omega) i.2 with ⟨c', hc'⟩
          rw [hc']; exact symIdx_comm _ _
    · push Not at hon
      have hsp : shiftPath x = x := by
        dsimp only [shiftPath, cycleOfEmb, Equiv.coe_fn_mk, Function.Embedding.coeFn_mk]
        rw [dite_neg' (by rintro ⟨i, hi⟩; exact hon i hi)]
      rw [hsp, (hnextσ_val j σ).2 x hon]
      have hRx : R j' x = R j x := by
        cases x with
        | inl c => rfl
        | inr r =>
            have hr0 : r.1 ≠ 0 := fun h => hon ⟨0, hL0_pos⟩ (by
              simp only [pow_zero, Equiv.Perm.one_apply, x₀]; congr 1; exact Fin.ext h.symm)
            simp [R, pathRevR, hr0]
      have hLx : L j' (π₁ j σ (σ x)) = L j (σ x) := by
        cases hσx : σ x with
        | inl c => rfl
        | inr p =>
            change U (j'.succAbove (shiftSuccAbove j j' (hnextJ_ne j σ) p)) = U (j.succAbove p)
            rw [succAbove_shiftSuccAbove]
            have hne_end : j.succAbove p ≠ j' := by
              intro hEq
              have hp : p = endSlot σ := Fin.succAbove_right_injective hEq
              have hlast_eq : σ ((σ ^ (L0 - 1)) x₀) = σ x := by
                have : σ ((σ ^ (L0 - 1)) x₀) = (σ ^ L0) x₀ := by
                  change (σ * σ ^ (L0 - 1)) x₀ = _
                  rw [← pow_succ', show L0 - 1 + 1 = L0 by omega]
                rw [this, hendSlot σ, hσx, hp]
              exact hon ⟨L0 - 1, by omega⟩ (σ.injective hlast_eq)
            rw [ite_neg' hne_end]
      rw [hRx, hLx]
  have hsign_rev : ∀ (j : Fin (m + 2)) (σ : Equiv.Perm α),
      ((-1 : ℤ) ^ (nextJ j σ).1 * (Equiv.Perm.sign (nextσ j σ) : ℤ) : K) =
        -((-1 : ℤ) ^ j.1 * (Equiv.Perm.sign σ : ℤ) : K) := by
    intro j σ
    dsimp only [nextσ]
    rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul]
    have hsq : ((Equiv.Perm.sign (cycleOfEmb (hhit_spec σ).1 (γEmb j σ))⁻¹ : ℤ) *
        (Equiv.Perm.sign (cycleOfEmb (hhit_spec σ).1 (γEmb j σ))⁻¹ : ℤ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (cycleOfEmb (hhit_spec σ).1 (γEmb j σ))⁻¹) with
        h | h <;> simp [h]
    have hπ₁_sign : (Equiv.Perm.sign (π₁ j σ) : ℤ) =
        -((-1 : ℤ) ^ j.1 * (-1 : ℤ) ^ (nextJ j σ).1) := by
      dsimp only [π₁]
      rw [Equiv.Perm.sign_sumCongr]
      change ((Equiv.Perm.sign (1 : Equiv.Perm C) *
        Equiv.Perm.sign (shiftSuccAbove j (nextJ j σ) (hnextJ_ne j σ)) : ℤˣ) : ℤ) = _
      rw [map_one, one_mul]
      exact sign_shiftSuccAbove (hnextJ_ne j σ)
    have hcast : (-1 : ℤ) ^ (nextJ j σ).1 *
        (((Equiv.Perm.sign (cycleOfEmb (hhit_spec σ).1 (γEmb j σ))⁻¹ : ℤ) *
          (Equiv.Perm.sign (cycleOfEmb (hhit_spec σ).1 (γEmb j σ))⁻¹ : ℤ)) *
          (Equiv.Perm.sign (π₁ j σ) : ℤ) * (Equiv.Perm.sign σ : ℤ)) =
        -((-1 : ℤ) ^ j.1 * (Equiv.Perm.sign σ : ℤ)) := by
      rw [hsq, one_mul, hπ₁_sign]
      have hsq2 : (-1 : ℤ) ^ (nextJ j σ).1 * (-1 : ℤ) ^ (nextJ j σ).1 = 1 := by
        rw [← pow_add, show (nextJ j σ).1 + (nextJ j σ).1 = 2 * (nextJ j σ).1 by omega, pow_mul]
        norm_num
      calc
        (-1 : ℤ) ^ (nextJ j σ).1 * (-((-1 : ℤ) ^ j.1 * (-1 : ℤ) ^ (nextJ j σ).1) *
            (Equiv.Perm.sign σ : ℤ))
            = -(((-1 : ℤ) ^ (nextJ j σ).1 * (-1 : ℤ) ^ (nextJ j σ).1) *
                ((-1 : ℤ) ^ j.1 * (Equiv.Perm.sign σ : ℤ))) := by ring
        _ = -((-1 : ℤ) ^ j.1 * (Equiv.Perm.sign σ : ℤ)) := by rw [hsq2, one_mul]
    exact_mod_cast hcast
  let invEquiv : (Fin (m + 2) × Equiv.Perm α) ≃ (Fin (m + 2) × Equiv.Perm α) :=
    { toFun := fun p => (nextJ p.1 p.2, nextσ p.1 p.2)
      invFun := fun p => (nextJ p.1 p.2, nextσ p.1 p.2)
      left_inv := fun ⟨j, σ⟩ => Prod.ext (hinv_invol j σ).1 (hinv_invol j σ).2
      right_inv := fun ⟨j, σ⟩ => Prod.ext (hinv_invol j σ).1 (hinv_invol j σ).2 }
  have hexpand : ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.1 : K) •
        ((symMat K n).submatrix (R j) (L j)).det =
      ∑ p : Fin (m + 2) × Equiv.Perm α,
        (((-1 : ℤ) ^ p.1.1 * (Equiv.Perm.sign p.2 : ℤ) : ℤ) : K) •
          ∏ x : α, (MvPolynomial.X (symIdx (R p.1 x) (L p.1 (p.2 x))) :
            MvPolynomial (UpperLeIdx n) K) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [MvPolynomial.smul_eq_C_mul, ← map_intCast (MvPolynomial.C (R := K)),
      Matrix.transpose_apply, Matrix.submatrix_apply, symMat, Matrix.of_apply]
    push_cast
    rw [MvPolynomial.C_mul]
    ring
  change ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.1 : K) • ((symMat K n).submatrix (R j) (L j)).det = 0
  rw [hexpand]
  let S := ∑ p : Fin (m + 2) × Equiv.Perm α,
    (((-1 : ℤ) ^ p.1.1 * (Equiv.Perm.sign p.2 : ℤ) : ℤ) : K) •
      ∏ x : α, (MvPolynomial.X (symIdx (R p.1 x) (L p.1 (p.2 x))) :
        MvPolynomial (UpperLeIdx n) K)
  have hneg : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Equiv.sum_comp invEquiv]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ⟨j, σ⟩ _ => ?_
    dsimp only [invEquiv, Equiv.coe_fn_mk]
    rw [hmono_eq j σ]
    have hs := hsign_rev j σ
    push_cast at hs ⊢
    rw [hs, neg_smul]
  have h2 : (2 : K) • S = 0 := by
    rw [two_smul]
    calc S + S = S + (-S) := by conv_rhs => rw [← hneg]
      _ = 0 := add_neg_cancel S
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Exact Derivative-Minor Equality for `sdet_n` (`diffDegSpace_sdetPoly_eq_sdetMinorSpace`):**
Over any `[Field K] [CharZero K]`, for every `t ≤ n`,
`diffDegSpace K (K ∙ sdetPoly K n) t = sdetMinorSpace K n t`. -/
theorem diffDegSpace_sdetPoly_eq_sdetMinorSpace (K : Type*) [Field K] [CharZero K]
    {n t : ℕ} (ht : t ≤ n) :
    diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set (MvPolynomial (UpperLeIdx n) K))) t =
      sdetMinorSpace K n t := by
  refine le_antisymm (diffDegSpace_sdetPoly_le_sdetMinorSpace K ht) ?_
  -- Downward induction on `t` (`k = n - t` increasing from `0` to `n`)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t + k = n := ⟨n - t, by omega⟩
  induction k generalizing t with
  | zero =>
      have htn : t = n := by omega
      subst htn
      rw [sdetMinorSpace, Submodule.span_le]
      rintro _ ⟨I, J, hI, hJ, rfl⟩
      have hIu : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
      have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ)
      have hmeq : sdetMinor K I J hI hJ = sdetPoly K t := by
        unfold sdetMinor sdetSubDet sdetPoly
        congr 1; apply Matrix.ext; intro i j
        simp only [Matrix.submatrix_apply]
        have hord_univ : ∀ (S : Finset (Fin t)) (hS : S.card = t), S = Finset.univ →
            ∀ x : Fin t, S.orderEmbOfFin hS x = x := by
          intro S hS hSu
          have hbij := Finset.orderEmbOfFin_unique' hS (f := OrderEmbedding.ofStrictMono id fun _ _ h => h)
            (fun a => by rw [hSu]; exact Finset.mem_univ a)
          intro x; exact (congrArg (fun f => f x) hbij).symm
        rw [hord_univ I hI hIu i, hord_univ J hJ hJu j]
      rw [hmeq]
      exact ⟨le_diffSpaceTotal K _ (Submodule.subset_span rfl),
        (MvPolynomial.mem_homogeneousSubmodule t _).mpr (sdetPoly_isHomogeneous K t)⟩
  | succ k ih =>
      have ih_step : sdetMinorSpace K n (t + 1) ≤
          diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) (t + 1) :=
        ih (t := t + 1) (by omega) (by omega)
      -- Any partial derivative of any `(t+1)`-minor lies in `diffDegSpace t`
      have hpderiv_mem : ∀ (e : UpperLeIdx n) {p : MvPolynomial (UpperLeIdx n) K},
          p ∈ sdetMinorSpace K n (t + 1) →
          MvPolynomial.pderiv e p ∈
            diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) t := by
        intro e p hp
        refine ⟨?_, ?_⟩
        · rw [← diffAction_X_eq_pderiv]
          exact diffAction_mem_diffSpaceTotal_of_mem K (MvPolynomial.X e) (ih_step hp).1
        · have hsub : sdetMinorSpace K n t ≤ MvPolynomial.homogeneousSubmodule (UpperLeIdx n) K t := by
            rw [sdetMinorSpace, Submodule.span_le]
            rintro _ ⟨I, J, hI, hJ, rfl⟩
            exact (MvPolynomial.mem_homogeneousSubmodule t _).mpr (sdetSubDet_isHomogeneous K _ _)
          exact hsub (pderiv_mem_sdetMinorSpace e hp)
      rw [sdetMinorSpace, Submodule.span_le]
      rintro _ ⟨I, J, hI, hJ, rfl⟩
      by_cases huniv : I ∪ J = Finset.univ
      · -- Case B (`I ∪ J = univ`): apply path-reversing involution (`m = k + 1 = n - t ≥ 1`)
        have hm1 : 1 ≤ k + 1 := Nat.succ_pos k
        have hC_card : (I ∩ J).card + (k + 1) = t := by
          have hu := Finset.card_union_add_card_inter I J
          rw [huniv, Finset.card_univ, Fintype.card_fin, hI, hJ] at hu; omega
        have hIJ_card : (I \ J).card = k + 1 := by
          have := Finset.card_sdiff_add_card_inter I J; omega
        have hJI_card : (J \ I).card = k + 1 := by
          have := Finset.card_sdiff_add_card_inter J I; rw [Finset.inter_comm] at this; omega
        have hIJ_ne : (I \ J).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b, hb⟩ := hIJ_ne
        have hbI : b ∈ I := (Finset.mem_sdiff.mp hb).1
        have hbJ : b ∉ J := (Finset.mem_sdiff.mp hb).2
        let Cset := I ∩ J
        let A'set := (I \ J).erase b
        let Bset := J \ I
        have hA'_card : A'set.card = k := by
          rw [Finset.card_erase_of_mem hb, hIJ_card]; omega
        let eC := Cset.orderEmbOfFin rfl
        let eA' := A'set.orderEmbOfFin hA'_card
        let eB := Bset.orderEmbOfFin hJI_card
        let U : Fin (k + 2) → Fin n := fun j =>
          if h0 : j.1 = 0 then b else eB ⟨j.1 - 1, by omega⟩
        let R := pathRevR (C := Cset) Subtype.val U eA'
        let L := pathRevL (C := Cset) Subtype.val U
        have hcard_idx : Fintype.card (Cset ⊕ Fin (k + 1)) = t := by
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; exact hC_card
        let eIdx : Fin t ≃ (Cset ⊕ Fin (k + 1)) := (Fintype.equivFinOfCardEq hcard_idx).symm
        let Rplus : Fin (k + 1) → Fin (t + 1) → Fin n := fun p i =>
          if hi : i.1 = 0 then U p.succ else R 0 (eIdx ⟨i.1 - 1, by omega⟩)
        let Lplus : Fin (t + 1) → Fin n := fun j =>
          if hj : j.1 = 0 then b else L 0 (eIdx ⟨j.1 - 1, by omega⟩)
        have hb_ne_B : ∀ p : Fin (k + 1), eB p ≠ b := fun p h =>
          (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Bset hJI_card p)).2 (h ▸ hbI)
        have hb_not_L0 : ∀ x : Cset ⊕ Fin (k + 1), L 0 x ≠ b := by
          intro x
          cases x with
          | inl c => exact fun h => hbJ (h ▸ (Finset.mem_inter.mp c.2).2)
          | inr p =>
              dsimp only [L, pathRevL, U]
              have hne0 : (Fin.succAbove 0 p).1 ≠ 0 := by simp [Fin.succAbove]
              rw [dite_neg' hne0]; exact hb_ne_B _
        have hU_not_R0 : ∀ (p : Fin (k + 1)) (x : Cset ⊕ Fin (k + 1)), R 0 x ≠ U p.succ := by
          intro p x
          have huI : U p.succ ∉ I := by
            dsimp only [U]; rw [dite_neg' (by simp)]
            exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Bset hJI_card p)).2
          intro hEq; apply huI; rw [← hEq]
          cases x with
          | inl c => exact (Finset.mem_inter.mp c.2).1
          | inr r =>
              dsimp only [R, pathRevR]
              by_cases hr : r.1 = 0
              · rw [dite_pos' hr]; exact hbI
              · rw [dite_neg' hr]
                exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase
                  (Finset.orderEmbOfFin_mem A'set hA'_card _))).1
        let posR0 : Fin (t + 1) := (eIdx.symm (Sum.inr ⟨0, hm1⟩)).succ
        let posLp : Fin (k + 1) → Fin (t + 1) := fun p => (eIdx.symm (Sum.inr p)).succ
        have hpderiv_p : ∀ p : Fin (k + 1),
            MvPolynomial.pderiv (symIdx (U p.succ) b) (sdetSubDet K (Rplus p) Lplus) =
              sdetSubDet K (R 0 ∘ eIdx) (L 0 ∘ eIdx) +
              ((-1 : ℤ) ^ (posR0.1 + (posLp p).1) : K) •
                sdetSubDet K (Rplus p ∘ posR0.succAbove) (Lplus ∘ (posLp p).succAbove) := by
          intro p
          rw [pderiv_sdetSubDet]
          have hhits : ∀ (r c : Fin (t + 1)),
              symIdx (Rplus p r) (Lplus c) = symIdx (U p.succ) b ↔
                (r = 0 ∧ c = 0) ∨ (r = posR0 ∧ c = posLp p) := by
            intro r c
            rw [symIdx_eq_iff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left
                have hr0 : r = 0 := by
                  by_contra hne
                  have hrne : r.1 ≠ 0 := fun h => hne (Fin.ext h)
                  dsimp only [Rplus] at h1; rw [dite_neg' hrne] at h1
                  exact hU_not_R0 p _ h1
                have hc0 : c = 0 := by
                  by_contra hne
                  have hcne : c.1 ≠ 0 := fun h => hne (Fin.ext h)
                  dsimp only [Lplus] at h2; rw [dite_neg' hcne] at h2
                  exact hb_not_L0 _ h2
                exact ⟨hr0, hc0⟩
              · right
                have hrne : r.1 ≠ 0 := by
                  intro h0; dsimp only [Rplus] at h1; rw [dite_pos' h0] at h1
                  dsimp only [U] at h1; rw [dite_neg' (by simp)] at h1
                  exact hb_ne_B p h1
                have hcne : c.1 ≠ 0 := by
                  intro h0; dsimp only [Lplus] at h2; rw [dite_pos' h0] at h2
                  dsimp only [U] at h2; rw [dite_neg' (by simp)] at h2
                  exact hb_ne_B p h2.symm
                dsimp only [Rplus] at h1; rw [dite_neg' hrne] at h1
                dsimp only [Lplus] at h2; rw [dite_neg' hcne] at h2
                have hxR : eIdx ⟨r.1 - 1, by omega⟩ = Sum.inr ⟨0, hm1⟩ := by
                  cases hx : eIdx ⟨r.1 - 1, by omega⟩ with
                  | inl c0 => rw [hx] at h1; exact absurd (h1 ▸ (Finset.mem_inter.mp c0.2).2) hbJ
                  | inr r0 =>
                      rw [hx] at h1; dsimp only [R, pathRevR] at h1
                      by_cases h0 : r0.1 = 0
                      · congr 1; exact Fin.ext h0
                      · rw [dite_neg' h0] at h1
                        exact absurd h1 (Finset.ne_of_mem_erase
                          (Finset.orderEmbOfFin_mem A'set hA'_card _))
                have hxL : eIdx ⟨c.1 - 1, by omega⟩ = Sum.inr p := by
                  cases hx : eIdx ⟨c.1 - 1, by omega⟩ with
                  | inl c0 =>
                      rw [hx] at h2; dsimp only [L, pathRevL] at h2
                      have huI : U p.succ ∉ I := by
                        dsimp only [U]; rw [dite_neg' (by simp)]
                        exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Bset hJI_card p)).2
                      exact absurd (h2 ▸ (Finset.mem_inter.mp c0.2).1) huI
                  | inr p0 =>
                      rw [hx] at h2; dsimp only [L, pathRevL, U] at h2
                      rw [dite_neg' (by simp [Fin.succAbove]), dite_neg' (by simp)] at h2
                      congr 1
                      have hpeq := (eB.injective h2)
                      exact Fin.ext (by
                        have := congrArg Fin.val hpeq; simp [Fin.succAbove] at this; exact this)
                have hr_eq : r = posR0 := by
                  apply Fin.ext; dsimp only [posR0, Fin.val_succ]
                  have h1 := congrArg eIdx.symm hxR; rw [eIdx.symm_apply_apply] at h1
                  have hv : r.1 - 1 = (eIdx.symm (Sum.inr ⟨0, hm1⟩)).1 := congrArg Fin.val h1
                  omega
                have hc_eq : c = posLp p := by
                  apply Fin.ext; dsimp only [posLp, Fin.val_succ]
                  have h1 := congrArg eIdx.symm hxL; rw [eIdx.symm_apply_apply] at h1
                  have hv : c.1 - 1 = (eIdx.symm (Sum.inr p)).1 := congrArg Fin.val h1
                  omega
                exact ⟨hr_eq, hc_eq⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · left; simp [Rplus, Lplus]
              · right
                dsimp only [Rplus, Lplus, posR0, posLp]
                rw [dite_neg' (by simp), dite_neg' (by simp)]
                have hfin1 : (⟨((eIdx.symm (Sum.inr ⟨0, hm1⟩)).succ).1 - 1, by omega⟩ : Fin t) =
                    eIdx.symm (Sum.inr ⟨0, hm1⟩) := Fin.ext (by simp)
                have hfin2 : (⟨((eIdx.symm (Sum.inr p)).succ).1 - 1, by omega⟩ : Fin t) =
                    eIdx.symm (Sum.inr p) := Fin.ext (by simp)
                rw [hfin1, hfin2, eIdx.apply_symm_apply, eIdx.apply_symm_apply]
                constructor
                · simp [R, pathRevR, U]
                · dsimp only [L, pathRevL, U]
                  rw [dite_neg' (by simp [Fin.succAbove]), dite_neg' (by simp)]
                  congr 1
          have hne0R : (0 : Fin (t + 1)) ≠ posR0 := (Fin.succ_ne_zero _).symm
          rw [← Finset.sum_subset (s₁ := {0, posR0}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne0R]
            congr 1
            · rw [Finset.sum_eq_single 0]
              · rw [ite_pos' ((hhits 0 0).mpr (Or.inl ⟨rfl, rfl⟩))]
                simp only [Fin.val_zero, add_zero, pow_zero, one_smul]
                have h1 : Rplus p ∘ (0 : Fin (t + 1)).succAbove = R 0 ∘ eIdx := by
                  funext x; simp [Rplus, Fin.succAbove_zero]
                have h2 : Lplus ∘ (0 : Fin (t + 1)).succAbove = L 0 ∘ eIdx := by
                  funext x; simp [Lplus, Fin.succAbove_zero]
                rw [h1, h2]
              · intro c _ hc
                rw [ite_neg' (fun h => by
                  rcases (hhits 0 c).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hc h2
                  · exact hne0R h1)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_single (posLp p)]
              · rw [ite_pos' ((hhits posR0 (posLp p)).mpr (Or.inr ⟨rfl, rfl⟩))]
              · intro c _ hc
                rw [ite_neg' (fun h => by
                  rcases (hhits posR0 c).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hne0R h1.symm
                  · exact hc h2)]
              · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hrnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [ite_neg' (fun h => by
              rcases (hhits r c).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hrnot.1 h1
              · exact hrnot.2 h1)]
        let ε₀ : ℤ := (-1 : ℤ) ^ (eIdx.symm (Sum.inr ⟨0, hm1⟩)).1
        have hterm2 : ∀ p : Fin (k + 1),
            ((-1 : ℤ) ^ (posR0.1 + (posLp p).1) : K) •
              sdetSubDet K (Rplus p ∘ posR0.succAbove) (Lplus ∘ (posLp p).succAbove) =
            ((-1 : ℤ) ^ p.1 : K) • ((symMat K n).submatrix (R p.succ) (L p.succ)).det := by
          intro p
          let r0 : Fin t := eIdx.symm (Sum.inr ⟨0, hm1⟩)
          let lp : Fin t := eIdx.symm (Sum.inr p)
          let σR : Equiv.Perm (Fin t) := shiftSuccAbove 0 r0.succ (Fin.succ_ne_zero r0).symm
          let σL : Equiv.Perm (Fin t) := shiftSuccAbove 0 lp.succ (Fin.succ_ne_zero lp).symm
          let τL : Equiv.Perm (Fin t) := eIdx.symm.permCongr
            (Equiv.sumCongr (Equiv.refl Cset) (shiftSuccAbove p.succ 0 (Fin.succ_ne_zero p)))
          have hτL_apply : ∀ x : Fin t, τL x = eIdx.symm
              (Equiv.sumCongr (Equiv.refl Cset) (shiftSuccAbove p.succ 0 (Fin.succ_ne_zero p))
                (eIdx x)) := fun x => by
            dsimp only [τL, Equiv.permCongr_apply]; rw [Equiv.symm_symm]
          have hR_eq : Rplus p ∘ posR0.succAbove ∘ σR = R p.succ ∘ eIdx := by
            funext i
            change Rplus p (r0.succ.succAbove (σR i)) = R p.succ (eIdx i)
            rw [succAbove_shiftSuccAbove]
            by_cases hi : i = r0
            · subst hi
              have h0 : (0 : Fin (t + 1)).succAbove r0 = r0.succ := congrFun Fin.succAbove_zero r0
              rw [h0, ite_pos' rfl]
              simp only [Rplus, Fin.val_zero, ↓reduceDIte, r0, eIdx.apply_symm_apply, R, pathRevR]
            · have hne : (0 : Fin (t + 1)).succAbove i ≠ r0.succ := fun h =>
                hi (Fin.succ_injective _ ((congrFun Fin.succAbove_zero i).symm.trans h))
              rw [ite_neg' hne, Fin.succAbove_zero]
              dsimp only [Rplus]
              rw [dite_neg' (by simp)]
              have hfin : (⟨i.succ.1 - 1, by omega⟩ : Fin t) = i := Fin.ext (by simp)
              rw [hfin]
              change R 0 (eIdx i) = R p.succ (eIdx i)
              cases hx : eIdx i with
              | inl c => rfl
              | inr r =>
                  have hr0 : r.1 ≠ 0 := fun h0 => hi (eIdx.injective (by
                    rw [hx, eIdx.apply_symm_apply]; congr 1; exact Fin.ext h0))
                  dsimp only [R, pathRevR]; rw [dite_neg' hr0, dite_neg' hr0]
          have hL_eq : Lplus ∘ (posLp p).succAbove ∘ σL ∘ τL = L p.succ ∘ eIdx := by
            funext i
            change Lplus (lp.succ.succAbove (σL (τL i))) = L p.succ (eIdx i)
            rw [succAbove_shiftSuccAbove]
            by_cases hi : τL i = lp
            · have h0 : (0 : Fin (t + 1)).succAbove (τL i) = lp.succ := by
                rw [hi]; exact congrFun Fin.succAbove_zero lp
              rw [h0, ite_pos' rfl]
              simp only [Lplus, Fin.val_zero, ↓reduceDIte]
              have hei : eIdx i = Sum.inr ⟨0, hm1⟩ := by
                have h1 := congrArg eIdx hi
                rw [hτL_apply, eIdx.apply_symm_apply] at h1
                dsimp only [lp] at h1; rw [eIdx.apply_symm_apply] at h1
                cases hx : eIdx i with
                | inl c => rw [hx] at h1; cases h1
                | inr q =>
                    rw [hx] at h1
                    simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h1
                    have h2 := congrArg ((0 : Fin (k + 2)).succAbove) h1
                    rw [succAbove_shiftSuccAbove, Fin.succAbove_zero] at h2
                    by_cases hq : p.succ.succAbove q = 0
                    · have hq0 : q.1 = 0 := by
                        unfold Fin.succAbove at hq
                        split_ifs at hq with hlt
                        · exact congrArg Fin.val hq
                        · have hv := congrArg Fin.val hq; simp at hv
                      congr 1; exact Fin.ext hq0
                    · rw [ite_neg' hq] at h2
                      exact absurd h2 (Fin.succAbove_ne p.succ q)
              rw [hei]; dsimp only [L, pathRevL, U]
              have h0p : p.succ.succAbove ⟨0, hm1⟩ = 0 := by
                apply Fin.ext; unfold Fin.succAbove; simp [Fin.lt_def]
              rw [h0p]; simp only [Fin.val_zero, ↓reduceDIte]
            · have hne : (0 : Fin (t + 1)).succAbove (τL i) ≠ lp.succ := fun h =>
                hi (Fin.succ_injective _ ((congrFun Fin.succAbove_zero _).symm.trans h))
              rw [ite_neg' hne, Fin.succAbove_zero]
              dsimp only [Lplus]; rw [dite_neg' (by simp)]
              have hfin : (⟨(τL i).succ.1 - 1, by omega⟩ : Fin t) = τL i := Fin.ext (by simp)
              rw [hfin, hτL_apply, eIdx.apply_symm_apply]
              change L 0 (Equiv.sumCongr (Equiv.refl Cset)
                (shiftSuccAbove p.succ 0 (Fin.succ_ne_zero p)) (eIdx i)) = L p.succ (eIdx i)
              cases hx : eIdx i with
              | inl c => rfl
              | inr q =>
                  change U ((0 : Fin (k + 2)).succAbove (shiftSuccAbove p.succ 0 _ q)) =
                    U (p.succ.succAbove q)
                  rw [succAbove_shiftSuccAbove]
                  have hqne : p.succ.succAbove q ≠ 0 := by
                    intro h0; apply hi
                    rw [hτL_apply, hx]; dsimp only [lp]
                    simp only [Equiv.sumCongr_apply, Sum.map_inr]
                    congr 2
                    apply Fin.succAbove_right_injective (p := (0 : Fin (k + 2)))
                    rw [succAbove_shiftSuccAbove, ite_pos' h0, Fin.succAbove_zero]
                  rw [ite_neg' hqne]
          have hdet_eq : ((symMat K n).submatrix (R p.succ) (L p.succ)).det =
              (((Equiv.Perm.sign σR * Equiv.Perm.sign σL * Equiv.Perm.sign τL : ℤˣ) : ℤ) : K) •
                sdetSubDet K (Rplus p ∘ posR0.succAbove) (Lplus ∘ (posLp p).succAbove) := by
            have hreidx : ((symMat K n).submatrix (R p.succ) (L p.succ)).det =
                sdetSubDet K (R p.succ ∘ eIdx) (L p.succ ∘ eIdx) := by
              unfold sdetSubDet
              rw [← Matrix.det_reindex_self eIdx.symm]
              congr 1
            rw [hreidx, ← hR_eq, ← hL_eq]
            unfold sdetSubDet
            have hmat : (symMat K n).submatrix (Rplus p ∘ posR0.succAbove ∘ σR)
                  (Lplus ∘ (posLp p).succAbove ∘ σL ∘ τL) =
                ((((symMat K n).submatrix (Rplus p ∘ posR0.succAbove)
                  (Lplus ∘ (posLp p).succAbove)).submatrix σR id).submatrix id (σL * τL)) := by
              apply Matrix.ext; intro i j; rfl
            rw [hmat, Matrix.det_permute', Matrix.det_permute, map_mul]
            simp only [Units.val_mul, Int.cast_mul, MvPolynomial.smul_eq_C_mul,
              ← map_intCast (MvPolynomial.C (R := K)), map_mul]
            ring
          have hsR : (Equiv.Perm.sign σR : ℤ) = (-1 : ℤ) ^ r0.1 := by
            have h := sign_shiftSuccAbove (Fin.succ_ne_zero r0).symm
            rw [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at h
            linarith
          have hsL : (Equiv.Perm.sign σL : ℤ) = (-1 : ℤ) ^ lp.1 := by
            have h := sign_shiftSuccAbove (Fin.succ_ne_zero lp).symm
            rw [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at h
            linarith
          have hsT : (Equiv.Perm.sign τL : ℤ) = (-1 : ℤ) ^ p.1 := by
            dsimp only [τL]
            rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
            change ((Equiv.Perm.sign (1 : Equiv.Perm Cset) *
              Equiv.Perm.sign (shiftSuccAbove p.succ 0 (Fin.succ_ne_zero p)) : ℤˣ) : ℤ) = _
            rw [map_one, one_mul]
            have h := sign_shiftSuccAbove (Fin.succ_ne_zero p)
            rw [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
            linarith
          have hsign_prod : ((-1 : ℤ) ^ (posR0.1 + (posLp p).1) : ℤ) =
              (-1 : ℤ) ^ p.1 * ((Equiv.Perm.sign σR * Equiv.Perm.sign σL * Equiv.Perm.sign τL : ℤˣ) : ℤ) := by
            rw [Units.val_mul, Units.val_mul, hsR, hsL, hsT]
            have h1 : posR0.1 = r0.1 + 1 := rfl
            have h2 : (posLp p).1 = lp.1 + 1 := rfl
            have hsqp : (-1 : ℤ) ^ p.1 * (-1 : ℤ) ^ p.1 = 1 := by
              rw [← pow_add, show p.1 + p.1 = 2 * p.1 by omega, pow_mul]; norm_num
            rw [h1, h2, show r0.1 + 1 + (lp.1 + 1) = (r0.1 + lp.1) + 2 by omega, pow_add, pow_add]
            calc
              (-1 : ℤ) ^ r0.1 * (-1 : ℤ) ^ lp.1 * (-1 : ℤ) ^ 2
                  = 1 * ((-1 : ℤ) ^ r0.1 * (-1 : ℤ) ^ lp.1) := by ring
              _ = ((-1 : ℤ) ^ p.1 * (-1 : ℤ) ^ p.1) * ((-1 : ℤ) ^ r0.1 * (-1 : ℤ) ^ lp.1) := by rw [hsqp]
              _ = (-1 : ℤ) ^ p.1 * ((-1 : ℤ) ^ r0.1 * (-1 : ℤ) ^ lp.1 * (-1 : ℤ) ^ p.1) := by ring
          rw [hdet_eq, smul_smul]
          congr 1
          exact_mod_cast hsign_prod
        have hreidx0 : sdetSubDet K (R 0 ∘ eIdx) (L 0 ∘ eIdx) =
            ((symMat K n).submatrix (R 0) (L 0)).det := by
          unfold sdetSubDet
          rw [← Matrix.det_reindex_self eIdx.symm]
          congr 1
        have hsum_eq : ∑ p : Fin (k + 1),
              MvPolynomial.pderiv (symIdx (U p.succ) b) (sdetSubDet K (Rplus p) Lplus) =
            ((k + 2 : ℕ) : K) • ((symMat K n).submatrix (R 0) (L 0)).det := by
          have h1 : ∑ p : Fin (k + 1),
                MvPolynomial.pderiv (symIdx (U p.succ) b) (sdetSubDet K (Rplus p) Lplus) =
              ((k + 1 : ℕ) : K) • ((symMat K n).submatrix (R 0) (L 0)).det +
                ∑ p : Fin (k + 1), ((-1 : ℤ) ^ p.1 : K) •
                  ((symMat K n).submatrix (R p.succ) (L p.succ)).det := by
            simp only [hpderiv_p, hterm2, hreidx0, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul,
              map_natCast]
          have hzero : ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1 : K) •
              ((symMat K n).submatrix (R j) (L j)).det = 0 :=
            path_reversing_det_sum_eq_zero (K := K) Cset Subtype.val U eA'
          have hneg_term : ∀ p : Fin (k + 1),
              ((-1 : ℤ) ^ (p.succ).1 : K) • ((symMat K n).submatrix (R p.succ) (L p.succ)).det =
                -(((-1 : ℤ) ^ p.1 : K) • ((symMat K n).submatrix (R p.succ) (L p.succ)).det) := by
            intro p
            rw [Fin.val_succ, pow_succ, Int.cast_neg, Int.cast_one, mul_neg_one, neg_smul]
          rw [Fin.sum_univ_succ] at hzero
          simp only [Fin.val_zero, pow_zero, one_smul, hneg_term,
            Finset.sum_neg_distrib] at hzero
          have htail : ∑ p : Fin (k + 1), ((-1 : ℤ) ^ p.1 : K) •
              ((symMat K n).submatrix (R p.succ) (L p.succ)).det =
              ((symMat K n).submatrix (R 0) (L 0)).det :=
            (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hzero)).symm
          rw [h1, htail]
          have hadd : ((k + 2 : ℕ) : K) = ((k + 1 : ℕ) : K) + 1 := by push_cast; ring
          rw [hadd, add_smul, one_smul]
        have hR0_inj : Function.Injective (R 0 ∘ eIdx) := by
          refine Function.Injective.comp ?_ eIdx.injective
          intro x₁ x₂ hEq
          cases x₁ with
          | inl c₁ =>
              cases x₂ with
              | inl c₂ => exact congrArg Sum.inl (Subtype.ext hEq)
              | inr r₂ =>
                  dsimp only [R, pathRevR] at hEq
                  by_cases h0 : r₂.1 = 0
                  · rw [dite_pos' h0] at hEq
                    simp only [U, Fin.val_zero, ↓reduceDIte] at hEq
                    exact absurd (hEq ▸ (Finset.mem_inter.mp c₁.2).2) hbJ
                  · rw [dite_neg' h0] at hEq
                    exact absurd (hEq ▸ (Finset.mem_inter.mp c₁.2).2)
                      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase
                        (Finset.orderEmbOfFin_mem A'set hA'_card _))).2
          | inr r₁ =>
              cases x₂ with
              | inl c₂ =>
                  dsimp only [R, pathRevR] at hEq
                  by_cases h0 : r₁.1 = 0
                  · rw [dite_pos' h0] at hEq
                    simp only [U, Fin.val_zero, ↓reduceDIte] at hEq
                    exact absurd (hEq.symm ▸ (Finset.mem_inter.mp c₂.2).2) hbJ
                  · rw [dite_neg' h0] at hEq
                    exact absurd (hEq.symm ▸ (Finset.mem_inter.mp c₂.2).2)
                      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase
                        (Finset.orderEmbOfFin_mem A'set hA'_card _))).2
              | inr r₂ =>
                  congr 1
                  dsimp only [R, pathRevR] at hEq
                  by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
                  · exact Fin.ext (h1.trans h2.symm)
                  · rw [dite_pos' h1, dite_neg' h2] at hEq
                    simp only [U, Fin.val_zero, ↓reduceDIte] at hEq
                    exact absurd hEq.symm (Finset.ne_of_mem_erase
                      (Finset.orderEmbOfFin_mem A'set hA'_card _))
                  · rw [dite_neg' h1, dite_pos' h2] at hEq
                    simp only [U, Fin.val_zero, ↓reduceDIte] at hEq
                    exact absurd hEq (Finset.ne_of_mem_erase
                      (Finset.orderEmbOfFin_mem A'set hA'_card _))
                  · rw [dite_neg' h1, dite_neg' h2] at hEq
                    have hv := congrArg Fin.val (eA'.injective hEq); dsimp at hv
                    exact Fin.ext (by omega)
        have hL0_inj : Function.Injective (L 0 ∘ eIdx) := by
          refine Function.Injective.comp ?_ eIdx.injective
          intro x₁ x₂ hEq
          cases x₁ with
          | inl c₁ =>
              cases x₂ with
              | inl c₂ => exact congrArg Sum.inl (Subtype.ext hEq)
              | inr p₂ =>
                  dsimp only [L, pathRevL, U] at hEq
                  rw [dite_neg' (by simp [Fin.succAbove])] at hEq
                  exact absurd (hEq ▸ (Finset.mem_inter.mp c₁.2).1)
                    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Bset hJI_card _)).2
          | inr p₁ =>
              cases x₂ with
              | inl c₂ =>
                  dsimp only [L, pathRevL, U] at hEq
                  rw [dite_neg' (by simp [Fin.succAbove])] at hEq
                  exact absurd (hEq.symm ▸ (Finset.mem_inter.mp c₂.2).1)
                    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Bset hJI_card _)).2
              | inr p₂ =>
                  congr 1
                  dsimp only [L, pathRevL, U] at hEq
                  rw [dite_neg' (by simp [Fin.succAbove]), dite_neg' (by simp [Fin.succAbove])] at hEq
                  have hv := congrArg Fin.val (eB.injective hEq)
                  simp only [Fin.succAbove_zero, Fin.val_succ, Nat.add_sub_cancel] at hv
                  exact Fin.ext hv
        have hR0_img : Finset.univ.image (R 0 ∘ eIdx) = I := by
          refine Finset.eq_of_subset_of_card_le ?_ (by
            rw [Finset.card_image_of_injective _ hR0_inj, Finset.card_univ, Fintype.card_fin, hI])
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          change R 0 (eIdx i) ∈ I
          cases hx : eIdx i with
          | inl c => exact (Finset.mem_inter.mp c.2).1
          | inr r =>
              dsimp only [R, pathRevR]
              by_cases h0 : r.1 = 0
              · rw [dite_pos' h0]; simp only [U, Fin.val_zero, ↓reduceDIte]; exact hbI
              · rw [dite_neg' h0]
                exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase
                  (Finset.orderEmbOfFin_mem A'set hA'_card _))).1
        have hL0_img : Finset.univ.image (L 0 ∘ eIdx) = J := by
          refine Finset.eq_of_subset_of_card_le ?_ (by
            rw [Finset.card_image_of_injective _ hL0_inj, Finset.card_univ, Fintype.card_fin, hJ])
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          change L 0 (eIdx i) ∈ J
          cases hx : eIdx i with
          | inl c => exact (Finset.mem_inter.mp c.2).2
          | inr p =>
              dsimp only [L, pathRevL, U]
              rw [dite_neg' (by simp [Fin.succAbove])]
              exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Bset hJI_card _)).1
        have hex_perm : ∃ ε : ℤˣ, sdetMinor K I J hI hJ =
            ((ε : ℤ) : K) • ((symMat K n).submatrix (R 0) (L 0)).det := by
          have hsf : ∀ i : Fin t, ∃ q : Fin t, (R 0 ∘ eIdx) q = I.orderEmbOfFin hI i := fun i => by
            have hm : I.orderEmbOfFin hI i ∈ Finset.univ.image (R 0 ∘ eIdx) := by
              rw [hR0_img]; exact Finset.orderEmbOfFin_mem I hI i
            rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact ⟨q, hq⟩
          have hsg : ∀ j : Fin t, ∃ q : Fin t, (L 0 ∘ eIdx) q = J.orderEmbOfFin hJ j := fun j => by
            have hm : J.orderEmbOfFin hJ j ∈ Finset.univ.image (L 0 ∘ eIdx) := by
              rw [hL0_img]; exact Finset.orderEmbOfFin_mem J hJ j
            rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩; exact ⟨q, hq⟩
          choose pFun hpFun using hsf
          choose qFun hqFun using hsg
          have hp_inj : Function.Injective pFun := fun i₁ i₂ h =>
            (I.orderEmbOfFin hI).injective ((hpFun i₁).symm.trans ((congrArg (R 0 ∘ eIdx) h).trans (hpFun i₂)))
          have hq_inj : Function.Injective qFun := fun j₁ j₂ h =>
            (J.orderEmbOfFin hJ).injective ((hqFun j₁).symm.trans ((congrArg (L 0 ∘ eIdx) h).trans (hqFun j₂)))
          let σf : Equiv.Perm (Fin t) := Equiv.ofBijective pFun ((Finite.injective_iff_bijective).mp hp_inj)
          let σg : Equiv.Perm (Fin t) := Equiv.ofBijective qFun ((Finite.injective_iff_bijective).mp hq_inj)
          refine ⟨Equiv.Perm.sign σf * Equiv.Perm.sign σg, ?_⟩
          rw [← hreidx0]
          unfold sdetMinor sdetSubDet
          have hmat : (symMat K n).submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) =
              (((symMat K n).submatrix (R 0 ∘ eIdx) (L 0 ∘ eIdx)).submatrix σf id).submatrix id σg := by
            apply Matrix.ext; intro i j
            simp only [Matrix.submatrix_apply, id_eq]
            change (symMat K n) (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j) =
              (symMat K n) ((R 0 ∘ eIdx) (pFun i)) ((L 0 ∘ eIdx) (qFun j))
            rw [hpFun i, hqFun j]
          rw [hmat, Matrix.det_permute', Matrix.det_permute]
          simp only [Units.val_mul, Int.cast_mul, MvPolynomial.smul_eq_C_mul,
            ← map_intCast (MvPolynomial.C (R := K)), map_mul]
          ring
        rcases hex_perm with ⟨ε, hε⟩
        have hmem_sum : ((k + 2 : ℕ) : K) • ((symMat K n).submatrix (R 0) (L 0)).det ∈
            diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) t := by
          rw [← hsum_eq]
          exact Submodule.sum_mem _ fun p _ =>
            hpderiv_mem (symIdx (U p.succ) b) (sdetSubDet_mem_sdetMinorSpace K (Rplus p) Lplus)
        have hne_k2 : ((k + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmem0 : ((symMat K n).submatrix (R 0) (L 0)).det ∈
            diffDegSpace K (Submodule.span K ({sdetPoly K n} : Set _)) t := by
          have h1 := Submodule.smul_mem _ (((k + 2 : ℕ) : K)⁻¹) hmem_sum
          rwa [smul_smul, inv_mul_cancel₀ hne_k2, one_smul] at h1
        rw [hε]
        exact Submodule.smul_mem _ _ hmem0
      · -- Case A (`I ∪ J ≠ univ`): pick `a ∉ I ∪ J` and differentiate `(insert a I, insert a J)` by `X (symIdx a a)`
        have hne : (Finset.univ \ (I ∪ J)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact huniv (Finset.eq_univ_iff_forall.mpr fun x => hemp (Finset.mem_univ x))
        obtain ⟨a, ha⟩ := hne
        have haI : a ∉ I := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left J h)
        have haJ : a ∉ J := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right I h)
        let f : Fin (t + 1) → Fin n := fun i =>
          if hi : i.1 = 0 then a else I.orderEmbOfFin hI ⟨i.1 - 1, by omega⟩
        let g : Fin (t + 1) → Fin n := fun j =>
          if hj : j.1 = 0 then a else J.orderEmbOfFin hJ ⟨j.1 - 1, by omega⟩
        have hp : MvPolynomial.pderiv (symIdx a a) (sdetSubDet K f g) = sdetMinor K I J hI hJ := by
          rw [pderiv_sdetSubDet, Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · simp only [f, g, Fin.val_zero, ↓reduceDIte, ↓reduceIte, add_zero, pow_zero, one_smul]
              unfold sdetMinor
              have hf0 : (fun i : Fin (t + 1) => if hi : i.1 = 0 then a else
                  I.orderEmbOfFin hI ⟨i.1 - 1, by omega⟩) ∘ (0 : Fin (t + 1)).succAbove =
                  I.orderEmbOfFin hI := by funext x; simp [Fin.succAbove_zero]
              have hg0 : (fun j : Fin (t + 1) => if hj : j.1 = 0 then a else
                  J.orderEmbOfFin hJ ⟨j.1 - 1, by omega⟩) ∘ (0 : Fin (t + 1)).succAbove =
                  J.orderEmbOfFin hJ := by funext x; simp [Fin.succAbove_zero]
              rw [hf0, hg0]
            · intro c _ hc
              have hcne : c.1 ≠ 0 := fun h => hc (Fin.ext h)
              have hne' : symIdx (f 0) (g c) ≠ symIdx a a := by
                intro heq
                rcases (symIdx_eq_iff _ _ _ _).mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
                · dsimp only [g] at h2; rw [dite_neg' hcne] at h2
                  exact haJ (h2 ▸ Finset.orderEmbOfFin_mem J hJ _)
                · dsimp only [g] at h2; rw [dite_neg' hcne] at h2
                  exact haJ (h2 ▸ Finset.orderEmbOfFin_mem J hJ _)
              rw [ite_neg' hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr
            have hrne : r.1 ≠ 0 := fun h => hr (Fin.ext h)
            refine Finset.sum_eq_zero fun c _ => ?_
            have hne' : symIdx (f r) (g c) ≠ symIdx a a := by
              intro heq
              rcases (symIdx_eq_iff _ _ _ _).mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · dsimp only [f] at h1; rw [dite_neg' hrne] at h1
                exact haI (h1 ▸ Finset.orderEmbOfFin_mem I hI _)
              · dsimp only [f] at h1; rw [dite_neg' hrne] at h1
                exact haI (h1 ▸ Finset.orderEmbOfFin_mem I hI _)
            rw [ite_neg' hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hp]
        exact hpderiv_mem (symIdx a a) (sdetSubDet_mem_sdetMinorSpace K f g)

end PNP.DT14PfaffSymDetCore
