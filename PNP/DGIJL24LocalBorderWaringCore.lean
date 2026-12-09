/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EGOWSimplePolyRankCeilingCore
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Laurent-Series Local Border Waring Core (Dutta–Gesmundo–Ikenmeyer–Jindal–Lysikov 2024)

This module establishes the algebraic foundations for fixed-parameter debordering of Waring rank
following Pranjal Dutta, Fulvio Gesmundo, Christian Ikenmeyer, Gorav Jindal, and Vladimir Lysikov,
*Fixed-Parameter Debordering of Waring Rank*, STACS 2024, LIPIcs Vol. 289, pp. 30:1–30:15,
`doi:10.4230/LIPIcs.STACS.2024.30` (extended version `arXiv:2401.07631v1`):

1. **Homogeneous Linear Forms, Coordinate Pivots, & Waring Rank (`Section 1`):**
   - Defines `linForm`, projective proportionality `LinearProportional`, unweighted Waring rank
     `HasWaringRankLe`, and weighted Waring rank `HasWeightedWaringRankLe` (bridged directly to
     `PNP.EGOWSimplePolyRankCeilingCore.IsWaringRankAtMost`), proving subadditivity, linear
     substitution invariance, and exact equivalence over `[IsAlgClosed K]` for `1 ≤ d`.
   - Constructs the explicit coordinate-pivot `AlgEquiv` (`coordPivotEquiv`) mapping `X i₀` to any
     linear form `linForm v` with `v i₀ ≠ 0`.
2. **Weighted Formal Laurent-Series Border Waring Rank (`Section 2`):**
   - Models `K((ε))` border decompositions using Mathlib's `LaurentSeries K` and `PowerSeries K`
     via `IsRegularLaurent`, `HasLaurentLimit`, and `WeightedBorderDecomp`, normalizing every
     linear form `ℓ_k(ε) ∈ K[[ε]]^n` to satisfy `ℓ_k(0) ≠ 0` while placing all `ε`-poles strictly
     in scalar weights `c_k(ε) ∈ K((ε))`. This avoids Puiseux/power-series root extraction when
     differentiating `ℓ_k(ε)^d` and holds over arbitrary `[Field K] [CharZero K]`.
   - Proves `hasWeightedBorderRankLe_of_rawUnweighted`: every raw unweighted `K((ε))` border
     decomposition normalizes without root extraction into a `WeightedBorderDecomp`.
3. **Essential Variables (`Lemma 4`) & Derivative-Kernel Factor Inequality (`Section 3`):**
   - Defines `essVars f` as the dimension of the first partial derivative space `firstDerivSubspace`,
     proves `exists_linSubst_of_essVars_le` (reduction to `m` variables when `essVars f ≤ m` over
     `[CharZero K]`), proves `dgijl_lemma4_essVars_le_borderRank` (`essVars f ≤ r`) purely
     algebraically via `(r + 1) × (r + 1)` minors of regular Laurent series (plus the order-`k`
     derivative-space bound `pdDimEq_le_of_borderRank`), and proves `essVars_le_essVars_pow_mul`
     (`essVars g ≤ essVars (ℓ^a * g)` for `1 ≤ a`, `char K = 0`) via polynomial-shift derivations.
4. **Local Border Standardization (`Lemma 6`) & Euler Factoring (`Lemma 7`, `Section 4`):**
   - Proves `dgijl_lemma6_standard_local_decomp` using the corrected coordinate substitution
     `x̂_{i₀} = (γ_0 / α_{i₀}) x_{i₀} - ∑_{i ≠ i₀} (α_i / α_{i₀}) x_i` (fixing the STACS '24 /
     `arXiv:2401.07631v1` index typo `α_n / α_1`, whose failure at `n = 3` is witnessed explicitly
     in `lemma6_index_typo_fails_n3`).
   - Proves `dgijl_lemma7_local_border_factoring`: every homogeneous degree-`d` polynomial with a
     local `r`-summand weighted border decomposition (`1 ≤ r`, `r - 1 ≤ d`) based at `[v]` factors
     as `f = (linForm v)^(d - r + 1) * g` for homogeneous `g` of degree `r - 1`.
-/

namespace PNP.DGIJL24LocalBorderWaringCore

open scoped BigOperators
open HahnSeries MvPolynomial
open PNP.Depth3HomogeneousCircuitAndPDCore (HomogLinearForm pdSpaceEq pdDimEq tuplePDeriv)
open PNP.EGOWSimplePolyRankCeilingCore (HomogPolySpace IsWaringRankAtMost)

/-! ## Section 1: Homogeneous Linear Forms, Linear Substitutions, & Waring Rank -/

/-- Homogeneous linear form `∑ i : Fin n, C (v i) * X i` associated with a coefficient vector `v`. -/
noncomputable def linForm {R : Type} [CommSemiring R] {n : Nat} (v : Fin n → R) :
    MvPolynomial (Fin n) R :=
  ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i

/-- `linForm v` coincides with `(HomogLinearForm.mk v).toMvPoly`. -/
theorem linForm_eq_homogLinearForm {R : Type} [CommSemiring R] {n : Nat}
    (v : Fin n → R) :
    linForm v = (HomogLinearForm.mk v).toMvPoly := rfl

/-- Every `linForm v` is homogeneous of degree `1`. -/
theorem linForm_isHomogeneous {R : Type} [CommSemiring R] {n : Nat} (v : Fin n → R) :
    (linForm v).IsHomogeneous 1 :=
  (HomogLinearForm.mk v).isHomogeneous_one

/-- Coefficient of the single-variable monomial `Finsupp.single i 1` in `linForm v` is `v i`. -/
@[simp] theorem coeff_single_linForm {R : Type} [CommSemiring R] {n : Nat}
    (v : Fin n → R) (i : Fin n) :
    (linForm v).coeff (Finsupp.single i 1) = v i := by
  classical
  unfold linForm
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  · intro j _ hji
    have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
      intro h
      have := congrArg (fun f => f j) h
      simp [hji] at this
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `linForm` is injective on coefficient vectors. -/
theorem linForm_injective {R : Type} [CommSemiring R] {n : Nat} :
    Function.Injective (linForm (R := R) (n := n)) := by
  intro u v huv
  funext i
  have := congrArg (fun p => p.coeff (Finsupp.single i 1)) huv
  simpa using this

/-- `linForm 0 = 0`. -/
@[simp] theorem linForm_zero {R : Type} [CommSemiring R] {n : Nat} :
    linForm (0 : Fin n → R) = 0 := by
  simp [linForm]

/-- `linForm` preserves scalar multiplication. -/
@[simp] theorem linForm_smul {R : Type} [CommSemiring R] {n : Nat} (c : R) (v : Fin n → R) :
    linForm (c • v) = MvPolynomial.C c * linForm v := by
  simp [linForm, Finset.mul_sum, mul_assoc]

/-- `linForm` preserves vector addition. -/
@[simp] theorem linForm_add {R : Type} [CommSemiring R] {n : Nat} (u v : Fin n → R) :
    linForm (u + v) = linForm u + linForm v := by
  simp [linForm, add_mul, Finset.sum_add_distrib]

/-- `linForm` preserves vector subtraction. -/
@[simp] theorem linForm_sub {R : Type} [CommRing R] {n : Nat} (u v : Fin n → R) :
    linForm (u - v) = linForm u - linForm v := by
  simp [linForm, sub_mul, Finset.sum_sub_distrib]

/-- `linForm (Pi.single i 1) = X i`. -/
@[simp] theorem linForm_single_one {R : Type} [CommSemiring R] {n : Nat} [DecidableEq (Fin n)]
    (i : Fin n) :
    linForm (Pi.single i (1 : R)) = MvPolynomial.X i := by
  unfold linForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `linForm v = 0 ↔ v = 0`. -/
theorem linForm_eq_zero_iff {R : Type} [CommSemiring R] {n : Nat} {v : Fin n → R} :
    linForm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact linForm_injective (h.trans linForm_zero.symm)
  · rintro rfl; exact linForm_zero

/-- `linForm v ≠ 0 ↔ v ≠ 0`. -/
theorem linForm_ne_zero_iff {R : Type} [CommSemiring R] {n : Nat} {v : Fin n → R} :
    linForm v ≠ 0 ↔ v ≠ 0 :=
  not_congr linForm_eq_zero_iff

/-- Partial derivative of `linForm v` with respect to `X i` is `C (v i)`. -/
@[simp] theorem pderiv_linForm {R : Type} [CommSemiring R] {n : Nat}
    (i : Fin n) (v : Fin n → R) :
    MvPolynomial.pderiv i (linForm v) = MvPolynomial.C (v i) := by
  classical
  unfold linForm
  rw [map_sum, Finset.sum_eq_single i]
  · simp [Derivation.leibniz]
  · intro j _ hji
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne hji]
    simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Partial derivative of `(linForm v) ^ d` with respect to `X i`. -/
theorem pderiv_linForm_pow {R : Type} [CommSemiring R] {n : Nat}
    (i : Fin n) (v : Fin n → R) (d : Nat) :
    MvPolynomial.pderiv i ((linForm v) ^ d) =
      MvPolynomial.C ((d : R) * v i) * (linForm v) ^ (d - 1) := by
  cases d with
  | zero => simp
  | succ m =>
      rw [Derivation.leibniz_pow, pderiv_linForm]
      simp only [Nat.add_sub_cancel, smul_eq_mul, map_mul, map_natCast, nsmul_eq_mul]
      ring

/-- Evaluating `linForm v` at `a : Fin n → R` equals the dot product `∑ i, v i * a i`. -/
@[simp] theorem eval_linForm {R : Type} [CommSemiring R] {n : Nat}
    (v a : Fin n → R) :
    MvPolynomial.eval a (linForm v) = ∑ i : Fin n, v i * a i := by
  simp [linForm, map_sum]

/-- Mapping a ring homomorphism `φ : R →+* S` across `linForm v` maps coefficients entrywise. -/
@[simp] theorem map_linForm {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (v : Fin n → R) :
    MvPolynomial.map φ (linForm v) = linForm (φ ∘ v) := by
  simp [linForm, map_sum, Function.comp]

/-- Algebra homomorphism implementing a homogeneous linear substitution `X i ↦ linForm (A i)`. -/
noncomputable def linSubst {R : Type} [CommSemiring R] {n m : Nat}
    (A : Fin n → Fin m → R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R :=
  MvPolynomial.aeval (fun i => linForm (A i))

/-- `linSubst A` maps `linForm v` to `linForm (fun j => ∑ i, v i * A i j)`. -/
theorem linSubst_linForm {R : Type} [CommSemiring R] {n m : Nat}
    (A : Fin n → Fin m → R) (v : Fin n → R) :
    linSubst A (linForm v) = linForm (fun j => ∑ i : Fin n, v i * A i j) := by
  unfold linSubst linForm
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← map_sum]

/-- `linSubst A` preserves homogeneity of every degree `d`. -/
theorem linSubst_isHomogeneous {R : Type} [CommSemiring R] {n m d : Nat}
    (A : Fin n → Fin m → R) {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d) :
    (linSubst A f).IsHomogeneous d := by
  classical
  rw [MvPolynomial.as_sum f, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  have hdeg : μ.degree = d := by
    have hmem := hf (MvPolynomial.mem_support_iff.mp hμ)
    have hw : Finsupp.weight (1 : Fin n → Nat) μ = μ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) μ = ∑ i ∈ μ.support, μ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    exact hw.symm.trans hmem
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : linSubst A (MvPolynomial.C (f.coeff μ)) = MvPolynomial.C (f.coeff μ) := by
    simp [linSubst]
  rw [hC]
  have hprod : (linSubst A (Finsupp.prod μ fun i k => MvPolynomial.X i ^ k)).IsHomogeneous
      μ.degree := by
    rw [Finsupp.prod, map_prod]
    have hsum : (∑ i ∈ μ.support, μ i) = μ.degree := by
      rw [Finsupp.degree_apply]
    rw [← hsum]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_
    rw [map_pow, show linSubst A (MvPolynomial.X i) = linForm (A i) by simp [linSubst]]
    simpa using (linForm_isHomogeneous (A i)).pow (μ i)
  rw [← hdeg]
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin m) (f.coeff μ)).mul hprod

/-- Evaluating `linSubst A f` at `y` equals evaluating `f` at `fun i => ∑ j, A i j * y j`. -/
theorem eval_linSubst {R : Type} [CommSemiring R] {n m : Nat}
    (A : Fin n → Fin m → R) (f : MvPolynomial (Fin n) R) (y : Fin m → R) :
    MvPolynomial.eval y (linSubst A f) =
      MvPolynomial.eval (fun i => ∑ j : Fin m, A i j * y j) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hp]
      simp [linSubst]

/-- Projective proportionality `u = c • v` (`c ≠ 0`) on vectors in `Fin n → K`. -/
def LinearProportional {K : Type} [Field K] {n : Nat} (u v : Fin n → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ u = c • v

/-- `LinearProportional` is reflexive. -/
theorem linearProportional_refl {K : Type} [Field K] {n : Nat} (v : Fin n → K) :
    LinearProportional v v :=
  ⟨1, one_ne_zero, by simp⟩

/-- `LinearProportional` is symmetric. -/
theorem linearProportional_symm {K : Type} [Field K] {n : Nat} {u v : Fin n → K}
    (h : LinearProportional u v) : LinearProportional v u := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by ext i; simp [hc]⟩

/-- `LinearProportional` is transitive. -/
theorem linearProportional_trans {K : Type} [Field K] {n : Nat} {u v w : Fin n → K}
    (h1 : LinearProportional u v) (h2 : LinearProportional v w) :
    LinearProportional u w := by
  rcases h1 with ⟨c1, hc1, rfl⟩
  rcases h2 with ⟨c2, hc2, rfl⟩
  exact ⟨c1 * c2, mul_ne_zero hc1 hc2, by rw [mul_smul]⟩

/-- Characterization of `LinearProportional` in terms of `linForm`. -/
theorem linearProportional_iff_linForm {K : Type} [Field K] {n : Nat} {u v : Fin n → K} :
    LinearProportional u v ↔ ∃ c : K, c ≠ 0 ∧ linForm u = MvPolynomial.C c * linForm v := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, linForm_smul c v⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, linForm_injective ?_⟩
    rw [h, linForm_smul]

/-- Explicit coordinate-pivot `K`-algebra equivalence mapping `X i₀ ↦ linForm v` and fixing
`X j` for `j ≠ i₀`, given a nonzero pivot coefficient `v i₀ ≠ 0`. -/
noncomputable def coordPivotEquiv {K : Type} [Field K] {n : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K := by
  classical
  let fwd : Fin n → MvPolynomial (Fin n) K := fun j =>
    if j = i₀ then linForm v else MvPolynomial.X j
  let bwd : Fin n → MvPolynomial (Fin n) K := fun j =>
    if j = i₀ then
      MvPolynomial.C (v i₀)⁻¹ *
        (MvPolynomial.X i₀ - ∑ k ∈ Finset.univ.erase i₀, MvPolynomial.C (v k) * MvPolynomial.X k)
    else MvPolynomial.X j
  refine AlgEquiv.ofAlgHom (MvPolynomial.aeval fwd) (MvPolynomial.aeval bwd) ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
    by_cases hj : j = i₀
    · subst hj
      simp only [fwd, bwd, ↓reduceIte, map_mul, map_sub, map_sum, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
      have hlin : linForm v = MvPolynomial.C (v j) * MvPolynomial.X j +
          ∑ k ∈ Finset.univ.erase j, MvPolynomial.C (v k) * MvPolynomial.X k := by
        unfold linForm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [hlin]
      have herase : ∑ k ∈ Finset.univ.erase j,
          MvPolynomial.C (v k) * (if k = j then
            MvPolynomial.C (v j) * MvPolynomial.X j +
              ∑ m ∈ Finset.univ.erase j, MvPolynomial.C (v m) * MvPolynomial.X m
          else MvPolynomial.X k) =
          ∑ k ∈ Finset.univ.erase j, MvPolynomial.C (v k) * MvPolynomial.X k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [Finset.ne_of_mem_erase hk]
      rw [herase, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul]
    · simp [fwd, bwd, hj]
  · apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
    by_cases hj : j = i₀
    · subst hj
      simp only [fwd, bwd, ↓reduceIte]
      have hlin : linForm v = MvPolynomial.C (v j) * MvPolynomial.X j +
          ∑ k ∈ Finset.univ.erase j, MvPolynomial.C (v k) * MvPolynomial.X k := by
        unfold linForm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [hlin, map_add, map_mul, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X]
      simp only [↓reduceIte]
      have herase : ∑ k ∈ Finset.univ.erase j,
          MvPolynomial.aeval bwd (MvPolynomial.C (v k) * MvPolynomial.X k) =
          ∑ k ∈ Finset.univ.erase j, MvPolynomial.C (v k) * MvPolynomial.X k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [bwd, Finset.ne_of_mem_erase hk]
      rw [herase, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul, sub_add_cancel]
    · simp [fwd, bwd, hj]

/-- `coordPivotEquiv` sends `X i₀` to `linForm v`. -/
@[simp] theorem coordPivotEquiv_X_self {K : Type} [Field K] {n : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0) :
    coordPivotEquiv v i₀ hv (MvPolynomial.X i₀) = linForm v := by
  simp [coordPivotEquiv]

/-- `coordPivotEquiv` fixes `X j` for `j ≠ i₀`. -/
@[simp] theorem coordPivotEquiv_X_of_ne {K : Type} [Field K] {n : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0) {j : Fin n} (hj : j ≠ i₀) :
    coordPivotEquiv v i₀ hv (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [coordPivotEquiv, hj]

/-- `(coordPivotEquiv v i₀ hv).symm` sends `linForm v` back to `X i₀`. -/
@[simp] theorem coordPivotEquiv_symm_linForm {K : Type} [Field K] {n : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0) :
    (coordPivotEquiv v i₀ hv).symm (linForm v) = MvPolynomial.X i₀ := by
  rw [← coordPivotEquiv_X_self v i₀ hv, AlgEquiv.symm_apply_apply]

/-- `coordPivotEquiv` equals a `linSubst` along an explicit matrix `A`. -/
theorem coordPivotEquiv_eq_linSubst {K : Type} [Field K] {n : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0) :
    ∃ A : Fin n → Fin n → K, ∀ f, coordPivotEquiv v i₀ hv f = linSubst A f := by
  classical
  refine ⟨fun j => if j = i₀ then v else Pi.single j 1, fun f => ?_⟩
  change MvPolynomial.aeval _ f = MvPolynomial.aeval _ f
  have hfn : (fun j => if j = i₀ then linForm v else MvPolynomial.X j) =
      fun j => linForm (if j = i₀ then v else Pi.single j (1 : K)) := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj]
  rw [hfn]

/-- `(coordPivotEquiv v i₀ hv).symm` also equals a `linSubst`. -/
theorem coordPivotEquiv_symm_eq_linSubst {K : Type} [Field K] {n : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0) :
    ∃ B : Fin n → Fin n → K, ∀ f, (coordPivotEquiv v i₀ hv).symm f = linSubst B f := by
  classical
  let w : Fin n → K := fun k => if k = i₀ then (v i₀)⁻¹ else -(v i₀)⁻¹ * v k
  refine ⟨fun j => if j = i₀ then w else Pi.single j 1, fun f => ?_⟩
  change MvPolynomial.aeval _ f = MvPolynomial.aeval _ f
  have hfn : (fun j => if j = i₀ then
        MvPolynomial.C (v i₀)⁻¹ *
          (MvPolynomial.X i₀ - ∑ k ∈ Finset.univ.erase i₀, MvPolynomial.C (v k) * MvPolynomial.X k)
      else MvPolynomial.X j) =
      fun j => linForm (if j = i₀ then w else Pi.single j (1 : K)) := by
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp only [↓reduceIte, linForm, w]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, mul_sub, Finset.mul_sum]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, map_mul, map_neg]
      ring
    · simp [hj]
  rw [hfn]

/-- `coordPivotEquiv` preserves homogeneity of every degree `d`. -/
theorem coordPivotEquiv_isHomogeneous {K : Type} [Field K] {n d : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    (coordPivotEquiv v i₀ hv f).IsHomogeneous d := by
  obtain ⟨A, hA⟩ := coordPivotEquiv_eq_linSubst v i₀ hv
  rw [hA]
  exact linSubst_isHomogeneous A hf

/-- `(coordPivotEquiv v i₀ hv).symm` preserves homogeneity of every degree `d`. -/
theorem coordPivotEquiv_symm_isHomogeneous {K : Type} [Field K] {n d : Nat}
    (v : Fin n → K) (i₀ : Fin n) (hv : v i₀ ≠ 0)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    ((coordPivotEquiv v i₀ hv).symm f).IsHomogeneous d := by
  obtain ⟨B, hB⟩ := coordPivotEquiv_symm_eq_linSubst v i₀ hv
  rw [hB]
  exact linSubst_isHomogeneous B hf

/-- Weighted Waring rank upper bound predicate: `f = ∑_{k : Fin r} c_k · (linForm (L k))^d`. -/
def HasWeightedWaringRankLe {K : Type} [CommSemiring K] (n d : Nat)
    (f : MvPolynomial (Fin n) K) (r : Nat) : Prop :=
  ∃ (c : Fin r → K) (L : Fin r → Fin n → K),
    f = ∑ k : Fin r, MvPolynomial.C (c k) * (linForm (L k)) ^ d

/-- Unweighted Waring rank upper bound predicate (`Definition 2`):
`f = ∑_{k : Fin r} (linForm (L k))^d`. -/
def HasWaringRankLe {K : Type} [CommSemiring K] (n d : Nat)
    (f : MvPolynomial (Fin n) K) (r : Nat) : Prop :=
  ∃ L : Fin r → Fin n → K, f = ∑ k : Fin r, (linForm (L k)) ^ d

/-- `HasWeightedWaringRankLe` agrees verbatim with `PNP.EGOWSimplePolyRankCeilingCore.IsWaringRankAtMost`. -/
theorem hasWeightedWaringRankLe_iff_isWaringRankAtMost {K : Type} [CommSemiring K]
    (n d : Nat) (f : MvPolynomial (Fin n) K) (r : Nat) :
    HasWeightedWaringRankLe n d f r ↔ IsWaringRankAtMost n d f r := by
  constructor
  · rintro ⟨c, L, hf⟩
    exact ⟨c, fun k => HomogLinearForm.mk (L k), hf⟩
  · rintro ⟨c, L, hf⟩
    exact ⟨c, fun k => (L k).coeffs, hf⟩

/-- Every unweighted Waring decomposition is a weighted Waring decomposition with unit weights. -/
theorem hasWeightedWaringRankLe_of_hasWaringRankLe {K : Type} [CommSemiring K]
    {n d r : Nat} {f : MvPolynomial (Fin n) K} (h : HasWaringRankLe n d f r) :
    HasWeightedWaringRankLe n d f r := by
  rcases h with ⟨L, hf⟩
  exact ⟨fun _ => 1, L, by simpa using hf⟩

/-- Over an algebraically closed field (`1 ≤ d`), weighted and unweighted Waring rank coincide. -/
theorem hasWeightedWaringRankLe_iff_hasWaringRankLe_of_isAlgClosed
    {K : Type} [Field K] [IsAlgClosed K] {n d r : Nat} (hd : 1 ≤ d)
    {f : MvPolynomial (Fin n) K} :
    HasWeightedWaringRankLe n d f r ↔ HasWaringRankLe n d f r := by
  constructor
  · rintro ⟨c, L, hf⟩
    have hroot : ∀ k : Fin r, ∃ α : K, α ^ d = c k :=
      fun k => IsAlgClosed.exists_pow_nat_eq (c k) hd
    choose α hα using hroot
    refine ⟨fun k => α k • L k, ?_⟩
    rw [hf]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [linForm_smul, mul_pow, ← map_pow, hα k]
  · exact hasWeightedWaringRankLe_of_hasWaringRankLe

/-- Zero has weighted and unweighted Waring rank `≤ 0`. -/
theorem hasWaringRankLe_zero {K : Type} [CommSemiring K] (n d : Nat) :
    HasWaringRankLe n d (0 : MvPolynomial (Fin n) K) 0 :=
  ⟨Fin.elim0, by simp⟩

/-- Monotonicity of `HasWeightedWaringRankLe` in the rank bound `r`. -/
theorem hasWeightedWaringRankLe_mono {K : Type} [CommSemiring K]
    {n d r₁ r₂ : Nat} {f : MvPolynomial (Fin n) K}
    (h : HasWeightedWaringRankLe n d f r₁) (hle : r₁ ≤ r₂) :
    HasWeightedWaringRankLe n d f r₂ := by
  classical
  rcases h with ⟨c, L, hf⟩
  refine ⟨fun k => if hk : k.1 < r₁ then c ⟨k.1, hk⟩ else 0,
    fun k => if hk : k.1 < r₁ then L ⟨k.1, hk⟩ else 0, ?_⟩
  rw [hf]
  symm
  let S : Finset (Fin r₂) := Finset.univ.filter (fun k : Fin r₂ => k.1 < r₁)
  have hsub : S ⊆ Finset.univ := Finset.filter_subset _ _
  have hsplit : ∑ k : Fin r₂,
      MvPolynomial.C (if hk : k.1 < r₁ then c ⟨k.1, hk⟩ else 0) *
        (linForm (if hk : k.1 < r₁ then L ⟨k.1, hk⟩ else 0)) ^ d =
      ∑ k ∈ S,
        MvPolynomial.C (if hk : k.1 < r₁ then c ⟨k.1, hk⟩ else 0) *
          (linForm (if hk : k.1 < r₁ then L ⟨k.1, hk⟩ else 0)) ^ d := by
    rw [← Finset.sum_subset hsub]
    intro k _ hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (k : Fin r₁) _ => Fin.castLE hle k)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun _ _ _ _ hab => Fin.castLE_injective hle hab)
    (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩) ?_
  intro k _
  simp [k.2]

/-- Monotonicity of `HasWaringRankLe` in the rank bound `r` when `1 ≤ d`. -/
theorem hasWaringRankLe_mono {K : Type} [CommSemiring K]
    {n d r₁ r₂ : Nat} (hd : 1 ≤ d) {f : MvPolynomial (Fin n) K}
    (h : HasWaringRankLe n d f r₁) (hle : r₁ ≤ r₂) :
    HasWaringRankLe n d f r₂ := by
  classical
  rcases h with ⟨L, hf⟩
  refine ⟨fun k => if hk : k.1 < r₁ then L ⟨k.1, hk⟩ else 0, ?_⟩
  rw [hf]
  symm
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd
  let S : Finset (Fin r₂) := Finset.univ.filter (fun k : Fin r₂ => k.1 < r₁)
  have hsub : S ⊆ Finset.univ := Finset.filter_subset _ _
  have hsplit : ∑ k : Fin r₂, (linForm (if hk : k.1 < r₁ then L ⟨k.1, hk⟩ else 0)) ^ d =
      ∑ k ∈ S,
        (linForm (if hk : k.1 < r₁ then L ⟨k.1, hk⟩ else 0)) ^ d := by
    rw [← Finset.sum_subset hsub]
    intro k _ hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk, zero_pow hd0]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun (k : Fin r₁) _ => Fin.castLE hle k)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun _ _ _ _ hab => Fin.castLE_injective hle hab)
    (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩) ?_
  intro k _
  simp [k.2]

/-- Subadditivity of `HasWeightedWaringRankLe`. -/
theorem hasWeightedWaringRankLe_add {K : Type} [CommSemiring K]
    {n d r₁ r₂ : Nat} {f g : MvPolynomial (Fin n) K}
    (hf : HasWeightedWaringRankLe n d f r₁) (hg : HasWeightedWaringRankLe n d g r₂) :
    HasWeightedWaringRankLe n d (f + g) (r₁ + r₂) := by
  rcases hf with ⟨c₁, L₁, rfl⟩
  rcases hg with ⟨c₂, L₂, rfl⟩
  refine ⟨Fin.append c₁ c₂, Fin.append L₁ L₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Subadditivity of `HasWaringRankLe`. -/
theorem hasWaringRankLe_add {K : Type} [CommSemiring K]
    {n d r₁ r₂ : Nat} {f g : MvPolynomial (Fin n) K}
    (hf : HasWaringRankLe n d f r₁) (hg : HasWaringRankLe n d g r₂) :
    HasWaringRankLe n d (f + g) (r₁ + r₂) := by
  rcases hf with ⟨L₁, rfl⟩
  rcases hg with ⟨L₂, rfl⟩
  refine ⟨Fin.append L₁ L₂, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Finset subadditivity of `HasWeightedWaringRankLe`. -/
theorem hasWeightedWaringRankLe_sum {K : Type} [CommSemiring K] {ι : Type*} [DecidableEq ι]
    {n d : Nat} (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (r : ι → Nat)
    (h : ∀ i ∈ s, HasWeightedWaringRankLe n d (f i) (r i)) :
    HasWeightedWaringRankLe n d (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact hasWeightedWaringRankLe_of_hasWaringRankLe (hasWaringRankLe_zero n d)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hasWeightedWaringRankLe_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finset subadditivity of `HasWaringRankLe`. -/
theorem hasWaringRankLe_sum {K : Type} [CommSemiring K] {ι : Type*} [DecidableEq ι]
    {n d : Nat} (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) (r : ι → Nat)
    (h : ∀ i ∈ s, HasWaringRankLe n d (f i) (r i)) :
    HasWaringRankLe n d (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact hasWaringRankLe_zero n d
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hasWaringRankLe_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Scalar scaling preserves `HasWeightedWaringRankLe`. -/
theorem hasWeightedWaringRankLe_C_mul {K : Type} [CommSemiring K]
    {n d r : Nat} {f : MvPolynomial (Fin n) K} (a : K)
    (hf : HasWeightedWaringRankLe n d f r) :
    HasWeightedWaringRankLe n d (MvPolynomial.C a * f) r := by
  rcases hf with ⟨c, L, rfl⟩
  refine ⟨fun k => a * c k, L, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, mul_assoc]

/-- Linear substitutions preserve `HasWeightedWaringRankLe`. -/
theorem hasWeightedWaringRankLe_linSubst {K : Type} [CommSemiring K]
    {n m d r : Nat} (A : Fin n → Fin m → K) {f : MvPolynomial (Fin n) K}
    (hf : HasWeightedWaringRankLe n d f r) :
    HasWeightedWaringRankLe m d (linSubst A f) r := by
  rcases hf with ⟨c, L, rfl⟩
  refine ⟨c, fun k j => ∑ i : Fin n, L k i * A i j, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, linSubst_linForm]
  simp [linSubst]

/-- Linear substitutions preserve `HasWaringRankLe`. -/
theorem hasWaringRankLe_linSubst {K : Type} [CommSemiring K]
    {n m d r : Nat} (A : Fin n → Fin m → K) {f : MvPolynomial (Fin n) K}
    (hf : HasWaringRankLe n d f r) :
    HasWaringRankLe m d (linSubst A f) r := by
  rcases hf with ⟨L, rfl⟩
  refine ⟨fun k j => ∑ i : Fin n, L k i * A i j, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_pow, linSubst_linForm]

/-! ## Section 2: Weighted Formal Laurent-Series Border Waring Rank -/

/-- A formal Laurent series `s ∈ K((ε))` is regular at `ε = 0` when all negative-order
coefficients vanish (`s ∈ K[[ε]]`). -/
def IsRegularLaurent {K : Type} [Field K] (s : LaurentSeries K) : Prop :=
  ∀ m : ℤ, m < 0 → s.coeff m = 0

/-- `0` is regular. -/
theorem isRegularLaurent_zero {K : Type} [Field K] :
    IsRegularLaurent (0 : LaurentSeries K) := by
  intro m _; simp

/-- `1` is regular. -/
theorem isRegularLaurent_one {K : Type} [Field K] :
    IsRegularLaurent (1 : LaurentSeries K) := by
  intro m hm
  simp [HahnSeries.coeff_one, ne_of_lt hm]

/-- Every constant `HahnSeries.C a` is regular. -/
theorem isRegularLaurent_C {K : Type} [Field K] (a : K) :
    IsRegularLaurent (HahnSeries.C a : LaurentSeries K) := by
  intro m hm
  simp [HahnSeries.C, ne_of_lt hm]

/-- Every embedded power series `ofPowerSeries ℤ K p` is regular. -/
theorem isRegularLaurent_ofPowerSeries {K : Type} [Field K] (p : PowerSeries K) :
    IsRegularLaurent (HahnSeries.ofPowerSeries ℤ K p) := by
  intro m hm
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨n, _, hn⟩
  have hge : (0 : ℤ) ≤ m := hn ▸ Int.natCast_nonneg n
  linarith

/-- The `ε^0` coefficient of an embedded power series is its `PowerSeries.constantCoeff`. -/
@[simp] theorem coeff_zero_ofPowerSeries {K : Type} [Field K] (p : PowerSeries K) :
    (HahnSeries.ofPowerSeries ℤ K p).coeff 0 = PowerSeries.constantCoeff p := by
  simpa using (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := K) p 0)

/-- Sum of regular Laurent series is regular. -/
theorem isRegularLaurent_add {K : Type} [Field K] {s t : LaurentSeries K}
    (hs : IsRegularLaurent s) (ht : IsRegularLaurent t) :
    IsRegularLaurent (s + t) := by
  intro m hm
  rw [HahnSeries.coeff_add, hs m hm, ht m hm, add_zero]

/-- Negation of a regular Laurent series is regular. -/
theorem isRegularLaurent_neg {K : Type} [Field K] {s : LaurentSeries K}
    (hs : IsRegularLaurent s) :
    IsRegularLaurent (-s) := by
  intro m hm
  rw [HahnSeries.coeff_neg, hs m hm, neg_zero]

/-- Difference of regular Laurent series is regular. -/
theorem isRegularLaurent_sub {K : Type} [Field K] {s t : LaurentSeries K}
    (hs : IsRegularLaurent s) (ht : IsRegularLaurent t) :
    IsRegularLaurent (s - t) := by
  rw [sub_eq_add_neg]
  exact isRegularLaurent_add hs (isRegularLaurent_neg ht)

/-- Finset sum of regular Laurent series is regular. -/
theorem isRegularLaurent_sum {K : Type} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentSeries K) (hf : ∀ i ∈ s, IsRegularLaurent (f i)) :
    IsRegularLaurent (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularLaurent_zero (K := K)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isRegularLaurent_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Product of regular Laurent series is regular. -/
theorem isRegularLaurent_mul {K : Type} [Field K] {s t : LaurentSeries K}
    (hs : IsRegularLaurent s) (ht : IsRegularLaurent t) :
    IsRegularLaurent (s * t) := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hadd : x.1 + x.2 = m := (Finset.mem_antidiagonal.mp hx).2.2
  by_cases hx1 : x.1 < 0
  · rw [hs x.1 hx1, zero_mul]
  · have hx2 : x.2 < 0 := by linarith
    rw [ht x.2 hx2, mul_zero]

/-- Exact `ε^0` product rule for regular Laurent series: `(s * t).coeff 0 = s.coeff 0 * t.coeff 0`. -/
theorem coeff_zero_mul_of_isRegular {K : Type} [Field K] {s t : LaurentSeries K}
    (hs : IsRegularLaurent s) (ht : IsRegularLaurent t) :
    (s * t).coeff 0 = s.coeff 0 * t.coeff 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ Finset.antidiagonal s.isPWO_support t.isPWO_support 0
  · rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
    · intro x hx hne
      have hadd : x.1 + x.2 = 0 := (Finset.mem_antidiagonal.mp hx).2.2
      rcases lt_trichotomy x.1 0 with hlt | heq | hgt
      · rw [hs x.1 hlt, zero_mul]
      · have hx2 : x.2 = 0 := by linarith
        exact absurd (Prod.ext heq hx2) hne
      · have hx2 : x.2 < 0 := by linarith
        rw [ht x.2 hx2, mul_zero]
    · intro hnot; exact absurd h0 hnot
  · have hsum0 : ∑ x ∈ Finset.antidiagonal s.isPWO_support t.isPWO_support 0,
        s.coeff x.1 * t.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd : x.1 + x.2 = 0 := (Finset.mem_antidiagonal.mp hx).2.2
      rcases lt_trichotomy x.1 0 with hlt | heq | hgt
      · rw [hs x.1 hlt, zero_mul]
      · have hx2 : x.2 = 0 := by linarith
        have hpair : x = (0, 0) := Prod.ext heq hx2
        rw [hpair] at hx
        exact absurd hx h0
      · have hx2 : x.2 < 0 := by linarith
        rw [ht x.2 hx2, mul_zero]
    rw [hsum0]
    rw [Finset.mem_antidiagonal] at h0
    by_cases hs0 : s.coeff 0 = 0
    · rw [hs0, zero_mul]
    · by_cases ht0 : t.coeff 0 = 0
      · rw [ht0, mul_zero]
      · exact absurd ⟨hs0, ht0, zero_add 0⟩ h0

/-- Finset product of regular Laurent series is regular and commutes with `coeff 0`. -/
theorem isRegularLaurent_prod {K : Type} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentSeries K) (hf : ∀ i ∈ s, IsRegularLaurent (f i)) :
    IsRegularLaurent (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨isRegularLaurent_one, by simp⟩
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_reg := hf a (Finset.mem_insert_self a s)
      obtain ⟨hs_reg, hs_c0⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine ⟨isRegularLaurent_mul ha_reg hs_reg, ?_⟩
      rw [coeff_zero_mul_of_isRegular ha_reg hs_reg, hs_c0]

/-- Powers of regular Laurent series are regular and commute with `coeff 0`. -/
theorem isRegularLaurent_pow {K : Type} [Field K] {s : LaurentSeries K}
    (hs : IsRegularLaurent s) (k : Nat) :
    IsRegularLaurent (s ^ k) ∧ (s ^ k).coeff 0 = (s.coeff 0) ^ k := by
  induction k with
  | zero => exact ⟨isRegularLaurent_one, by simp⟩
  | succ m ih =>
      rw [pow_succ, pow_succ]
      refine ⟨isRegularLaurent_mul ih.1 hs, ?_⟩
      rw [coeff_zero_mul_of_isRegular ih.1 hs, ih.2]

/-- The `ε^0` coefficient of the determinant of a matrix of regular Laurent series equals the
determinant of the `ε^0`-evaluated matrix. -/
theorem coeff_zero_det_of_isRegular {K : Type} [Field K] {r : Nat}
    (M : Matrix (Fin r) (Fin r) (LaurentSeries K))
    (hM : ∀ i j, IsRegularLaurent (M i j)) :
    IsRegularLaurent M.det ∧ M.det.coeff 0 = (M.map fun s => s.coeff 0).det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      IsRegularLaurent ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, M (σ i) i) ∧
      ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, M (σ i) i).coeff 0 =
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, (M (σ i) i).coeff 0 := by
    intro σ
    obtain ⟨hreg, hc0⟩ := isRegularLaurent_prod Finset.univ (fun i => M (σ i) i)
      (fun i _ => hM (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
    · rw [h1]; simpa using And.intro hreg hc0
    · rw [hneg]
      refine ⟨?_, ?_⟩
      · simpa using isRegularLaurent_neg hreg
      · simpa [HahnSeries.coeff_neg] using congrArg Neg.neg hc0
  refine ⟨isRegularLaurent_sum Finset.univ _ (fun σ _ => (hterm σ).1), ?_⟩
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => (hterm σ).2

/-- The `ε^0` evaluation of a Laurent-series polynomial `F ∈ K((ε))[x]` equals `f ∈ K[x]`: every
monomial coefficient of `F` is regular at `ε = 0` and has `ε^0` term equal to `f.coeff μ`. -/
def HasLaurentLimit {K : Type} [Field K] {n : Nat}
    (F : MvPolynomial (Fin n) (LaurentSeries K)) (f : MvPolynomial (Fin n) K) : Prop :=
  ∀ μ : Fin n →₀ Nat, IsRegularLaurent (F.coeff μ) ∧ (F.coeff μ).coeff 0 = f.coeff μ

/-- Uniqueness of Laurent limits. -/
theorem hasLaurentLimit_unique {K : Type} [Field K] {n : Nat}
    {F : MvPolynomial (Fin n) (LaurentSeries K)} {f g : MvPolynomial (Fin n) K}
    (hf : HasLaurentLimit F f) (hg : HasLaurentLimit F g) : f = g := by
  ext μ
  exact (hf μ).2.symm.trans (hg μ).2

/-- Zero polynomial has Laurent limit `0`. -/
theorem hasLaurentLimit_zero {K : Type} [Field K] {n : Nat} :
    HasLaurentLimit (0 : MvPolynomial (Fin n) (LaurentSeries K)) 0 := by
  intro μ
  exact ⟨by simpa using isRegularLaurent_zero (K := K), by simp⟩

/-- Addition preserves `HasLaurentLimit`. -/
theorem hasLaurentLimit_add {K : Type} [Field K] {n : Nat}
    {F G : MvPolynomial (Fin n) (LaurentSeries K)} {f g : MvPolynomial (Fin n) K}
    (hF : HasLaurentLimit F f) (hG : HasLaurentLimit G g) :
    HasLaurentLimit (F + G) (f + g) := by
  intro μ
  have hFG : (F + G).coeff μ = F.coeff μ + G.coeff μ := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  have hfg : (f + g).coeff μ = f.coeff μ + g.coeff μ := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  rw [hFG, hfg]
  exact ⟨isRegularLaurent_add (hF μ).1 (hG μ).1,
    by rw [HahnSeries.coeff_add, (hF μ).2, (hG μ).2]⟩

/-- Subtraction preserves `HasLaurentLimit`. -/
theorem hasLaurentLimit_sub {K : Type} [Field K] {n : Nat}
    {F G : MvPolynomial (Fin n) (LaurentSeries K)} {f g : MvPolynomial (Fin n) K}
    (hF : HasLaurentLimit F f) (hG : HasLaurentLimit G g) :
    HasLaurentLimit (F - G) (f - g) := by
  intro μ
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  exact ⟨isRegularLaurent_sub (hF μ).1 (hG μ).1,
    by rw [HahnSeries.coeff_sub, (hF μ).2, (hG μ).2]⟩

/-- Finset sums preserve `HasLaurentLimit`. -/
theorem hasLaurentLimit_sum {K : Type} [Field K] {n : Nat} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin n) (LaurentSeries K)) (f : ι → MvPolynomial (Fin n) K)
    (h : ∀ i ∈ s, HasLaurentLimit (F i) (f i)) :
    HasLaurentLimit (∑ i ∈ s, F i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLaurentLimit_zero (K := K) (n := n)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hasLaurentLimit_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Multiplying by a regular Laurent scalar preserves `HasLaurentLimit`. -/
theorem hasLaurentLimit_C_mul {K : Type} [Field K] {n : Nat}
    {s : LaurentSeries K} (hs : IsRegularLaurent s)
    {F : MvPolynomial (Fin n) (LaurentSeries K)} {f : MvPolynomial (Fin n) K}
    (hF : HasLaurentLimit F f) :
    HasLaurentLimit (MvPolynomial.C s * F) (MvPolynomial.C (s.coeff 0) * f) := by
  intro μ
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  exact ⟨isRegularLaurent_mul hs (hF μ).1,
    by rw [coeff_zero_mul_of_isRegular hs (hF μ).1, (hF μ).2]⟩

/-- Natural-number casts into `LaurentSeries K` are regular with `ε^0` coefficient `(k : K)`. -/
theorem isRegularLaurent_natCast {K : Type} [Field K] (k : Nat) :
    IsRegularLaurent (k : LaurentSeries K) ∧ ((k : LaurentSeries K)).coeff 0 = (k : K) := by
  induction k with
  | zero => exact ⟨by simpa using isRegularLaurent_zero (K := K), by simp⟩
  | succ m ih =>
      refine ⟨?_, ?_⟩
      · simpa only [Nat.cast_succ] using isRegularLaurent_add ih.1 isRegularLaurent_one
      · simp [Nat.cast_succ, HahnSeries.coeff_add, ih.2]

/-- Partial derivatives commute with `HasLaurentLimit`. -/
theorem hasLaurentLimit_pderiv {K : Type} [Field K] {n : Nat} (i : Fin n)
    {F : MvPolynomial (Fin n) (LaurentSeries K)} {f : MvPolynomial (Fin n) K}
    (hF : HasLaurentLimit F f) :
    HasLaurentLimit (MvPolynomial.pderiv i F) (MvPolynomial.pderiv i f) := by
  intro μ
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  obtain ⟨hnat, hnat0⟩ := isRegularLaurent_natCast (K := K) (μ i + 1)
  have hcast : ((μ i : LaurentSeries K) + 1) = ((μ i + 1 : Nat) : LaurentSeries K) := by push_cast; rfl
  have hcastK : ((μ i : K) + 1) = ((μ i + 1 : Nat) : K) := by push_cast; rfl
  rw [hcast, hcastK]
  exact ⟨isRegularLaurent_mul (hF (μ + Finsupp.single i 1)).1 hnat,
    by rw [coeff_zero_mul_of_isRegular (hF (μ + Finsupp.single i 1)).1 hnat,
      (hF (μ + Finsupp.single i 1)).2, hnat0]⟩

/-- Embedding a power-series polynomial `P ∈ K[[ε]][x]` into `K((ε))[x]` has Laurent limit
`P.map PowerSeries.constantCoeff`. -/
theorem hasLaurentLimit_map_ofPowerSeries {K : Type} [Field K] {n : Nat}
    (P : MvPolynomial (Fin n) (PowerSeries K)) :
    HasLaurentLimit (MvPolynomial.map (HahnSeries.ofPowerSeries ℤ K) P)
      (MvPolynomial.map (PowerSeries.constantCoeff (R := K)) P) := by
  intro μ
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact ⟨isRegularLaurent_ofPowerSeries (P.coeff μ), coeff_zero_ofPowerSeries (P.coeff μ)⟩

/-- Every regular Laurent-series polynomial `F` lifts back to a power-series polynomial `P`
whose image under `ofPowerSeries` equals `F`. -/
theorem exists_powerSeries_poly_of_hasLaurentLimit {K : Type} [Field K] {n : Nat}
    {F : MvPolynomial (Fin n) (LaurentSeries K)} {f : MvPolynomial (Fin n) K}
    (hF : HasLaurentLimit F f) :
    ∃ P : MvPolynomial (Fin n) (PowerSeries K),
      MvPolynomial.map (HahnSeries.ofPowerSeries ℤ K) P = F ∧
      MvPolynomial.map (PowerSeries.constantCoeff (R := K)) P = f := by
  classical
  let toPS : LaurentSeries K → PowerSeries K := fun s => PowerSeries.mk (fun k : ℕ => s.coeff (k : ℤ))
  refine ⟨∑ μ ∈ F.support, MvPolynomial.monomial μ (toPS (F.coeff μ)), ?_, ?_⟩
  · apply MvPolynomial.ext
    intro μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ F.support
    · rw [Finset.sum_eq_single μ]
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
        apply HahnSeries.ext
        funext m
        by_cases hm : m < 0
        · rw [isRegularLaurent_ofPowerSeries _ m hm, (hF μ).1 m hm]
        · lift m to ℕ using (not_lt.mp hm)
          rw [HahnSeries.ofPowerSeries_apply_coeff]
          simp [toPS]
      · intro ν _ hνμ; simp [MvPolynomial.coeff_monomial, hνμ]
      · intro hnot; exact absurd hμ hnot
    · have h0 : F.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
      rw [Finset.sum_eq_zero]
      · simp [h0]
      · intro ν hν
        have hνμ : ν ≠ μ := fun h => hμ (h ▸ hν)
        simp [MvPolynomial.coeff_monomial, hνμ]
  · ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ F.support
    · rw [Finset.sum_eq_single μ]
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, toPS, PowerSeries.constantCoeff_mk]
        exact (hF μ).2
      · intro ν _ hνμ; simp [MvPolynomial.coeff_monomial, hνμ]
      · intro hnot; exact absurd hμ hnot
    · have h0 : F.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
      rw [Finset.sum_eq_zero]
      · simp only [map_zero]
        rw [← (hF μ).2, h0]; simp
      · intro ν hν
        have hνμ : ν ≠ μ := fun h => hμ (h ▸ hν)
        simp [MvPolynomial.coeff_monomial, hνμ]

/-- Applying any `K[[ε]]`-linear substitution `A` to `F` commutes with `HasLaurentLimit`, evaluating
`A` at `ε = 0` on the limit `f`. -/
theorem hasLaurentLimit_linSubst_powerSeries {K : Type} [Field K] {n m : Nat}
    (A : Fin n → Fin m → PowerSeries K)
    {F : MvPolynomial (Fin n) (LaurentSeries K)} {f : MvPolynomial (Fin n) K}
    (hF : HasLaurentLimit F f) :
    HasLaurentLimit
      (linSubst (fun i j => HahnSeries.ofPowerSeries ℤ K (A i j)) F)
      (linSubst (fun i j => PowerSeries.constantCoeff (A i j)) f) := by
  obtain ⟨P, rfl, rfl⟩ := exists_powerSeries_poly_of_hasLaurentLimit hF
  have hmap_lin : ∀ (R S : Type) [CommSemiring R] [CommSemiring S] (φ : R →+* S)
      (B : Fin n → Fin m → R) (Q : MvPolynomial (Fin n) R),
      linSubst (fun i j => φ (B i j)) (MvPolynomial.map φ Q) =
        MvPolynomial.map φ (linSubst B Q) := by
    intro R S _ _ φ B Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [linSubst]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.map_X, hp]
        congr 1
        simp only [linSubst, MvPolynomial.aeval_X]
        rw [map_linForm]
        rfl
  rw [hmap_lin _ _ (HahnSeries.ofPowerSeries ℤ K) A P,
      hmap_lin _ _ (PowerSeries.constantCoeff (R := K)) A P]
  exact hasLaurentLimit_map_ofPowerSeries (linSubst A P)

/-- Any `K`-linear substitution lifts to `LaurentSeries K` via `HahnSeries.C` and preserves
`HasLaurentLimit`. -/
theorem hasLaurentLimit_linSubst_const {K : Type} [Field K] {n m : Nat}
    (A : Fin n → Fin m → K)
    {F : MvPolynomial (Fin n) (LaurentSeries K)} {f : MvPolynomial (Fin n) K}
    (hF : HasLaurentLimit F f) :
    HasLaurentLimit
      (linSubst (fun i j => HahnSeries.C (A i j)) F)
      (linSubst A f) := by
  have h := hasLaurentLimit_linSubst_powerSeries (fun i j => PowerSeries.C (A i j)) hF
  simpa [HahnSeries.ofPowerSeries_C, PowerSeries.constantCoeff_C] using h

/-- Predicate asserting a power-series linear form `ℓ ∈ K[[ε]]^n` has nonzero constant term `ℓ(0) ≠ 0`. -/
def IsNonzeroAtZero {K : Type} [Field K] {n : Nat} (ℓ : Fin n → PowerSeries K) : Prop :=
  ∃ i : Fin n, PowerSeries.constantCoeff (ℓ i) ≠ 0

/-- The `ε = 0` coefficient vector `ℓ(0) ∈ K^n` of a power-series linear form `ℓ ∈ K[[ε]]^n`. -/
def limitVec {K : Type} [Field K] {n : Nat} (ℓ : Fin n → PowerSeries K) : Fin n → K :=
  fun i => PowerSeries.constantCoeff (ℓ i)

/-- `IsNonzeroAtZero ℓ ↔ limitVec ℓ ≠ 0`. -/
theorem isNonzeroAtZero_iff_limitVec_ne_zero {K : Type} [Field K] {n : Nat}
    (ℓ : Fin n → PowerSeries K) :
    IsNonzeroAtZero ℓ ↔ limitVec ℓ ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h0
    exact hi (congrFun h0 i)
  · intro hne
    by_contra hall
    apply hne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩

/-- The `K((ε))` linear form associated with `ℓ : Fin n → PowerSeries K`. -/
noncomputable def psLinForm {K : Type} [Field K] {n : Nat} (ℓ : Fin n → PowerSeries K) :
    MvPolynomial (Fin n) (LaurentSeries K) :=
  linForm (fun i => HahnSeries.ofPowerSeries ℤ K (ℓ i))

/-- A weighted `r`-summand formal Laurent-series border Waring decomposition of `f` of degree `d`:
`f = lim_{ε → 0} ∑_{k : Fin r} c_k(ε) · ℓ_k(ε)^d`, with every `ℓ_k ∈ K[[ε]]^n` normalized to
`ℓ_k(0) ≠ 0` and all negative powers of `ε` carried cleanly in the scalar weights `c_k ∈ K((ε))`. -/
structure WeightedBorderDecomp (K : Type) [Field K] (n d : Nat)
    (f : MvPolynomial (Fin n) K) (r : Nat) where
  -- Laurent-series scalar weights `c_k(ε) ∈ K((ε))` (may have poles at `ε = 0`).
  c : Fin r → LaurentSeries K
  -- Regular power-series linear-form coefficient vectors `ℓ_k(ε) ∈ K[[ε]]^n`.
  ℓ : Fin r → Fin n → PowerSeries K
  -- Normalization: every linear form satisfies `ℓ_k(0) ≠ 0`.
  hnonzero : ∀ k : Fin r, IsNonzeroAtZero (ℓ k)
  -- Laurent limit equality `∑ k, c_k(ε) ℓ_k(ε)^d = f + O(ε)`.
  hlimit : HasLaurentLimit (∑ k : Fin r, MvPolynomial.C (c k) * (psLinForm (ℓ k)) ^ d) f

/-- Weighted border Waring rank upper bound predicate: `f` has an `r`-summand `WeightedBorderDecomp`. -/
def HasWeightedBorderRankLe (K : Type) [Field K] (n d : Nat)
    (f : MvPolynomial (Fin n) K) (r : Nat) : Prop :=
  Nonempty (WeightedBorderDecomp K n d f r)

/-- Raw unweighted `K((ε))` border Waring rank predicate (`Definition 3`):
`f = lim_{ε → 0} ∑_{k : Fin r} L_k(ε)^d` with arbitrary `L_k ∈ K((ε))^n`. -/
def HasRawUnweightedBorderRankLe (K : Type) [Field K] (n d : Nat)
    (f : MvPolynomial (Fin n) K) (r : Nat) : Prop :=
  ∃ L : Fin r → Fin n → LaurentSeries K,
    HasLaurentLimit (∑ k : Fin r, (linForm (L k)) ^ d) f

/-- Factoring out the minimum `ε`-order `q` of a nonzero vector `L ∈ K((ε))^n` writes
`L = ε^q · ℓ` with `ℓ ∈ K[[ε]]^n` and `ℓ(0) ≠ 0`. -/
theorem factor_laurent_vec_nonzero {K : Type} [Field K] {n : Nat}
    (L : Fin n → LaurentSeries K) (hL : L ≠ 0) :
    ∃ (q : ℤ) (ℓ : Fin n → PowerSeries K),
      IsNonzeroAtZero ℓ ∧
      ∀ i : Fin n, L i = HahnSeries.single q (1 : K) * HahnSeries.ofPowerSeries ℤ K (ℓ i) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => L i ≠ 0)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hL
    funext i
    by_contra hne
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [h] at this
    exact Finset.notMem_empty i this
  let q : ℤ := S.inf' hSne (fun i => (L i).order)
  let ℓ : Fin n → PowerSeries K := fun i => PowerSeries.mk (fun k : ℕ => (L i).coeff (q + k))
  have hle_q : ∀ i : Fin n, L i ≠ 0 → q ≤ (L i).order := fun i hi =>
    Finset.inf'_le (f := fun j => (L j).order) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨i₀, hi₀S, hi₀q⟩ := Finset.exists_mem_eq_inf' hSne (fun i => (L i).order)
  have hi₀ne : L i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  refine ⟨q, ℓ, ⟨i₀, ?_⟩, ?_⟩
  · simp only [ℓ, PowerSeries.constantCoeff_mk, Nat.cast_zero, add_zero]
    rw [show q = (L i₀).order from hi₀q]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hi₀ne
  · intro i
    ext m
    rw [HahnSeries.coeff_single_mul, one_mul]
    by_cases hm : m - q < 0
    · rw [isRegularLaurent_ofPowerSeries _ (m - q) hm]
      by_cases hi : L i = 0
      · simp [hi]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith [hle_q i hi])
    · lift (m - q) to ℕ using (not_lt.mp hm) with k hk
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      simp only [ℓ, PowerSeries.coeff_mk]
      have hmq : q + (k : ℤ) = m := by linarith
      rw [hmq]

/-- **Puiseux-Free Normalization Theorem:** Every raw unweighted `K((ε))` border decomposition of
degree `d ≥ 1` (`n ≥ 1`) normalizes directly to a `WeightedBorderDecomp` with the same number of
summands `r`, keeping all linear forms regular with `ℓ_k(0) ≠ 0` and placing all poles in `c_k`. -/
theorem hasWeightedBorderRankLe_of_rawUnweighted {K : Type} [Field K]
    {n d r : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) {f : MvPolynomial (Fin n) K}
    (h : HasRawUnweightedBorderRankLe K n d f r) :
    HasWeightedBorderRankLe K n d f r := by
  classical
  rcases h with ⟨L, hlim⟩
  have hterm : ∀ k : Fin r, ∃ (ck : LaurentSeries K) (ℓk : Fin n → PowerSeries K),
      IsNonzeroAtZero ℓk ∧
      MvPolynomial.C ck * (psLinForm ℓk) ^ d = (linForm (L k)) ^ d := by
    intro k
    by_cases hLk : L k = 0
    · refine ⟨0, fun i => if i = ⟨0, hn⟩ then 1 else 0,
        ⟨⟨0, hn⟩, by simp⟩, ?_⟩
      rw [hLk, linForm_zero, zero_pow (Nat.pos_iff_ne_zero.mp hd)]
      simp
    · obtain ⟨q, ℓk, hnz, hfac⟩ := factor_laurent_vec_nonzero (L k) hLk
      refine ⟨(HahnSeries.single q (1 : K)) ^ d, ℓk, hnz, ?_⟩
      have hlin : linForm (L k) = MvPolynomial.C (HahnSeries.single q (1 : K)) * psLinForm ℓk := by
        unfold psLinForm
        rw [← linForm_smul]
        congr 1
        funext i
        exact hfac i
      rw [hlin, mul_pow, ← MvPolynomial.C_pow]
  choose c ℓ hnz heq using hterm
  refine ⟨⟨c, ℓ, hnz, ?_⟩⟩
  have hsum : (∑ k : Fin r, MvPolynomial.C (c k) * (psLinForm (ℓ k)) ^ d) =
      ∑ k : Fin r, (linForm (L k)) ^ d :=
    Finset.sum_congr rfl fun k _ => heq k
  rw [hsum]
  exact hlim

/-- Every weighted Waring decomposition yields a constant-in-`ε` weighted border decomposition (`n ≥ 1`). -/
theorem hasWeightedBorderRankLe_of_hasWeightedWaringRankLe {K : Type} [Field K]
    {n d r : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) {f : MvPolynomial (Fin n) K}
    (h : HasWeightedWaringRankLe n d f r) :
    HasWeightedBorderRankLe K n d f r := by
  classical
  rcases h with ⟨c, L, rfl⟩
  let c' : Fin r → LaurentSeries K := fun k =>
    if L k = 0 then 0 else HahnSeries.C (c k)
  let ℓ' : Fin r → Fin n → PowerSeries K := fun k =>
    if L k = 0 then (fun i => if i = ⟨0, hn⟩ then 1 else 0)
    else (fun i => PowerSeries.C (L k i))
  refine ⟨⟨c', ℓ', ?_, ?_⟩⟩
  · intro k
    by_cases hLk : L k = 0
    · exact ⟨⟨0, hn⟩, by simp [ℓ', hLk]⟩
    · have hex : ∃ i, L k i ≠ 0 := by
        by_contra hall; push Not at hall; exact hLk (funext hall)
      rcases hex with ⟨i, hi⟩
      exact ⟨i, by simp [ℓ', hLk, hi]⟩
  · have hP : (∑ k : Fin r, MvPolynomial.C (c' k) * (psLinForm (ℓ' k)) ^ d) =
        MvPolynomial.map (HahnSeries.ofPowerSeries ℤ K)
          (∑ k : Fin r, MvPolynomial.C (if L k = 0 then 0 else PowerSeries.C (c k)) *
            (linForm (ℓ' k)) ^ d) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, MvPolynomial.map_C, map_pow, map_linForm]
      congr 1
      by_cases hLk : L k = 0
      · simp [c', hLk]
      · simp [c', hLk, HahnSeries.ofPowerSeries_C]
    rw [hP]
    have hlim := hasLaurentLimit_map_ofPowerSeries
      (∑ k : Fin r, MvPolynomial.C (if L k = 0 then 0 else PowerSeries.C (c k)) *
        (linForm (ℓ' k)) ^ d)
    have hval : MvPolynomial.map (PowerSeries.constantCoeff (R := K))
        (∑ k : Fin r, MvPolynomial.C (if L k = 0 then 0 else PowerSeries.C (c k)) *
          (linForm (ℓ' k)) ^ d) =
        ∑ k : Fin r, MvPolynomial.C (c k) * (linForm (L k)) ^ d := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, MvPolynomial.map_C, map_pow, map_linForm]
      by_cases hLk : L k = 0
      · simp [hLk, zero_pow (Nat.pos_iff_ne_zero.mp hd)]
      · simp only [hLk, ↓reduceIte, PowerSeries.constantCoeff_C]
        congr 2
        congr 1
        funext i
        simp [ℓ', hLk]
    rw [hval] at hlim
    exact hlim

/-- Monotonicity of `HasWeightedBorderRankLe` in the rank bound `r` (`n ≥ 1`). -/
theorem hasWeightedBorderRankLe_mono {K : Type} [Field K]
    {n d r₁ r₂ : Nat} (hn : 1 ≤ n) {f : MvPolynomial (Fin n) K}
    (h : HasWeightedBorderRankLe K n d f r₁) (hle : r₁ ≤ r₂) :
    HasWeightedBorderRankLe K n d f r₂ := by
  classical
  rcases h with ⟨D⟩
  let dummy : Fin n → PowerSeries K := fun i => if i = ⟨0, hn⟩ then 1 else 0
  refine ⟨⟨fun k => if hk : k.1 < r₁ then D.c ⟨k.1, hk⟩ else 0,
    fun k => if hk : k.1 < r₁ then D.ℓ ⟨k.1, hk⟩ else dummy, ?_, ?_⟩⟩
  · intro k
    by_cases hk : k.1 < r₁
    · simp only [hk, ↓reduceDIte]; exact D.hnonzero ⟨k.1, hk⟩
    · simp only [hk, ↓reduceDIte]; exact ⟨⟨0, hn⟩, by simp [dummy]⟩
  · have hsum : (∑ k : Fin r₂,
        MvPolynomial.C (if hk : k.1 < r₁ then D.c ⟨k.1, hk⟩ else 0) *
          (psLinForm (if hk : k.1 < r₁ then D.ℓ ⟨k.1, hk⟩ else dummy)) ^ d) =
        ∑ k : Fin r₁, MvPolynomial.C (D.c k) * (psLinForm (D.ℓ k)) ^ d := by
      let S : Finset (Fin r₂) := Finset.univ.filter (fun k : Fin r₂ => k.1 < r₁)
      have hsub : S ⊆ Finset.univ := Finset.filter_subset _ _
      have hfilt : ∑ k : Fin r₂,
          MvPolynomial.C (if hk : k.1 < r₁ then D.c ⟨k.1, hk⟩ else 0) *
            (psLinForm (if hk : k.1 < r₁ then D.ℓ ⟨k.1, hk⟩ else dummy)) ^ d =
          ∑ k ∈ S,
            MvPolynomial.C (if hk : k.1 < r₁ then D.c ⟨k.1, hk⟩ else 0) *
              (psLinForm (if hk : k.1 < r₁ then D.ℓ ⟨k.1, hk⟩ else dummy)) ^ d := by
        rw [← Finset.sum_subset hsub]
        intro k _ hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [hk]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (k : Fin r₁) _ => Fin.castLE hle k)
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
        (fun _ _ _ _ hab => Fin.castLE_injective hle hab)
        (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩) ?_
      intro k _
      simp [k.2]
    rw [hsum]
    exact D.hlimit

/-! ## Section 3: Essential Variables (`Lemma 4`) & Derivative-Kernel Factor Inequality -/

/-- The `K`-linear span of the first-order partial derivatives `{∂f/∂x_i | i : Fin n}`. -/
noncomputable def firstDerivSubspace {K : Type} [Field K] {n : Nat}
    (f : MvPolynomial (Fin n) K) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun i : Fin n => MvPolynomial.pderiv i f)

/-- Number of essential variables `N_ess(f) = dim_K span{∂f/∂x_1, ..., ∂f/∂x_n}`. -/
noncomputable def essVars {K : Type} [Field K] {n : Nat}
    (f : MvPolynomial (Fin n) K) : Nat :=
  Module.finrank K (firstDerivSubspace f)

/-- Directional derivative `D_w f = ∑ i, w_i · ∂f/∂x_i` as a `K`-derivation on `MvPolynomial`. -/
noncomputable def dirDeriv {K : Type} [Field K] {n : Nat} (w : Fin n → K) :
    Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  ∑ i : Fin n, w i • MvPolynomial.pderiv i

/-- Explicit expansion of `dirDeriv w f`. -/
theorem dirDeriv_apply {K : Type} [Field K] {n : Nat} (w : Fin n → K)
    (f : MvPolynomial (Fin n) K) :
    dirDeriv w f = ∑ i : Fin n, w i • MvPolynomial.pderiv i f := by
  simp [dirDeriv]

/-- `dirDeriv w (linForm v) = C (∑ i, w i * v i)`. -/
@[simp] theorem dirDeriv_linForm {K : Type} [Field K] {n : Nat}
    (w v : Fin n → K) :
    dirDeriv w (linForm v) = MvPolynomial.C (∑ i : Fin n, w i * v i) := by
  rw [dirDeriv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_linForm, MvPolynomial.smul_eq_C_mul, ← map_mul]

/-- The linear map `w ↦ D_w f` from directions `Fin n → K` to `MvPolynomial (Fin n) K`. -/
noncomputable def dirDerivMap {K : Type} [Field K] {n : Nat}
    (f : MvPolynomial (Fin n) K) :
    (Fin n → K) →ₗ[K] MvPolynomial (Fin n) K where
  toFun w := dirDeriv w f
  map_add' u v := by
    simp only [dirDeriv_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [dirDeriv_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- The range of `dirDerivMap f` equals `firstDerivSubspace f`. -/
theorem range_dirDerivMap {K : Type} [Field K] {n : Nat} (f : MvPolynomial (Fin n) K) :
    LinearMap.range (dirDerivMap f) = firstDerivSubspace f := by
  classical
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    simp only [dirDerivMap, LinearMap.coe_mk, AddHom.coe_mk, dirDeriv_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [firstDerivSubspace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (1 : K), ?_⟩
    simp only [dirDerivMap, LinearMap.coe_mk, AddHom.coe_mk, dirDeriv_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Rank-nullity identity for `essVars`: `essVars f + finrank (ker (dirDerivMap f)) = n`. -/
theorem essVars_add_finrank_ker {K : Type} [Field K] {n : Nat} (f : MvPolynomial (Fin n) K) :
    essVars f + Module.finrank K (LinearMap.ker (dirDerivMap f)) = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (dirDerivMap f)
  rw [range_dirDerivMap, Module.finrank_fin_fun] at hrn
  exact hrn

/-- Always `essVars f ≤ n`. -/
theorem essVars_le_n {K : Type} [Field K] {n : Nat} (f : MvPolynomial (Fin n) K) :
    essVars f ≤ n := by
  have := essVars_add_finrank_ker f
  omega

/-- Shift-homomorphism sending `X i ↦ X i + w_i · T` in `(K[X])[T]`, used to prove the
derivative-kernel factor inequality without UFD machinery. -/
noncomputable def evalShift {K : Type} [Field K] {n : Nat} (w : Fin n → K) :
    MvPolynomial (Fin n) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  MvPolynomial.aeval (fun i =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (w i)) * Polynomial.X)

/-- `Polynomial.derivative` commutes with `evalShift w` and `dirDeriv w`. -/
theorem derivative_evalShift {K : Type} [Field K] {n : Nat} (w : Fin n → K)
    (h : MvPolynomial (Fin n) K) :
    Polynomial.derivative (evalShift w h) = evalShift w (dirDeriv w h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
      have h0 : dirDeriv w (MvPolynomial.C a) = 0 := by
        simp
      rw [h0, map_zero]
      simp [evalShift, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.derivative_mul, hp]
      have hX : evalShift w (MvPolynomial.X i) =
          Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (w i)) * Polynomial.X := by
        simp [evalShift]
      have hdX : Polynomial.derivative (evalShift w (MvPolynomial.X i)) =
          Polynomial.C (MvPolynomial.C (w i)) := by
        rw [hX]
        simp [Polynomial.derivative_mul]
      have hdirX : dirDeriv w (MvPolynomial.X i) = MvPolynomial.C (w i) := by
        classical
        rw [dirDeriv_apply, Finset.sum_eq_single i]
        · simp [MvPolynomial.smul_eq_C_mul]
        · intro j _ hji; simp [MvPolynomial.pderiv_X_of_ne hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hdX, hdirX]
      have hC : evalShift w (MvPolynomial.C (w i)) = Polynomial.C (MvPolynomial.C (w i)) := by
        simp [evalShift]
      rw [hC, mul_comm (evalShift w p) _]
      ring

/-- Evaluating `evalShift w h` at `T = 0` recovers `h`. -/
theorem eval_zero_evalShift {K : Type} [Field K] {n : Nat} (w : Fin n → K)
    (h : MvPolynomial (Fin n) K) :
    (evalShift w h).eval 0 = h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [evalShift]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp]
      simp [evalShift]

/-- `evalShift w (linForm v) = C (linForm v) + C (C (∑ i, w i * v i)) * T`. -/
theorem evalShift_linForm {K : Type} [Field K] {n : Nat} (w v : Fin n → K) :
    evalShift w (linForm v) =
      Polynomial.C (linForm v) + Polynomial.C (MvPolynomial.C (∑ i : Fin n, w i * v i)) * Polynomial.X := by
  unfold linForm
  rw [map_sum, map_sum, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  have hC : evalShift w (MvPolynomial.C (v i)) = Polynomial.C (MvPolynomial.C (v i)) := by
    simp [evalShift]
  have hX : evalShift w (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (w i)) * Polynomial.X := by
    simp [evalShift]
  rw [hC, hX, mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, ← map_mul, mul_comm (v i) (w i)]

/-- **Derivative-Kernel Factor Inclusion (`ker_dirDeriv_pow_mul_subset`):** Over `[CharZero K]`,
if `v ≠ 0`, `1 ≤ a`, and `g ≠ 0`, then every direction `w` killing `(linForm v)^a * g` satisfies
both `∑ i, w i * v i = 0` and `dirDeriv w g = 0`. -/
theorem ker_dirDeriv_pow_mul_subset {K : Type} [Field K] [CharZero K] {n : Nat}
    {v : Fin n → K} (hv : v ≠ 0) {a : Nat} (ha : 1 ≤ a)
    {g : MvPolynomial (Fin n) K} (hg : g ≠ 0) {w : Fin n → K}
    (hw : dirDeriv w ((linForm v) ^ a * g) = 0) :
    (∑ i : Fin n, w i * v i) = 0 ∧ dirDeriv w g = 0 := by
  have hdot : (∑ i : Fin n, w i * v i) = 0 := by
    by_contra hne
    set c : K := ∑ i : Fin n, w i * v i
    let P : Polynomial (MvPolynomial (Fin n) K) := evalShift w ((linForm v) ^ a * g)
    have hPderiv : Polynomial.derivative P = 0 := by
      dsimp only [P]
      rw [derivative_evalShift, hw, map_zero]
    have hPconst : P = Polynomial.C (P.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ m =>
          have hcoeff := congrArg (fun q => q.coeff m) hPderiv
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
          have hnat : ((m : MvPolynomial (Fin n) K) + 1) ≠ 0 := by
            intro hz
            have h0 := congrArg (MvPolynomial.eval (0 : Fin n → K)) hz
            simp only [map_add, map_natCast, map_one, map_zero] at h0
            have hne' : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            exact hne' (by push_cast; exact h0)
          have hzero : P.coeff (m + 1) = 0 := by
            rcases mul_eq_zero.mp hcoeff with h1 | h2
            · exact h1
            · exact absurd h2 hnat
          simp [hzero]
    have hP0 : P.eval 0 = (linForm v) ^ a * g := eval_zero_evalShift w _
    have hPt : P.eval (-(MvPolynomial.C c⁻¹ * linForm v)) = 0 := by
      dsimp only [P]
      rw [map_mul, map_pow, Polynomial.eval_mul, Polynomial.eval_pow, evalShift_linForm]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      have hvanish : linForm v + MvPolynomial.C c * -(MvPolynomial.C c⁻¹ * linForm v) = 0 := by
        rw [mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul, add_neg_cancel]
      rw [hvanish, zero_pow (Nat.pos_iff_ne_zero.mp ha), zero_mul]
    have heq : P.eval 0 = P.eval (-(MvPolynomial.C c⁻¹ * linForm v)) := by
      rw [hPconst]; simp
    rw [hP0, hPt] at heq
    have hlv : (linForm v) ^ a ≠ 0 := pow_ne_zero a (linForm_ne_zero_iff.mpr hv)
    exact (mul_ne_zero hlv hg) heq
  refine ⟨hdot, ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, dirDeriv_linForm, hdot, map_zero] at hw
  simp only [smul_eq_mul, mul_zero, smul_zero, add_zero] at hw
  have hlv : (linForm v) ^ a ≠ 0 := pow_ne_zero a (linForm_ne_zero_iff.mpr hv)
  rcases mul_eq_zero.mp hw with h1 | h2
  · exact absurd h1 hlv
  · exact h2

/-- **Factor Essential-Variable Inequality (`essVars_le_essVars_pow_mul`):** Over `[CharZero K]`,
for `v ≠ 0` and `1 ≤ a`, `essVars g ≤ essVars ((linForm v)^a * g)`. -/
theorem essVars_le_essVars_pow_mul {K : Type} [Field K] [CharZero K] {n : Nat}
    {v : Fin n → K} (hv : v ≠ 0) {a : Nat} (ha : 1 ≤ a) (g : MvPolynomial (Fin n) K) :
    essVars g ≤ essVars ((linForm v) ^ a * g) := by
  by_cases hg : g = 0
  · subst hg
    have h0 : essVars (0 : MvPolynomial (Fin n) K) = 0 := by
      have hbot : firstDerivSubspace (0 : MvPolynomial (Fin n) K) = ⊥ := by
        rw [firstDerivSubspace, Submodule.eq_bot_iff]
        intro x hx
        refine Submodule.span_induction (fun y hy => ?_) rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
          (fun _ _ _ ha => by simp [ha]) hx
        rcases hy with ⟨i, rfl⟩
        simp
      rw [essVars, hbot, finrank_bot]
    rw [h0]; exact Nat.zero_le _
  · have hker : LinearMap.ker (dirDerivMap ((linForm v) ^ a * g)) ≤
        LinearMap.ker (dirDerivMap g) := by
      intro w hw
      exact (ker_dirDeriv_pow_mul_subset hv ha hg hw).2
    have hfin := Submodule.finrank_mono hker
    have hr1 := essVars_add_finrank_ker g
    have hr2 := essVars_add_finrank_ker ((linForm v) ^ a * g)
    omega

/-- Chain rule for `pderiv` under `linSubst A`:
`pderiv j (linSubst A f) = ∑ i, C (A i j) * linSubst A (pderiv i f)`. -/
theorem pderiv_linSubst {R : Type} [CommSemiring R] {n m : Nat}
    (A : Fin n → Fin m → R) (j : Fin m) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (linSubst A f) =
      ∑ i : Fin n, MvPolynomial.C (A i j) * linSubst A (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp [linSubst]
  | add p q hp hq =>
      simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
      classical
      rw [map_mul, Derivation.leibniz, hp]
      have hXk : linSubst A (MvPolynomial.X k) = linForm (A k) := by simp [linSubst]
      rw [hXk, pderiv_linForm]
      simp only [smul_eq_mul]
      have hterm : ∑ i : Fin n, MvPolynomial.C (A i j) *
          linSubst A (MvPolynomial.pderiv i (p * MvPolynomial.X k)) =
        (∑ i : Fin n, MvPolynomial.C (A i j) * linSubst A (MvPolynomial.pderiv i p) *
            linForm (A k)) +
        MvPolynomial.C (A k j) * linSubst A p := by
        have hstep : ∀ i : Fin n, MvPolynomial.C (A i j) *
            linSubst A (MvPolynomial.pderiv i (p * MvPolynomial.X k)) =
          MvPolynomial.C (A i j) * linSubst A (MvPolynomial.pderiv i p) * linForm (A k) +
          (if i = k then MvPolynomial.C (A k j) * linSubst A p else 0) := by
          intro i
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hXk]
          by_cases hik : i = k
          · subst hik
            simp only [MvPolynomial.pderiv_X_self, map_one, mul_one, ↓reduceIte]
            ring
          · simp [hik, MvPolynomial.pderiv_X_of_ne (Ne.symm hik), mul_assoc, mul_comm (linForm (A k))]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib]
        simp [Finset.mem_univ]
      rw [hterm, ← Finset.sum_mul]
      ring

/-- Over `[CharZero K]`, if `pderiv i h = 0` then `X i` does not appear in any monomial of `h`. -/
theorem coeff_eq_zero_of_pderiv_eq_zero {K : Type} [Field K] [CharZero K] {n : Nat}
    {h : MvPolynomial (Fin n) K} {i : Fin n} (hi : MvPolynomial.pderiv i h = 0)
    {μ : Fin n →₀ Nat} (hμ : μ i ≠ 0) :
    h.coeff μ = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hμ
  let ν : Fin n →₀ Nat := μ - Finsupp.single i 1
  have hν : ν + Finsupp.single i 1 = μ := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [ν, hk]
    · simp [ν, hj]
  have hνi : ν i = k := by
    have := congrArg (fun f => f i) hν
    simp [hk] at this
    exact this
  have h0 := congrArg (fun p => p.coeff ν) hi
  rw [MvPolynomial.coeff_pderiv, hν, hνi] at h0
  simp at h0
  have hnat : ((k : K) + 1) ≠ 0 := by
    have hne' : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    exact_mod_cast hne'
  rcases h0 with hc | hn
  · exact hc
  · exact absurd hn hnat

/-- Composition law for linear substitutions: `linSubst B (linSubst A f) = linSubst (A * B) f`. -/
theorem linSubst_comp {R : Type} [CommSemiring R] {n m k : Nat}
    (A : Fin n → Fin m → R) (B : Fin m → Fin k → R) (f : MvPolynomial (Fin n) R) :
    linSubst B (linSubst A f) = linSubst (fun i t => ∑ j : Fin m, A i j * B j t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      have h1 : linSubst A (MvPolynomial.X i) = linForm (A i) := by simp [linSubst]
      have h2 : linSubst (fun i t => ∑ j : Fin m, A i j * B j t) (MvPolynomial.X i) =
          linForm (fun t => ∑ j : Fin m, A i j * B j t) := by simp [linSubst]
      rw [h1, h2, linSubst_linForm]

/-- Identity linear substitution acts as the identity on polynomials. -/
theorem linSubst_one {R : Type} [CommSemiring R] {n : Nat}
    (f : MvPolynomial (Fin n) R) :
    linSubst (1 : Matrix (Fin n) (Fin n) R) f = f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, hp]
      congr 1
      have h1 : linSubst (1 : Matrix (Fin n) (Fin n) R) (MvPolynomial.X i) =
          linForm (fun j => (1 : Matrix (Fin n) (Fin n) R) i j) := by simp [linSubst]
      rw [h1]
      have hrow : (fun j : Fin n => (1 : Matrix (Fin n) (Fin n) R) i j) = Pi.single i (1 : R) := by
        funext j
        simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hrow, linForm_single_one]

/-- Renaming variables preserves homogeneity of every degree `d`. -/
theorem rename_isHomogeneous {R : Type} [CommSemiring R] {r m d : Nat}
    (φ : Fin r → Fin m) {g : MvPolynomial (Fin r) R} (hg : g.IsHomogeneous d) :
    (MvPolynomial.rename φ g).IsHomogeneous d := by
  classical
  rw [MvPolynomial.as_sum g, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ν hν => ?_
  rw [MvPolynomial.rename_monomial]
  apply MvPolynomial.isHomogeneous_monomial
  change (Finsupp.mapDomain φ ν).sum (fun _ k => k) = d
  rw [Finsupp.sum_mapDomain_index (by intro _; rfl) (by intro _ _ _; rfl)]
  have hmem := hg (MvPolynomial.mem_support_iff.mp hν)
  have hw : Finsupp.weight (1 : Fin r → Nat) ν = ν.sum (fun _ k => k) := by
    change Finsupp.linearCombination ℕ (1 : Fin r → ℕ) ν = ν.sum (fun _ k => k)
    rw [Finsupp.linearCombination_apply]
    simp [Finsupp.sum]
  exact hw.symm.trans hmem

/-- Auxiliary basis lemma: constructs an invertible `n × n` linear coordinate change `M, N`
(`∑ j, M i j * N j t = δ_{i,t}`) and partition `eFin : (Fin (essVars f) ⊕ Fin (n - essVars f)) ≃ Fin n`
such that all partial derivatives of `linSubst M f` along the `Sum.inr` coordinates vanish. -/
theorem exists_essVars_basis_matrix {K : Type} [Field K] {n : Nat}
    (f : MvPolynomial (Fin n) K) :
    ∃ (M N : Fin n → Fin n → K)
      (eFin : (Fin (essVars f) ⊕ Fin (n - essVars f)) ≃ Fin n),
      (∀ i t : Fin n, (∑ j : Fin n, M i j * N j t) = (1 : Matrix (Fin n) (Fin n) K) i t) ∧
      ∀ k : Fin (n - essVars f), MvPolynomial.pderiv (eFin (Sum.inr k)) (linSubst M f) = 0 := by
  classical
  set U : Submodule K (Fin n → K) := LinearMap.ker (dirDerivMap f)
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  set r : Nat := essVars f
  have hrn : r + Module.finrank K U = n := essVars_add_finrank_ker f
  have hr_eq : Module.finrank K W = r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUW
    rw [Module.finrank_fin_fun] at hsum
    omega
  have hu_eq : Module.finrank K U = n - r := by omega
  let bW : Module.Basis (Fin r) K W := (Module.finBasis K W).reindex (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fin, hr_eq]))
  let bU : Module.Basis (Fin (n - r)) K U := (Module.finBasis K U).reindex (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fin, hu_eq]))
  let bSum : Module.Basis (Fin r ⊕ Fin (n - r)) K (Fin n → K) :=
    (bW.prod bU).map (Submodule.prodEquivOfIsCompl W U hUW.symm)
  have hcard : r + (n - r) = n := Nat.add_sub_cancel' (essVars_le_n f)
  let eFin : (Fin r ⊕ Fin (n - r)) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hcard)
  let b : Module.Basis (Fin n) K (Fin n → K) := bSum.reindex eFin
  let M : Matrix (Fin n) (Fin n) K := fun i j => b j i
  have hM_det : IsUnit M.det := by
    have hli : LinearIndependent K (Matrix.row M.transpose) := b.linearIndependent
    rw [← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.linearIndependent_rows_iff_isUnit (A := M.transpose)).mp hli
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
  refine ⟨fun i j => M i j, fun i j => M⁻¹ i j, eFin, fun i t => ?_, fun k => ?_⟩
  · rw [← Matrix.mul_apply, hMN]
  · rw [pderiv_linSubst]
    have hbk : b (eFin (Sum.inr k)) ∈ U := by
      have hval : b (eFin (Sum.inr k)) = ((bU k : U) : Fin n → K) := by
        simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bSum,
          Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr,
          Submodule.prodEquivOfIsCompl]
        change (W.subtype.coprod U.subtype) (0, bU k) = ↑(bU k)
        simp
      rw [hval]
      exact (bU k).2
    have hdir0 : dirDeriv (b (eFin (Sum.inr k))) f = 0 := hbk
    have hlin0 : linSubst (fun i j => M i j) (dirDeriv (b (eFin (Sum.inr k))) f) = 0 := by
      rw [hdir0, map_zero]
    rw [dirDeriv_apply, map_sum] at hlin0
    refine Eq.trans ?_ hlin0
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul]
    simp [linSubst, M]

/-- Auxiliary projection lemma: if a polynomial `h ∈ K[x_1, ..., x_n]` has vanishing partial
derivatives along `eFin (Sum.inr k)` over `[CharZero K]`, then `h` is the variable-renaming of
a polynomial `g ∈ K[y_1, ..., y_r]` along `fun t => eFin (Sum.inl t)`, preserving homogeneity. -/
theorem exists_rename_of_pderiv_inr_zero {K : Type} [Field K] [CharZero K] {n r s d : Nat}
    (eFin : (Fin r ⊕ Fin s) ≃ Fin n) {h : MvPolynomial (Fin n) K}
    (hhom : h.IsHomogeneous d)
    (hpderiv : ∀ k : Fin s, MvPolynomial.pderiv (eFin (Sum.inr k)) h = 0) :
    ∃ g : MvPolynomial (Fin r) K,
      g.IsHomogeneous d ∧ MvPolynomial.rename (fun t => eFin (Sum.inl t)) g = h := by
  classical
  let embR : Fin r → Fin n := fun t => eFin (Sum.inl t)
  have hembR_inj : Function.Injective embR := eFin.injective.comp Sum.inl_injective
  let proj : Fin n → MvPolynomial (Fin r) K := fun j =>
    match eFin.symm j with
    | Sum.inl t => MvPolynomial.X t
    | Sum.inr _ => 0
  let g : MvPolynomial (Fin r) K := MvPolynomial.aeval proj h
  have hrename_g : MvPolynomial.rename embR g = h := by
    have h1 : MvPolynomial.rename embR (MvPolynomial.aeval proj h) =
        MvPolynomial.aeval (fun j => MvPolynomial.rename embR (proj j)) h := by
      have hcomp : (MvPolynomial.rename embR).comp (MvPolynomial.aeval proj) =
          MvPolynomial.aeval (fun j => MvPolynomial.rename embR (proj j)) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp
      exact AlgHom.congr_fun hcomp h
    rw [show g = MvPolynomial.aeval proj h from rfl, h1]
    conv_lhs => rw [MvPolynomial.as_sum h, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum h]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    cases hsym : eFin.symm j with
    | inl t =>
        simp only [proj, hsym, MvPolynomial.rename_X, embR]
        have : eFin (Sum.inl t) = j := by rw [← hsym, Equiv.apply_symm_apply]
        rw [this]
    | inr k =>
        have hj_eq : j = eFin (Sum.inr k) := by rw [← hsym, Equiv.apply_symm_apply]
        have hμj : μ j ≠ 0 := Finsupp.mem_support_iff.mp hj
        have hc0 := coeff_eq_zero_of_pderiv_eq_zero (hj_eq ▸ hpderiv k) hμj
        exact absurd hc0 (MvPolynomial.mem_support_iff.mp hμ)
  have hg_hom : g.IsHomogeneous d := by
    intro μ hμ
    have hcoeff : (MvPolynomial.rename embR g).coeff (Finsupp.mapDomain embR μ) = g.coeff μ :=
      MvPolynomial.coeff_rename_mapDomain embR hembR_inj g μ
    rw [hrename_g] at hcoeff
    have hne : h.coeff (Finsupp.mapDomain embR μ) ≠ 0 := by
      rw [hcoeff]; exact hμ
    have hw := hhom hne
    have hmap : Finsupp.weight (1 : Fin n → Nat) (Finsupp.mapDomain embR μ) =
        Finsupp.weight (1 : Fin r → Nat) μ := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) (Finsupp.mapDomain embR μ) =
        Finsupp.linearCombination ℕ (1 : Fin r → ℕ) μ
      rw [Finsupp.linearCombination_mapDomain]; rfl
    exact hmap.symm.trans hw
  exact ⟨g, hg_hom, hrename_g⟩

/-- **Essential-Variables Coordinate Reduction (`exists_linSubst_of_essVars_le`):** Over
`[CharZero K]`, every homogeneous degree-`d` polynomial `f ∈ K[x_1, ..., x_n]_d` with
`essVars f ≤ m` arises via a homogeneous linear substitution `linSubst A` from a homogeneous
degree-`d` polynomial `f' ∈ K[y_1, ..., y_m]_d`. -/
theorem exists_linSubst_of_essVars_le {K : Type} [Field K] [CharZero K] {n m d : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) (hess : essVars f ≤ m) :
    ∃ (A : Fin m → Fin n → K) (f' : MvPolynomial (Fin m) K),
      f'.IsHomogeneous d ∧ linSubst A f' = f := by
  classical
  obtain ⟨M, N, eFin, hMN, hpderiv_U⟩ := exists_essVars_basis_matrix f
  have hhom : (linSubst M f).IsHomogeneous d := linSubst_isHomogeneous M hf
  obtain ⟨g, hg_hom, hrename_g⟩ := exists_rename_of_pderiv_inr_zero eFin hhom hpderiv_U
  have hNh : linSubst N (linSubst M f) = f := by
    rw [linSubst_comp]
    have hprod : (fun i t => ∑ j : Fin n, M i j * N j t) =
        (fun i t => (1 : Matrix (Fin n) (Fin n) K) i t) := by
      funext i t
      exact hMN i t
    rw [hprod]
    exact linSubst_one f
  let embR : Fin (essVars f) → Fin n := fun t => eFin (Sum.inl t)
  let f' : MvPolynomial (Fin m) K := MvPolynomial.rename (Fin.castLE hess) g
  have hf'_hom : f'.IsHomogeneous d := rename_isHomogeneous (Fin.castLE hess) hg_hom
  let A : Fin m → Fin n → K := fun s j =>
    if hs : s.1 < essVars f then N (embR ⟨s.1, hs⟩) j else 0
  refine ⟨A, f', hf'_hom, ?_⟩
  rw [← hNh, ← hrename_g]
  change MvPolynomial.aeval (fun s => linForm (A s)) (MvPolynomial.rename (Fin.castLE hess) g) =
    MvPolynomial.aeval (fun j => linForm (N j)) (MvPolynomial.rename embR g)
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  have hfn : ((fun s => linForm (A s)) ∘ Fin.castLE hess) = ((fun j => linForm (N j)) ∘ embR) := by
    funext t
    simp [A, t.2]
  rw [hfn]

/-- Auxiliary linear-algebra lemma: if `m` polynomials in `MvPolynomial (Fin n) K` are linearly
independent over `K`, there exist `m` monomials forming a nonsingular `m × m` coefficient matrix. -/
theorem exists_nonsingular_coeff_matrix_of_linearIndependent {K : Type} [Field K] {n m : Nat}
    {p : Fin m → MvPolynomial (Fin n) K} (hli : LinearIndependent K p) :
    ∃ μ : Fin m → (Fin n →₀ Nat),
      (Matrix.of (fun i j => (p i).coeff (μ j))).det ≠ 0 := by
  classical
  let S : Finset (Fin n →₀ Nat) := Finset.univ.biUnion (fun i => (p i).support)
  let M : Matrix (Fin m) S K := fun i μ => (p i).coeff μ.1
  -- The rows of `M` are linearly independent because `p i` is supported inside `S`.
  have hrows : LinearIndependent K (fun i : Fin m => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli c
    ext ν
    rw [MvPolynomial.coeff_sum]
    have hz : (0 : MvPolynomial (Fin n) K).coeff ν = 0 := by simp
    rw [hz]
    by_cases hν : ν ∈ S
    · have := congrFun hc ⟨ν, hν⟩
      simpa [M, MvPolynomial.coeff_smul, smul_eq_mul] using this
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ν ∉ (p i).support := fun hi => hν (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
      rw [MvPolynomial.coeff_smul, MvPolynomial.notMem_support_iff.mp hnot, smul_zero]
  have hcol_finrank : Module.finrank K (Submodule.span K (Set.range fun μ : S => fun i => M i μ)) = m := by
    have hr := Matrix.rank_eq_finrank_span_cols M
    have hrow := Matrix.rank_eq_finrank_span_row M
    have hspan_rows : Module.finrank K (Submodule.span K (Set.range fun i : Fin m => M i)) = m := by
      rw [finrank_span_eq_card hrows, Fintype.card_fin]
    have heq : Matrix.rank M = m := hrow.trans hspan_rows
    exact hr.symm.trans heq
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range fun μ : S => fun i => M i μ)
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  let sFin : Finset (Fin m → K) := hfin_s.toFinset
  have hli_sFin : LinearIndependent K (fun x : sFin => (x : Fin m → K)) := by
    let emb : sFin → s := fun x => ⟨x.1, (Set.Finite.mem_toFinset hfin_s).mp x.2⟩
    have hemb : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (Subtype.val : s → _) h)
    exact hs_li.comp emb hemb
  have hs_card : sFin.card = m := by
    have hsp : Module.finrank K (Submodule.span K (s : Set (Fin m → K))) = m := by
      rw [hs_span, hcol_finrank]
    have hcard_eq : Module.finrank K (Submodule.span K (s : Set (Fin m → K))) = sFin.card := by
      have : (s : Set (Fin m → K)) = Set.range (fun x : sFin => (x : Fin m → K)) := by
        ext y; simp [sFin]
      rw [this, finrank_span_eq_card hli_sFin, Fintype.card_coe]
    omega
  let eS : Fin m ≃ sFin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs_card])).symm
  have hcol_pick : ∀ j : Fin m, ∃ μ : S, (fun i => M i μ) = (eS j).1 := by
    intro j
    have hmem : (eS j).1 ∈ s := (Set.Finite.mem_toFinset hfin_s).mp (eS j).2
    exact hs_sub hmem
  choose μS hμS using hcol_pick
  refine ⟨fun j => (μS j).1, ?_⟩
  let A : Matrix (Fin m) (Fin m) K := Matrix.of (fun i j => (p i).coeff (μS j).1)
  have hAt_li : LinearIndependent K (Matrix.row A.transpose) := by
    have heq : Matrix.row A.transpose = fun j => (eS j).1 := by
      funext j i
      change M i (μS j) = (eS j).1 i
      exact congrFun (hμS j) i
    rw [heq]
    exact hli_sFin.comp eS eS.injective
  have hunit : IsUnit A.transpose.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.linearIndependent_rows_iff_isUnit (A := A.transpose)).mp hAt_li
  rw [Matrix.det_transpose] at hunit
  exact hunit.ne_zero

/-- Auxiliary determinant vanishing lemma: an `(r + 1) × (r + 1)` matrix factoring through an `r`-column
matrix `U * V` has determinant `0`. -/
theorem det_mul_eq_zero_of_lt {R : Type} [CommRing R] {r : Nat}
    (U : Matrix (Fin (r + 1)) (Fin r) R) (V : Matrix (Fin r) (Fin (r + 1)) R) :
    (U * V).det = 0 := by
  classical
  let U' : Matrix (Fin (r + 1)) (Fin (r + 1)) R := fun i j =>
    if hj : j.1 < r then U i ⟨j.1, hj⟩ else 0
  let V' : Matrix (Fin (r + 1)) (Fin (r + 1)) R := fun i j =>
    if hi : i.1 < r then V ⟨i.1, hi⟩ j else 0
  have hmul : U * V = U' * V' := by
    ext i j
    change ∑ k : Fin r, U i k * V k j = ∑ k : Fin (r + 1), U' i k * V' k j
    rw [Fin.sum_univ_castSucc]
    simp [U', V', Fin.is_lt]
  rw [hmul, Matrix.det_mul]
  have hdet0 : U'.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last r)
    intro i
    simp [U']
  rw [hdet0, zero_mul]

/-- **Order-`k` Partial Derivative Space Border-Rank Bound (`pdDimEq_le_of_borderRank`):**
For every `k ≤ d`, if `f` has a weighted `r`-summand Laurent-series border decomposition of degree
`d`, then `pdDimEq K k f ≤ r` (proved purely algebraically via `(r + 1) × (r + 1)` minors). -/
theorem pdDimEq_le_of_borderRank {K : Type} [Field K] {n d r k : Nat}
    {f : MvPolynomial (Fin n) K} (h : HasWeightedBorderRankLe K n d f r) :
    pdDimEq K k f ≤ r := by
  classical
  rcases h with ⟨D⟩
  let F : MvPolynomial (Fin n) (LaurentSeries K) :=
    ∑ t : Fin r, MvPolynomial.C (D.c t) * (psLinForm (D.ℓ t)) ^ d
  have htuple_limit : ∀ (m : Nat) (idx : Fin m → Fin n)
      (p : MvPolynomial (Fin n) (LaurentSeries K)) (q : MvPolynomial (Fin n) K),
      HasLaurentLimit p q → HasLaurentLimit (tuplePDeriv idx p) (tuplePDeriv idx q) := by
    intro m
    induction m with
    | zero => intro idx p q hpq; simpa [tuplePDeriv] using hpq
    | succ m' ih =>
        intro idx p q hpq
        simp only [tuplePDeriv]
        exact hasLaurentLimit_pderiv (idx 0) (ih (fun j => idx j.succ) p q hpq)
  have htuple_pow : ∀ (m : Nat) (idx : Fin m → Fin n) (ℓ : Fin n → PowerSeries K) (e : Nat),
      ∃ a : LaurentSeries K,
        tuplePDeriv idx ((psLinForm ℓ) ^ e) = MvPolynomial.C a * (psLinForm ℓ) ^ (e - m) := by
    intro m
    induction m with
    | zero => intro idx ℓ e; exact ⟨1, by simp [tuplePDeriv]⟩
    | succ m' ih =>
        intro idx ℓ e
        simp only [tuplePDeriv]
        obtain ⟨a, ha⟩ := ih (fun j => idx j.succ) ℓ e
        rw [ha, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
        cases hsub : e - m' with
        | zero =>
            refine ⟨0, ?_⟩
            have hsub2 : e - (m' + 1) = 0 := by omega
            rw [pow_zero, Derivation.map_one_eq_zero, mul_zero, map_zero, zero_mul]
        | succ e' =>
            rw [psLinForm, pderiv_linForm_pow, ← mul_assoc, ← map_mul]
            refine ⟨a * (((e' + 1 : ℕ) : LaurentSeries K) *
              HahnSeries.ofPowerSeries ℤ K (ℓ (idx 0))), ?_⟩
            have hsub2 : e - (m' + 1) = e' := by omega
            rw [Nat.add_sub_cancel, hsub2]
  have htuple_add : ∀ (m : Nat) (idx : Fin m → Fin n)
      (g : Fin r → MvPolynomial (Fin n) (LaurentSeries K)),
      tuplePDeriv idx (∑ t : Fin r, g t) = ∑ t : Fin r, tuplePDeriv idx (g t) := by
    intro m
    induction m with
    | zero => intro _ _; simp [tuplePDeriv]
    | succ m' ih =>
        intro idx g
        simp only [tuplePDeriv]
        rw [ih (fun j => idx j.succ) g, map_sum]
  have htuple_cmul : ∀ (m : Nat) (idx : Fin m → Fin n) (s : LaurentSeries K)
      (p : MvPolynomial (Fin n) (LaurentSeries K)),
      tuplePDeriv idx (MvPolynomial.C s * p) = MvPolynomial.C s * tuplePDeriv idx p := by
    intro m
    induction m with
    | zero => intro _ _ _; simp [tuplePDeriv]
    | succ m' ih =>
        intro idx s p
        simp only [tuplePDeriv]
        rw [ih (fun j => idx j.succ) s p, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero,
          add_zero, smul_eq_mul]
  have htuple_F : ∀ idx : Fin k → Fin n,
      ∃ a : Fin r → LaurentSeries K,
        tuplePDeriv idx F = ∑ t : Fin r, MvPolynomial.C (a t) * (psLinForm (D.ℓ t)) ^ (d - k) := by
    intro idx
    have hper : ∀ t : Fin r, ∃ a : LaurentSeries K,
        tuplePDeriv idx (MvPolynomial.C (D.c t) * (psLinForm (D.ℓ t)) ^ d) =
          MvPolynomial.C a * (psLinForm (D.ℓ t)) ^ (d - k) := by
      intro t
      rw [htuple_cmul]
      obtain ⟨a, ha⟩ := htuple_pow k idx (D.ℓ t) d
      exact ⟨D.c t * a, by rw [ha, ← mul_assoc, ← map_mul]⟩
    choose a ha using hper
    refine ⟨a, ?_⟩
    dsimp only [F]
    rw [htuple_add]
    exact Finset.sum_congr rfl fun t _ => ha t
  by_contra hgt
  have hge : r + 1 ≤ pdDimEq K k f := by omega
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K
    (Set.range fun idx : Fin k → Fin n => tuplePDeriv idx f)
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  let sFin : Finset (MvPolynomial (Fin n) K) := hfin_s.toFinset
  have hli_sFin : LinearIndependent K (fun x : sFin => (x : MvPolynomial (Fin n) K)) := by
    let emb : sFin → s := fun x => ⟨x.1, (Set.Finite.mem_toFinset hfin_s).mp x.2⟩
    have hemb : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (Subtype.val : s → _) h)
    exact hs_li.comp emb hemb
  have hs_card : sFin.card = pdDimEq K k f := by
    have hsp : Module.finrank K (Submodule.span K (s : Set (MvPolynomial (Fin n) K))) =
        pdDimEq K k f := by
      rw [hs_span]; rfl
    have hcard_eq : Module.finrank K (Submodule.span K (s : Set (MvPolynomial (Fin n) K))) =
        sFin.card := by
      have : (s : Set (MvPolynomial (Fin n) K)) =
          Set.range (fun x : sFin => (x : MvPolynomial (Fin n) K)) := by
        ext y; simp [sFin]
      rw [this, finrank_span_eq_card hli_sFin, Fintype.card_coe]
    omega
  let eS : Fin (pdDimEq K k f) ≃ sFin :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs_card])).symm
  let pick : Fin (r + 1) → sFin := fun a => eS (Fin.castLE hge a)
  have hpick_inj : Function.Injective pick := eS.injective.comp (Fin.castLE_injective hge)
  have hidx_ex : ∀ a : Fin (r + 1), ∃ idx : Fin k → Fin n, tuplePDeriv idx f = (pick a).1 := by
    intro a
    exact hs_sub ((Set.Finite.mem_toFinset hfin_s).mp (pick a).2)
  choose idx hidx using hidx_ex
  have hli_pick : LinearIndependent K (fun a : Fin (r + 1) => tuplePDeriv (idx a) f) := by
    have heq : (fun a : Fin (r + 1) => tuplePDeriv (idx a) f) = fun a => (pick a).1 :=
      funext hidx
    rw [heq]
    exact hli_sFin.comp pick hpick_inj
  obtain ⟨μ, hdet_ne⟩ := exists_nonsingular_coeff_matrix_of_linearIndependent hli_pick
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) (LaurentSeries K) :=
    fun a b => (tuplePDeriv (idx a) F).coeff (μ b)
  have hM_reg : ∀ a b, IsRegularLaurent (M a b) :=
    fun a b => (htuple_limit k (idx a) F f D.hlimit (μ b)).1
  have hM_c0 : (M.map fun s => s.coeff 0) = Matrix.of (fun a b => (tuplePDeriv (idx a) f).coeff (μ b)) := by
    ext a b
    exact (htuple_limit k (idx a) F f D.hlimit (μ b)).2
  have hdet_c0 : M.det.coeff 0 = (Matrix.of (fun a b => (tuplePDeriv (idx a) f).coeff (μ b))).det := by
    rw [(coeff_zero_det_of_isRegular M hM_reg).2, hM_c0]
  choose U hU using fun a : Fin (r + 1) => htuple_F (idx a)
  let V : Matrix (Fin r) (Fin (r + 1)) (LaurentSeries K) :=
    fun t b => ((psLinForm (D.ℓ t)) ^ (d - k)).coeff (μ b)
  have hM_fac : M = Matrix.of U * V := by
    apply Matrix.ext
    intro a b
    change (tuplePDeriv (idx a) F).coeff (μ b) = ∑ t : Fin r, U a t * V t b
    rw [hU a, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.coeff_C_mul]
  have hdet_zero : M.det = 0 := by
    rw [hM_fac]
    exact det_mul_eq_zero_of_lt (Matrix.of U) V
  rw [hdet_zero] at hdet_c0
  exact hdet_ne (by simpa using hdet_c0.symm)

/-- `firstDerivSubspace f = pdSpaceEq K 1 f`. -/
theorem firstDerivSubspace_eq_pdSpaceEq_one {K : Type} [Field K] {n : Nat}
    (f : MvPolynomial (Fin n) K) :
    firstDerivSubspace f = pdSpaceEq K 1 f := by
  unfold firstDerivSubspace pdSpaceEq
  congr 1
  ext p
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun _ => i, by simp [tuplePDeriv]⟩
  · rintro ⟨idx, rfl⟩
    exact ⟨idx 0, by simp [tuplePDeriv]⟩

/-- `essVars f = pdDimEq K 1 f`. -/
theorem essVars_eq_pdDimEq_one {K : Type} [Field K] {n : Nat} (f : MvPolynomial (Fin n) K) :
    essVars f = pdDimEq K 1 f := by
  unfold essVars pdDimEq
  rw [firstDerivSubspace_eq_pdSpaceEq_one]

/-- **DGIJL Lemma 4 (`dgijl_lemma4_essVars_le_borderRank`):** Every polynomial `f` with a weighted
`r`-summand formal Laurent-series border Waring decomposition has at most `r` essential variables:
`essVars f ≤ r`. -/
theorem dgijl_lemma4_essVars_le_borderRank {K : Type} [Field K] {n d r : Nat}
    {f : MvPolynomial (Fin n) K} (h : HasWeightedBorderRankLe K n d f r) :
    essVars f ≤ r := by
  rw [essVars_eq_pdDimEq_one]
  exact pdDimEq_le_of_borderRank h

/-! ## Section 4: Local Border Standardization (`Lemma 6`) & Euler Factoring (`Lemma 7`) -/

/-- A `WeightedBorderDecomp` is **local** based at `[v]` (`Definition 5`) when `v ≠ 0` and every
summand's `ε = 0` linear form `ℓ_k(0)` is a nonzero scalar multiple of `v`. -/
def IsLocalBorderDecomp {K : Type} [Field K] {n d r : Nat} {f : MvPolynomial (Fin n) K}
    (D : WeightedBorderDecomp K n d f r) (v : Fin n → K) : Prop :=
  v ≠ 0 ∧ ∀ k : Fin r, LinearProportional (limitVec (D.ℓ k)) v

/-- A local border decomposition is **standard** (`Definition 5`) when its first summand (for `r > 0`)
is constant in `ε`, equal to `γ • v` for some nonzero `γ ∈ K`. -/
def IsStandardLocalDecomp {K : Type} [Field K] {n d r : Nat} {f : MvPolynomial (Fin n) K}
    (D : WeightedBorderDecomp K n d f r) (v : Fin n → K) : Prop :=
  IsLocalBorderDecomp D v ∧
    ∀ hr : 0 < r, ∃ γ : K, γ ≠ 0 ∧ D.ℓ ⟨0, hr⟩ = fun i => PowerSeries.C (γ * v i)

/-- **Witness Refuting the STACS '24 / `arXiv:2401.07631v1` Lemma 6 Index Typo (`n = 3`):**
Replacing `α_i / α_1` by the printed `α_n / α_1` leaves a nonzero `-ε x_2` residual on
`ℓ_1 = x_1 + ε x_2 + 0 · x_3`. -/
theorem lemma6_index_typo_fails_n3 {K : Type} [Field K] :
    let α : Fin 3 → PowerSeries K := ![1, PowerSeries.X, 0]
    let x1HatTypo : MvPolynomial (Fin 3) (PowerSeries K) :=
      MvPolynomial.X 0 - ∑ i ∈ Finset.univ.erase (0 : Fin 3),
        MvPolynomial.C (α 2) * MvPolynomial.X i
    let x1HatFixed : MvPolynomial (Fin 3) (PowerSeries K) :=
      MvPolynomial.X 0 - ∑ i ∈ Finset.univ.erase (0 : Fin 3),
        MvPolynomial.C (α i) * MvPolynomial.X i
    let subTypo := MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then x1HatTypo else MvPolynomial.X i)
    let subFixed := MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then x1HatFixed else MvPolynomial.X i)
    subTypo (linForm α) ≠ MvPolynomial.X 0 ∧ subFixed (linForm α) = MvPolynomial.X 0 := by
  intro α x1HatTypo x1HatFixed subTypo subFixed
  have hlin : linForm α = MvPolynomial.X 0 + MvPolynomial.C PowerSeries.X * MvPolynomial.X 1 := by
    simp [linForm, Fin.sum_univ_three, α]
  have hT : x1HatTypo = MvPolynomial.X 0 := by
    have her : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    simp [x1HatTypo, her, α]
  have hF : x1HatFixed = MvPolynomial.X 0 - MvPolynomial.C PowerSeries.X * MvPolynomial.X 1 := by
    have her : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    simp [x1HatFixed, her, α]
  constructor
  · have hval : subTypo (linForm α) =
        MvPolynomial.X 0 + MvPolynomial.C PowerSeries.X * MvPolynomial.X 1 := by
      simp [subTypo, hlin, hT]
    rw [hval]
    intro heq
    have hc := congrArg (fun p => (p.coeff (Finsupp.single (1 : Fin 3) 1)).coeff 1) heq
    have h01 : (Finsupp.single (0 : Fin 3) 1) ≠ (Finsupp.single (1 : Fin 3) 1) := by
      intro h; have := congrArg (fun f => f 0) h; simp at this
    simp [MvPolynomial.coeff_X, h01, PowerSeries.coeff_X] at hc
  · simp [subFixed, hlin, hF]

/-- Helper for Lemma 6 in pivoted coordinates where the base vector is `Pi.single i₀ 1` (`[x_{i₀}]`). -/
theorem dgijl_lemma6_standard_coord {K : Type} [Field K] {n d r : Nat}
    {f : MvPolynomial (Fin n) K} (i₀ : Fin n)
    (D : WeightedBorderDecomp K n d f r)
    (hloc : IsLocalBorderDecomp D (Pi.single i₀ (1 : K))) :
    ∃ D' : WeightedBorderDecomp K n d f r,
      IsStandardLocalDecomp D' (Pi.single i₀ (1 : K)) := by
  classical
  by_cases hr : 0 < r
  · let k₀ : Fin r := ⟨0, hr⟩
    obtain ⟨γ₀, hγ₀, hprop₀⟩ := hloc.2 k₀
    let α : Fin n → PowerSeries K := D.ℓ k₀
    have hα_c0 : PowerSeries.constantCoeff (α i₀) = γ₀ := by
      have := congrFun hprop₀ i₀
      simpa [limitVec, α] using this
    have hα_other : ∀ i : Fin n, i ≠ i₀ → PowerSeries.constantCoeff (α i) = 0 := by
      intro i hi
      have := congrFun hprop₀ i
      simpa [limitVec, α, Pi.single_eq_of_ne hi] using this
    have hunit : IsUnit (α i₀) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hα_c0]; exact isUnit_iff_ne_zero.mpr hγ₀)
    let invα : PowerSeries K := ↑hunit.unit⁻¹
    have hinv_mul : α i₀ * invα = 1 := by
      simp [invα, hunit.mul_val_inv]
    have hinv_c0 : PowerSeries.constantCoeff invα = γ₀⁻¹ := by
      have h1 : PowerSeries.constantCoeff (α i₀ * invα) = 1 := by rw [hinv_mul]; simp
      rw [map_mul, hα_c0] at h1
      exact eq_inv_of_mul_eq_one_right h1
    -- Corrected Lemma 6 substitution matrix `A ∈ GL_n(K[[ε]])`, `A ≡ I (mod ε)`:
    -- `x̂_{i₀} = (γ₀ * invα) * x_{i₀} - ∑_{i ≠ i₀} (α i * invα) * x_i`, `x̂_j = x_j` for `j ≠ i₀`.
    let A : Fin n → Fin n → PowerSeries K := fun j i =>
      if j = i₀ then
        if i = i₀ then PowerSeries.C γ₀ * invα else -(α i * invα)
      else if i = j then 1 else 0
    have hA_c0 : ∀ j i, PowerSeries.constantCoeff (A j i) = if i = j then 1 else 0 := by
      intro j i
      by_cases hj : j = i₀
      · subst hj
        by_cases hi : i = j
        · subst hi
          simp [A, map_mul, PowerSeries.constantCoeff_C, hinv_c0, mul_inv_cancel₀ hγ₀]
        · simp [A, hi, map_mul, hα_other i hi]
      · simp only [A, hj, ↓reduceIte]
        by_cases hi : i = j <;> simp [hi]
    -- New linear forms `ℓ'_k i = ∑ j, D.ℓ k j * A j i`.
    let ℓ' : Fin r → Fin n → PowerSeries K := fun k i => ∑ j : Fin n, D.ℓ k j * A j i
    have hℓ'_c0 : ∀ k, limitVec (ℓ' k) = limitVec (D.ℓ k) := by
      intro k
      funext i
      simp only [limitVec, ℓ', map_sum, map_mul, hA_c0]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    -- First summand `ℓ' k₀` equals `γ₀ • e_{i₀}` identically in `K[[ε]]`!
    have hℓ'_k0 : ℓ' k₀ = fun i => PowerSeries.C (γ₀ * (Pi.single i₀ (1 : K) : Fin n → K) i) := by
      funext i
      dsimp only [ℓ']
      by_cases hi : i = i₀
      · subst hi
        rw [Finset.sum_eq_single i]
        · simp only [A, ↓reduceIte, Pi.single_eq_same, mul_one]
          change α i * (PowerSeries.C γ₀ * invα) = PowerSeries.C γ₀
          rw [mul_left_comm, hinv_mul, mul_one]
        · intro j _ hji
          simp [A, hji, Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Pi.single_eq_of_ne hi, mul_zero, map_zero]
        have hsplit : ∑ j : Fin n, α j * A j i =
            α i₀ * A i₀ i + α i * A i i +
              ∑ j ∈ (Finset.univ.erase i₀).erase i, α j * A j i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hi_mem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          rw [← Finset.add_sum_erase _ _ hi_mem, add_assoc]
        change ∑ j : Fin n, α j * A j i = 0
        rw [hsplit]
        have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i, α j * A j i = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have hji0 : j ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [A, hji0, Ne.symm hji]
        rw [hrest, add_zero]
        simp only [A, ↓reduceIte, hi]
        have h1 : α i₀ * -(α i * invα) = -(α i * (α i₀ * invα)) := by ring
        rw [h1, hinv_mul, mul_one, neg_add_cancel]
    -- Apply `linSubst A` to the original border decomposition: since `A(0) = I`, the limit is unchanged!
    have hlim' : HasLaurentLimit (∑ k : Fin r, MvPolynomial.C (D.c k) * (psLinForm (ℓ' k)) ^ d) f := by
      have hsub := hasLaurentLimit_linSubst_powerSeries A D.hlimit
      have hlhs : linSubst (fun j i => HahnSeries.ofPowerSeries ℤ K (A j i))
          (∑ k : Fin r, MvPolynomial.C (D.c k) * (psLinForm (D.ℓ k)) ^ d) =
          ∑ k : Fin r, MvPolynomial.C (D.c k) * (psLinForm (ℓ' k)) ^ d := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow]
        simp only [linSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        congr 2
        change linSubst (fun j i => HahnSeries.ofPowerSeries ℤ K (A j i)) (psLinForm (D.ℓ k)) =
          psLinForm (ℓ' k)
        unfold psLinForm
        rw [linSubst_linForm]
        congr 1
        funext i
        simp [ℓ', map_sum, map_mul]
      have hrhs : linSubst (fun j i => PowerSeries.constantCoeff (A j i)) f = f := by
        have hI : (fun j i => PowerSeries.constantCoeff (A j i)) =
            (1 : Matrix (Fin n) (Fin n) K) := by
          funext j i
          rw [hA_c0 j i]
          simp [Matrix.one_apply, eq_comm]
        rw [hI]
        exact linSubst_one f
      rw [hlhs, hrhs] at hsub
      exact hsub
    refine ⟨⟨D.c, ℓ', fun k => by rw [isNonzeroAtZero_iff_limitVec_ne_zero, hℓ'_c0]; exact
      (isNonzeroAtZero_iff_limitVec_ne_zero _).mp (D.hnonzero k), hlim'⟩, ?_⟩
    refine ⟨⟨hloc.1, fun k => by rw [hℓ'_c0]; exact hloc.2 k⟩, ?_⟩
    intro hr'
    exact ⟨γ₀, hγ₀, hℓ'_k0⟩
  · -- `r = 0`: already vacuously standard.
    refine ⟨D, hloc, fun h0 => absurd h0 hr⟩

/-- Transport a `WeightedBorderDecomp` across an invertible `K`-linear substitution `linSubst A`
(with inverse `linSubst B` on `f`), preserving `IsLocalBorderDecomp` and `IsStandardLocalDecomp`. -/
theorem transport_weightedBorderDecomp_linSubst {K : Type} [Field K] {n d r : Nat}
    (A B : Fin n → Fin n → K)
    (hAB : ∀ v : Fin n → K, (fun j => ∑ k, (∑ i, v i * A i k) * B k j) = v)
    {f : MvPolynomial (Fin n) K} (D : WeightedBorderDecomp K n d f r) :
    ∃ D' : WeightedBorderDecomp K n d (linSubst A f) r,
      D'.c = D.c ∧
      (∀ k, D'.ℓ k = fun j => ∑ i : Fin n, D.ℓ k i * PowerSeries.C (A i j)) ∧
      (∀ k, limitVec (D'.ℓ k) = fun j => ∑ i : Fin n, limitVec (D.ℓ k) i * A i j) := by
  let ℓ' : Fin r → Fin n → PowerSeries K := fun k j =>
    ∑ i : Fin n, D.ℓ k i * PowerSeries.C (A i j)
  have hlimVec : ∀ k, limitVec (ℓ' k) = fun j => ∑ i : Fin n, limitVec (D.ℓ k) i * A i j := by
    intro k; funext j
    simp [ℓ', limitVec, map_sum, map_mul, PowerSeries.constantCoeff_C]
  have hnz : ∀ k, IsNonzeroAtZero (ℓ' k) := by
    intro k
    rw [isNonzeroAtZero_iff_limitVec_ne_zero, hlimVec]
    intro hzero
    have hback := hAB (limitVec (D.ℓ k))
    have h0' : limitVec (D.ℓ k) = 0 := by
      rw [← hback]
      funext j
      refine Finset.sum_eq_zero fun t _ => ?_
      have ht := congrFun hzero t
      simp [ht]
    exact (isNonzeroAtZero_iff_limitVec_ne_zero _).mp (D.hnonzero k) h0'
  have hlim : HasLaurentLimit (∑ k : Fin r, MvPolynomial.C (D.c k) * (psLinForm (ℓ' k)) ^ d)
      (linSubst A f) := by
    have hsub := hasLaurentLimit_linSubst_const A D.hlimit
    have hlhs : linSubst (fun i j => HahnSeries.C (A i j))
        (∑ k : Fin r, MvPolynomial.C (D.c k) * (psLinForm (D.ℓ k)) ^ d) =
        ∑ k : Fin r, MvPolynomial.C (D.c k) * (psLinForm (ℓ' k)) ^ d := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow]
      simp only [linSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 2
      change linSubst (fun i j => HahnSeries.C (A i j)) (psLinForm (D.ℓ k)) = psLinForm (ℓ' k)
      unfold psLinForm
      rw [linSubst_linForm]
      congr 1
      funext j
      simp [ℓ', map_sum, map_mul, HahnSeries.ofPowerSeries_C]
    rw [hlhs] at hsub
    exact hsub
  exact ⟨⟨D.c, ℓ', hnz, hlim⟩, rfl, fun _ => rfl, hlimVec⟩

/-- **DGIJL Lemma 6 (`dgijl_lemma6_standard_local_decomp`):** Every local weighted border
decomposition based at `[v]` transforms into a standard local weighted border decomposition with
the same base `[v]` and the same number of summands `r`. -/
theorem dgijl_lemma6_standard_local_decomp {K : Type} [Field K] {n d r : Nat}
    {f : MvPolynomial (Fin n) K} {v : Fin n → K}
    (D : WeightedBorderDecomp K n d f r) (hloc : IsLocalBorderDecomp D v) :
    ∃ D' : WeightedBorderDecomp K n d f r, IsStandardLocalDecomp D' v := by
  classical
  have hv_ex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hloc.1 (funext hall)
  rcases hv_ex with ⟨i₀, hi₀⟩
  obtain ⟨A, hA⟩ := coordPivotEquiv_eq_linSubst v i₀ hi₀
  obtain ⟨B, hB⟩ := coordPivotEquiv_symm_eq_linSubst v i₀ hi₀
  have hAB : ∀ u : Fin n → K, (fun j => ∑ k, (∑ i, u i * A i k) * B k j) = u := by
    intro u
    apply linForm_injective
    rw [← linSubst_linForm B, ← linSubst_linForm A, ← hA, ← hB, AlgEquiv.symm_apply_apply]
  have hBA : ∀ u : Fin n → K, (fun j => ∑ k, (∑ i, u i * B i k) * A k j) = u := by
    intro u
    apply linForm_injective
    rw [← linSubst_linForm A, ← linSubst_linForm B, ← hB, ← hA, AlgEquiv.apply_symm_apply]
  -- Move `f` to `f₁ := linSubst B f = (coordPivotEquiv v i₀ hi₀).symm f`, where `[v]` maps to `[e_{i₀}]`.
  obtain ⟨D₁, _, _, hlimVec₁⟩ := transport_weightedBorderDecomp_linSubst B A hBA D
  have hBv : (fun j => ∑ i, v i * B i j) = Pi.single i₀ (1 : K) := by
    apply linForm_injective
    rw [← linSubst_linForm B, ← hB, coordPivotEquiv_symm_linForm, linForm_single_one]
  have hloc₁ : IsLocalBorderDecomp D₁ (Pi.single i₀ (1 : K)) := by
    refine ⟨?_, ?_⟩
    · intro h0; have := congrFun h0 i₀; simp at this
    · intro k
      obtain ⟨c, hc, hck⟩ := hloc.2 k
      refine ⟨c, hc, ?_⟩
      rw [hlimVec₁ k, hck]
      funext j
      have h1 : (∑ i, (c • v) i * B i j) = c * ∑ i, v i * B i j := by
        simp [Finset.mul_sum, mul_assoc]
      rw [h1, congrFun hBv j]; rfl
  obtain ⟨D₂, hstd₂⟩ := dgijl_lemma6_standard_coord i₀ D₁ hloc₁
  -- Transport back via `A` to `linSubst A (linSubst B f) = f`.
  obtain ⟨D₃, _, hℓ₃, hlimVec₃⟩ := transport_weightedBorderDecomp_linSubst A B hAB D₂
  have hf_back : linSubst A (linSubst B f) = f := by
    rw [← hA, ← hB, AlgEquiv.apply_symm_apply]
  have hAe : (fun j => ∑ i, (Pi.single i₀ (1 : K) : Fin n → K) i * A i j) = v := by
    apply linForm_injective
    rw [← linSubst_linForm A, ← hA, linForm_single_one, coordPivotEquiv_X_self]
  have hlim' : HasLaurentLimit (∑ k : Fin r, MvPolynomial.C (D₃.c k) * (psLinForm (D₃.ℓ k)) ^ d) f :=
    Eq.mp (congrArg (HasLaurentLimit _) hf_back) D₃.hlimit
  let D' : WeightedBorderDecomp K n d f r :=
    ⟨D₃.c, D₃.ℓ, D₃.hnonzero, hlim'⟩
  refine ⟨D', ⟨hloc.1, ?_⟩, ?_⟩
  · intro k
    obtain ⟨c, hc, hck⟩ := hstd₂.1.2 k
    refine ⟨c, hc, ?_⟩
    change limitVec (D₃.ℓ k) = c • v
    rw [hlimVec₃ k, hck]
    funext j
    have h1 : (∑ i, (c • (Pi.single i₀ (1 : K) : Fin n → K)) i * A i j) =
        c * ∑ i, (Pi.single i₀ (1 : K) : Fin n → K) i * A i j := by
      simp [Finset.mul_sum, mul_assoc]
    rw [h1, congrFun hAe j]; rfl
  · intro hr
    obtain ⟨γ, hγ, hstd0⟩ := hstd₂.2 hr
    refine ⟨γ, hγ, ?_⟩
    change D₃.ℓ ⟨0, hr⟩ = _
    rw [hℓ₃ ⟨0, hr⟩, hstd0]
    funext j
    simp only [← map_mul, ← map_sum]
    congr 1
    have h1 : (∑ i, γ * (Pi.single i₀ (1 : K) : Fin n → K) i * A i j) =
        γ * ∑ i, (Pi.single i₀ (1 : K) : Fin n → K) i * A i j := by
      simp [Finset.mul_sum, mul_assoc]
    rw [h1, congrFun hAe j]

/-- Helper for Lemma 7 in pivoted coordinates `[e_{i₀}]`: induction on `r` and `d - (r - 1)` using
exact differentiation of weighted Laurent decompositions and Euler's homogeneous identity. -/
theorem dgijl_lemma7_coord {K : Type} [Field K] [CharZero K] {n : Nat} (i₀ : Fin n) :
    ∀ (r : Nat), 1 ≤ r → ∀ (k : Nat) (f : MvPolynomial (Fin n) K),
      f.IsHomogeneous (r - 1 + k) →
      (∃ D : WeightedBorderDecomp K n (r - 1 + k) f r,
        IsLocalBorderDecomp D (Pi.single i₀ (1 : K))) →
      ∃ g : MvPolynomial (Fin n) K,
        g.IsHomogeneous (r - 1) ∧ f = (MvPolynomial.X i₀) ^ k * g := by
  classical
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r' ih_r =>
      intro _ k
      induction k with
      | zero =>
          intro f hf _
          refine ⟨f, by simpa using hf, by simp⟩
      | succ k' ih_k =>
          intro f hf ⟨D, hloc⟩
          set d : Nat := r' + (k' + 1)
          have hd_eq : r' + 1 - 1 + (k' + 1) = d := by omega
          have hd_pos : 1 ≤ d := by omega
          have hf' : f.IsHomogeneous d := hd_eq ▸ hf
          let D0 : WeightedBorderDecomp K n d f (r' + 1) :=
            ⟨D.c, D.ℓ, D.hnonzero, hd_eq ▸ D.hlimit⟩
          have hloc0 : IsLocalBorderDecomp D0 (Pi.single i₀ (1 : K)) := hloc
          obtain ⟨Ds, hstd⟩ := dgijl_lemma6_standard_coord i₀ D0 hloc0
          -- Base case `r' = 0` (`r = 1`): `Ds` has a single term `c_0(ε) (γ_0 X_{i₀})^d`.
          by_cases hr0 : r' = 0
          · subst hr0
            obtain ⟨γ, hγ, hℓ0⟩ := hstd.2 (Nat.zero_lt_one)
            have hF : (∑ t : Fin 1, MvPolynomial.C (Ds.c t) * (psLinForm (Ds.ℓ t)) ^ d) =
                MvPolynomial.C (Ds.c 0 * (HahnSeries.C γ) ^ d) * (MvPolynomial.X i₀) ^ d := by
              simp only [Fin.sum_univ_one]
              have hlin : psLinForm (Ds.ℓ 0) = MvPolynomial.C (HahnSeries.C γ) * MvPolynomial.X i₀ := by
                change psLinForm (Ds.ℓ ⟨0, Nat.zero_lt_one⟩) = _
                rw [hℓ0]
                unfold psLinForm linForm
                rw [Finset.sum_eq_single i₀]
                · simp [HahnSeries.ofPowerSeries_C]
                · intro j _ hji; simp [Pi.single_eq_of_ne hji]
                · intro h; exact absurd (Finset.mem_univ i₀) h
              rw [hlin, mul_pow, ← MvPolynomial.C_pow, ← mul_assoc, ← map_mul]
            have hlim := Ds.hlimit
            rw [hF] at hlim
            let μ₀ : Fin n →₀ Nat := Finsupp.single i₀ d
            have hmon : MvPolynomial.C (Ds.c 0 * (HahnSeries.C γ) ^ d) * (MvPolynomial.X i₀) ^ d =
                MvPolynomial.monomial μ₀ (Ds.c 0 * (HahnSeries.C γ) ^ d) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]
            rw [hmon] at hlim
            let a : K := (Ds.c 0 * (HahnSeries.C γ) ^ d).coeff 0
            have hf_eq : f = MvPolynomial.X i₀ ^ d * MvPolynomial.C a := by
              ext μ
              rw [← (hlim μ).2, MvPolynomial.coeff_monomial, mul_comm (MvPolynomial.X i₀ ^ d),
                MvPolynomial.coeff_C_mul]
              have hXpow : ((MvPolynomial.X i₀ : MvPolynomial (Fin n) K) ^ d).coeff μ =
                  if μ₀ = μ then 1 else 0 := by
                have : (MvPolynomial.X i₀ : MvPolynomial (Fin n) K) ^ d =
                    MvPolynomial.monomial μ₀ 1 := by
                  rw [MvPolynomial.monomial_eq, map_one, one_mul,
                    Finsupp.prod_single_index (by simp)]
                rw [this, MvPolynomial.coeff_monomial]
              rw [hXpow]
              split_ifs with hμ
              · simp [a]
              · simp
            refine ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a, ?_⟩
            simpa [d] using hf_eq
          · -- Inductive step `r' ≥ 1` (`r = r' + 1 ≥ 2`) and `k = k' + 1 ≥ 1`:
            -- Differentiate `Ds` in `X_{i₀}` (`r` summands) and in `X_j` for `j ≠ i₀` (`r - 1` summands).
            have hr'_pos : 1 ≤ r' := Nat.pos_of_ne_zero hr0
            obtain ⟨γ, hγ, hℓ0⟩ := hstd.2 (Nat.succ_pos r')
            have hlim_i0 : HasLaurentLimit
                (∑ t : Fin (r' + 1),
                  MvPolynomial.C (Ds.c t * ((d : LaurentSeries K) *
                    HahnSeries.ofPowerSeries ℤ K (Ds.ℓ t i₀))) *
                  (psLinForm (Ds.ℓ t)) ^ (r' + k'))
                (MvPolynomial.pderiv i₀ f) := by
              have hp := hasLaurentLimit_pderiv i₀ Ds.hlimit
              have heq : MvPolynomial.pderiv i₀
                  (∑ t : Fin (r' + 1), MvPolynomial.C (Ds.c t) * (psLinForm (Ds.ℓ t)) ^ d) =
                  ∑ t : Fin (r' + 1),
                    MvPolynomial.C (Ds.c t * ((d : LaurentSeries K) *
                      HahnSeries.ofPowerSeries ℤ K (Ds.ℓ t i₀))) *
                    (psLinForm (Ds.ℓ t)) ^ (r' + k') := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
                  psLinForm, pderiv_linForm_pow, ← mul_assoc, ← map_mul]
                have hsub : d - 1 = r' + k' := by omega
                rw [hsub]
              rw [heq] at hp
              exact hp
            have hf_i0_hom : (MvPolynomial.pderiv i₀ f).IsHomogeneous (r' + k') := by
              have h := hf'.pderiv (i := i₀)
              have hsub : d - 1 = r' + k' := by omega
              rwa [hsub] at h
            obtain ⟨g₀, hg₀_hom, hg₀_eq⟩ := ih_k (MvPolynomial.pderiv i₀ f)
              (by simpa using hf_i0_hom)
              ⟨⟨fun t => Ds.c t * ((d : LaurentSeries K) * HahnSeries.ofPowerSeries ℤ K (Ds.ℓ t i₀)),
                Ds.ℓ, Ds.hnonzero, hlim_i0⟩, hstd.1⟩
            have hother : ∀ j : Fin n, j ≠ i₀ →
                ∃ g_j : MvPolynomial (Fin n) K,
                  g_j.IsHomogeneous (r' - 1) ∧
                  MvPolynomial.pderiv j f = (MvPolynomial.X i₀) ^ (k' + 1) * g_j := by
              intro j hj
              have hlim_j : HasLaurentLimit
                  (∑ t : Fin r',
                    MvPolynomial.C (Ds.c t.succ * ((d : LaurentSeries K) *
                      HahnSeries.ofPowerSeries ℤ K (Ds.ℓ t.succ j))) *
                    (psLinForm (Ds.ℓ t.succ)) ^ (r' - 1 + (k' + 1)))
                  (MvPolynomial.pderiv j f) := by
                have hp := hasLaurentLimit_pderiv j Ds.hlimit
                have heq : MvPolynomial.pderiv j
                    (∑ t : Fin (r' + 1), MvPolynomial.C (Ds.c t) * (psLinForm (Ds.ℓ t)) ^ d) =
                    ∑ t : Fin r',
                      MvPolynomial.C (Ds.c t.succ * ((d : LaurentSeries K) *
                        HahnSeries.ofPowerSeries ℤ K (Ds.ℓ t.succ j))) *
                      (psLinForm (Ds.ℓ t.succ)) ^ (r' - 1 + (k' + 1)) := by
                  rw [map_sum, Fin.sum_univ_succ]
                  have h0van : MvPolynomial.pderiv j
                      (MvPolynomial.C (Ds.c 0) * (psLinForm (Ds.ℓ 0)) ^ d) = 0 := by
                    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
                      psLinForm, pderiv_linForm_pow]
                    have hℓ0j : Ds.ℓ 0 j = 0 := by
                      change Ds.ℓ ⟨0, Nat.succ_pos r'⟩ j = 0
                      simp only [hℓ0, Pi.single_eq_of_ne hj, mul_zero, map_zero]
                    simp [hℓ0j]
                  rw [h0van, zero_add]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
                    psLinForm, pderiv_linForm_pow, ← mul_assoc, ← map_mul]
                  have hsub : d - 1 = r' - 1 + (k' + 1) := by omega
                  rw [hsub]
                rw [heq] at hp
                exact hp
              have hf_j_hom : (MvPolynomial.pderiv j f).IsHomogeneous (r' - 1 + (k' + 1)) := by
                have h := hf'.pderiv (i := j)
                have hsub : d - 1 = r' - 1 + (k' + 1) := by omega
                rwa [hsub] at h
              exact ih_r hr'_pos (k' + 1) (MvPolynomial.pderiv j f) hf_j_hom
                ⟨⟨fun t => Ds.c t.succ * ((d : LaurentSeries K) *
                    HahnSeries.ofPowerSeries ℤ K (Ds.ℓ t.succ j)),
                  fun t => Ds.ℓ t.succ, fun t => Ds.hnonzero t.succ, hlim_j⟩,
                  ⟨hstd.1.1, fun t => hstd.1.2 t.succ⟩⟩
            let g_other : Fin n → MvPolynomial (Fin n) K := fun j =>
              if hj : j ≠ i₀ then (hother j hj).choose else 0
            have hg_other_spec : ∀ j (hj : j ≠ i₀),
                (g_other j).IsHomogeneous (r' - 1) ∧
                MvPolynomial.pderiv j f = (MvPolynomial.X i₀) ^ (k' + 1) * g_other j := by
              intro j hj
              simpa [g_other, hj] using (hother j hj).choose_spec
            let g : MvPolynomial (Fin n) K :=
              MvPolynomial.C ((d : K)⁻¹) *
                (g₀ + ∑ j ∈ Finset.univ.erase i₀, MvPolynomial.X j * g_other j)
            refine ⟨g, ?_, ?_⟩
            · have hg₀' : g₀.IsHomogeneous r' := by simpa using hg₀_hom
              have hsum_hom :
                  (g₀ + ∑ j ∈ Finset.univ.erase i₀, MvPolynomial.X j * g_other j).IsHomogeneous r' := by
                refine hg₀'.add (MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_)
                have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
                have hmul := (MvPolynomial.isHomogeneous_X K j).mul (hg_other_spec j hji).1
                have hdeg : 1 + (r' - 1) = r' := by omega
                rwa [hdeg] at hmul
              have hprod := (MvPolynomial.isHomogeneous_C (Fin n) ((d : K)⁻¹)).mul hsum_hom
              rwa [zero_add] at hprod
            · have heuler := hf'.sum_X_mul_pderiv
              have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [nsmul_eq_mul, ← map_natCast MvPolynomial.C] at heuler
              have hf_div : f = MvPolynomial.C ((d : K)⁻¹) *
                  ∑ j : Fin n, MvPolynomial.X j * MvPolynomial.pderiv j f := by
                rw [heuler, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul]
              rw [hf_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hg₀_eq]
              have herase : ∑ j ∈ Finset.univ.erase i₀, MvPolynomial.X j * MvPolynomial.pderiv j f =
                  (MvPolynomial.X i₀) ^ (k' + 1) *
                    ∑ j ∈ Finset.univ.erase i₀, MvPolynomial.X j * g_other j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
                rw [(hg_other_spec j hji).2]
                ring
              rw [herase]
              dsimp only [g]
              rw [pow_succ']
              ring

/-- **DGIJL Lemma 7 (`dgijl_lemma7_local_border_factoring`):** Over `[Field K] [CharZero K]`,
if a homogeneous degree-`d` polynomial `f` has a local `r`-summand weighted Laurent-series border
decomposition (`1 ≤ r`, `r - 1 ≤ d`) based at `[v]`, then `f = (linForm v)^(d - (r - 1)) * g` for
some homogeneous polynomial `g` of degree `r - 1`. (Note: using `d - (r - 1)` in `Nat` handles the
boundary `d = r - 1` cleanly with exponent `0`.) -/
theorem dgijl_lemma7_local_border_factoring {K : Type} [Field K] [CharZero K]
    {n d r : Nat} (hr : 1 ≤ r) (hd : r - 1 ≤ d)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) {v : Fin n → K}
    (D : WeightedBorderDecomp K n d f r) (hloc : IsLocalBorderDecomp D v) :
    ∃ g : MvPolynomial (Fin n) K,
      g.IsHomogeneous (r - 1) ∧ f = (linForm v) ^ (d - (r - 1)) * g := by
  classical
  have hv_ex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hloc.1 (funext hall)
  rcases hv_ex with ⟨i₀, hi₀⟩
  obtain ⟨A, hA⟩ := coordPivotEquiv_eq_linSubst v i₀ hi₀
  obtain ⟨B, hB⟩ := coordPivotEquiv_symm_eq_linSubst v i₀ hi₀
  have hBA : ∀ u : Fin n → K, (fun j => ∑ k, (∑ i, u i * B i k) * A k j) = u := by
    intro u
    apply linForm_injective
    rw [← linSubst_linForm A, ← linSubst_linForm B, ← hB, ← hA, AlgEquiv.apply_symm_apply]
  obtain ⟨D₁, _, _, hlimVec₁⟩ := transport_weightedBorderDecomp_linSubst B A hBA D
  have hBv : (fun j => ∑ i, v i * B i j) = Pi.single i₀ (1 : K) := by
    apply linForm_injective
    rw [← linSubst_linForm B, ← hB, coordPivotEquiv_symm_linForm, linForm_single_one]
  have hloc₁ : IsLocalBorderDecomp D₁ (Pi.single i₀ (1 : K)) := by
    refine ⟨by intro h0; have := congrFun h0 i₀; simp at this, fun k => ?_⟩
    obtain ⟨c, hc, hck⟩ := hloc.2 k
    refine ⟨c, hc, ?_⟩
    rw [hlimVec₁ k, hck]
    funext j
    have h1 : (∑ i, (c • v) i * B i j) = c * ∑ i, v i * B i j := by
      simp [Finset.mul_sum, mul_assoc]
    rw [h1, congrFun hBv j]; rfl
  let k : Nat := d - (r - 1)
  have hdk : r - 1 + k = d := by omega
  have hf₁_hom : (linSubst B f).IsHomogeneous (r - 1 + k) := by
    rw [hdk]; exact linSubst_isHomogeneous B hf
  let D₁' : WeightedBorderDecomp K n (r - 1 + k) (linSubst B f) r :=
    ⟨D₁.c, D₁.ℓ, D₁.hnonzero, hdk.symm ▸ D₁.hlimit⟩
  have hloc₁' : IsLocalBorderDecomp D₁' (Pi.single i₀ (1 : K)) := hloc₁
  obtain ⟨g₁, hg₁_hom, hg₁_eq⟩ := dgijl_lemma7_coord i₀ r hr k (linSubst B f) hf₁_hom ⟨D₁', hloc₁'⟩
  refine ⟨linSubst A g₁, linSubst_isHomogeneous A hg₁_hom, ?_⟩
  have hf_back : f = linSubst A (linSubst B f) := by
    rw [← hA, ← hB, AlgEquiv.apply_symm_apply]
  rw [hf_back, hg₁_eq, map_mul, map_pow, ← hA, coordPivotEquiv_X_self]

end PNP.DGIJL24LocalBorderWaringCore
