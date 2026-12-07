/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SS12ChineseRemainderIdealCore
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi

/-!
# Field-Independent `2k`-Variable Curve Map and Inductive Non-Vanishing (Saxena–Seshadhri 2012)

This module proves the core variable-reduction theorem of Nitin Saxena and C. Seshadhri,
*"Blackbox Identity Testing for Bounded Top-Fanin Depth-3 Circuits: The Field Doesn't Matter"*,
*SIAM Journal on Computing* **41**(5):1285–1298, 2012 (`doi:10.1137/10848232`).

For every field `𝔽` (arbitrary characteristic `0` or `p > 0`), every `n, k, d : ℕ`, we define the
explicit `2k`-variable polynomial curve homomorphism
`ss12CurveMap 𝔽 n k : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin k ⊕ Fin k) 𝔽`
sending
`xᵢ ↦ ∑ j : Fin k, yⱼ · tⱼ^i`.

1. **The `2k`-variable Vandermonde curve map (`Section 1`):** definition of `ss12CurveVal` and
   `ss12CurveMap`, variable-indexed local ideal extensions (`idealExtVar`), and specialization
   lemmas showing that dropping `y_k = 0` or restricting to `k = 1` reflects non-vanishing modulo
   any local ideal `I`.
2. **Single-gate non-vanishing modulo local ideals (`Section 2`):** `ss12_single_gate_nonvanishing_mod_local`
   proves that if `P ≡ λ · Z(z) · Q(z, u) (mod I)` with `λ ≠ 0`, `Z ∉ I` homogeneous of degree
   `b`, and `Q(0, u)` a product of nonzero linear forms, then the `1`-curve map (`k = 1`) already
   keeps `P ∉ I`.
3. **The projection-and-lift step (`Section 3`):** working over the rational function field
   `𝕂' = RatFunc 𝕂` with `T = RatFunc.X`, given a nonzero linear form `m_c(u)` with
   `p = m_c(1, T, …, T^{n-1}) ≠ 0`, the projection `u ↦ (w / p) v(T) + (u' - (m_c(u') / p) v(T))`
   turns a cluster `Q_c` into a pure `(z, w)`-generator `Q̃_c` of the extended `LocalHomogIdeal`
   in `r + 1` coordinates, and an explicit invertible linear substitution connects the `(k)`-curve
   map on the projected circuit back to the `(k + 1)`-curve map on the original circuit.
4. **Main induction on top fan-in `k` (`Section 4`):** `ss12_local_induction` proves by induction
   on `k` that every local homogeneous `ΣΠΣ(k, d)` circuit `C ∉ I` stays outside `I` under
   `ss12CurveMap`. Specializing to `r = 0, I = ⊥` gives the unconditional arbitrary-field
   variable-reduction theorems for homogeneous (`ss12_homog_curve_preserves_nonzero`) and affine
   (`ss12_aff_curve_preserves_nonzero`) `ΣΠΣ(k, d)` circuits.
5. **Exact individual degree bounds & grid non-vanishing (`Section 5`):** proves
   `degreeOf (Sum.inl j) ≤ d` and `degreeOf (Sum.inr j) ≤ d * (n - 1)`, together with the
   general per-variable grid non-vanishing lemma (`mvPoly_ne_zero_exists_grid_point`) over any
   field `𝔽`.
-/

namespace PNP.SS12BlackboxPIT

open MvPolynomial

/-! ## Section 1: The `2k`-Variable Curve Map and General Ideal Extensions -/

/-- Extension of an ideal `I ⊆ 𝕂[z]` to `MvPolynomial σ (MvPolynomial (Fin r) 𝕂)` for any
variable index type `σ`, characterized by coefficientwise membership `∀ μ, P.coeff μ ∈ I`. -/
def idealExtVar {𝕂 σ : Type*} [CommRing 𝕂] {r : ℕ} (I : Ideal (MvPolynomial (Fin r) 𝕂)) :
    Ideal (MvPolynomial σ (MvPolynomial (Fin r) 𝕂)) where
  carrier := { P | ∀ μ : σ →₀ ℕ, P.coeff μ ∈ I }
  add_mem' {a b} ha hb μ := by
    have h : (a + b).coeff μ = a.coeff μ + b.coeff μ := by simp [AddMonoidAlgebra.coeff_add]
    rw [h]
    exact I.add_mem (ha μ) (hb μ)
  zero_mem' μ := by simp [I.zero_mem]
  smul_mem' c {x} hx μ := by
    classical
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    exact I.sum_mem (fun p _ => I.mul_mem_left (c.coeff p.1) (hx p.2))

/-- Membership in `idealExtVar I` is coefficientwise membership in `I`. -/
@[simp] theorem mem_idealExtVar_iff {𝕂 σ : Type*} [CommRing 𝕂] {r : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {P : MvPolynomial σ (MvPolynomial (Fin r) 𝕂)} :
    P ∈ idealExtVar I ↔ ∀ μ : σ →₀ ℕ, P.coeff μ ∈ I := Iff.rfl

/-- `idealExtVar` is monotone with respect to ideal inclusion. -/
theorem idealExtVar_mono {𝕂 σ : Type*} [CommRing 𝕂] {r : ℕ}
    {I J : Ideal (MvPolynomial (Fin r) 𝕂)} (hIJ : I ≤ J) :
    idealExtVar (σ := σ) I ≤ idealExtVar (σ := σ) J :=
  fun _ hP μ => hIJ (hP μ)

/-- `idealExtVar` agrees with `idealExt` when `σ = Fin n`. -/
theorem mem_idealExtVar_iff_mem_idealExt {𝕂 : Type*} [CommRing 𝕂] {r n : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {P : LocalPoly 𝕂 r n} :
    P ∈ idealExtVar I ↔ P ∈ idealExt I := Iff.rfl

/-- `MvPolynomial.aeval` over `R = MvPolynomial (Fin r) 𝕂` preserves `idealExtVar I`. -/
theorem aeval_mem_idealExtVar {𝕂 σ τ : Type*} [CommRing 𝕂] {r : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)}
    (f : σ → MvPolynomial τ (MvPolynomial (Fin r) 𝕂))
    {P : MvPolynomial σ (MvPolynomial (Fin r) 𝕂)}
    (hP : P ∈ idealExtVar I) :
    MvPolynomial.aeval f P ∈ idealExtVar I := by
  classical
  rw [MvPolynomial.as_sum P, map_sum]
  refine (idealExtVar I).sum_mem (fun μ _ => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (idealExtVar I).mul_mem_right _ ?_
  intro ν
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hP μ
  · exact I.zero_mem

/-- General `MvPolynomial.eval₂Hom` preserves `idealExtVar` when the base map carries `I` into `J`. -/
theorem eval₂Hom_mem_idealExtVar {𝕂 𝕂' σ τ : Type*} [CommRing 𝕂] [CommRing 𝕂'] {r r' : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {J : Ideal (MvPolynomial (Fin r') 𝕂')}
    (g : MvPolynomial (Fin r) 𝕂 →+* MvPolynomial τ (MvPolynomial (Fin r') 𝕂'))
    (hg : ∀ x ∈ I, g x ∈ idealExtVar J)
    (f : σ → MvPolynomial τ (MvPolynomial (Fin r') 𝕂'))
    {P : MvPolynomial σ (MvPolynomial (Fin r) 𝕂)}
    (hP : P ∈ idealExtVar I) :
    MvPolynomial.eval₂Hom g f P ∈ idealExtVar J := by
  classical
  rw [MvPolynomial.as_sum P, map_sum]
  refine (idealExtVar J).sum_mem (fun μ _ => ?_)
  rw [MvPolynomial.eval₂Hom_monomial]
  exact (idealExtVar J).mul_mem_right _ (hg (P.coeff μ) (hP μ))

/-- The coordinate image `∑ j : Fin k, yⱼ · tⱼ^i` of variable `xᵢ` under the Saxena–Seshadhri
`2k`-variable curve map, with `Sum.inl j` representing `yⱼ` and `Sum.inr j` representing `tⱼ`. -/
noncomputable def ss12CurveVal (R : Type*) [CommRing R] (n k : ℕ) :
    Fin n → MvPolynomial (Fin k ⊕ Fin k) R :=
  fun i => ∑ j : Fin k, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) ^ i.val

/-- The Saxena–Seshadhri `2k`-variable Vandermonde curve algebra homomorphism
`xᵢ ↦ ∑ j : Fin k, yⱼ · tⱼ^i`. -/
noncomputable def ss12CurveMap (R : Type*) [CommRing R] (n k : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin k ⊕ Fin k) R :=
  MvPolynomial.aeval (ss12CurveVal R n k)

/-- Evaluating `ss12CurveMap` on a variable `X i` yields `ss12CurveVal R n k i`. -/
@[simp] theorem ss12CurveMap_X (R : Type*) [CommRing R] (n k : ℕ) (i : Fin n) :
    ss12CurveMap R n k (MvPolynomial.X i) = ss12CurveVal R n k i := by
  simp [ss12CurveMap]

/-- `ss12CurveMap` commutes with ring homomorphisms `ψ : R →+* S` applied to coefficients. -/
theorem map_ss12CurveMap {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    (n k : ℕ) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.map ψ (ss12CurveMap R n k P) = ss12CurveMap S n k (MvPolynomial.map ψ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [ss12CurveMap, MvPolynomial.algebraMap_eq]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ihp =>
    rw [map_mul, map_mul, map_mul, map_mul, ihp, MvPolynomial.map_X, ss12CurveMap_X, ss12CurveMap_X]
    congr 1
    unfold ss12CurveVal
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [map_mul, map_pow]

/-- Dropping the last curve `(y_k, t_k) ↦ (0, 0)` projects `ss12CurveMap R n (k + 1)` down to
`ss12CurveMap R n k`. -/
theorem ss12CurveMap_drop_last (R : Type*) [CommRing R] (n k : ℕ) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (R := R)
      (Sum.elim
        (Fin.lastCases (0 : MvPolynomial (Fin k ⊕ Fin k) R) (fun j => MvPolynomial.X (Sum.inl j)))
        (Fin.lastCases (0 : MvPolynomial (Fin k ⊕ Fin k) R) (fun j => MvPolynomial.X (Sum.inr j))))
      (ss12CurveMap R n (k + 1) P) = ss12CurveMap R n k P := by
  let drop := MvPolynomial.aeval (R := R)
    (Sum.elim
      (Fin.lastCases (0 : MvPolynomial (Fin k ⊕ Fin k) R) (fun j => MvPolynomial.X (Sum.inl j)))
      (Fin.lastCases (0 : MvPolynomial (Fin k ⊕ Fin k) R) (fun j => MvPolynomial.X (Sum.inr j))))
  change (drop.comp (ss12CurveMap R n (k + 1))) P = ss12CurveMap R n k P
  congr 1
  ext i
  simp only [AlgHom.coe_comp, Function.comp_apply, ss12CurveMap_X]
  unfold ss12CurveVal drop
  rw [map_sum, Fin.sum_univ_castSucc]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
    Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]

/-- If `ss12CurveMap` at `k` stays outside `idealExtVar I`, then so does `ss12CurveMap` at `k + 1`. -/
theorem ss12CurveMap_not_mem_of_pred {𝕂 : Type*} [Field 𝕂] {r n k : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {P : LocalPoly 𝕂 r n}
    (h : ss12CurveMap (MvPolynomial (Fin r) 𝕂) n k P ∉ idealExtVar I) :
    ss12CurveMap (MvPolynomial (Fin r) 𝕂) n (k + 1) P ∉ idealExtVar I := by
  intro hmem
  apply h
  rw [← ss12CurveMap_drop_last]
  exact aeval_mem_idealExtVar _ hmem

/-- Specializing `k + 1` curves by setting `y_j = 0` for `j ≠ 0` recovers the `1`-curve map. -/
theorem ss12CurveMap_to_one (R : Type*) [CommRing R] (n k : ℕ) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (R := R)
      (Sum.elim
        (fun j : Fin (k + 1) =>
          Fin.cases (MvPolynomial.X (Sum.inl 0)) (fun _ => (0 : MvPolynomial (Fin 1 ⊕ Fin 1) R)) j)
        (fun j : Fin (k + 1) =>
          Fin.cases (MvPolynomial.X (Sum.inr 0)) (fun _ => (0 : MvPolynomial (Fin 1 ⊕ Fin 1) R)) j))
      (ss12CurveMap R n (k + 1) P) = ss12CurveMap R n 1 P := by
  let proj : MvPolynomial (Fin (k + 1) ⊕ Fin (k + 1)) R →ₐ[R] MvPolynomial (Fin 1 ⊕ Fin 1) R :=
    MvPolynomial.aeval (R := R)
      (Sum.elim
        (fun j : Fin (k + 1) =>
          Fin.cases (MvPolynomial.X (Sum.inl 0)) (fun _ => (0 : MvPolynomial (Fin 1 ⊕ Fin 1) R)) j)
        (fun j : Fin (k + 1) =>
          Fin.cases (MvPolynomial.X (Sum.inr 0)) (fun _ => (0 : MvPolynomial (Fin 1 ⊕ Fin 1) R)) j))
  change (proj.comp (ss12CurveMap R n (k + 1))) P = ss12CurveMap R n 1 P
  congr 1
  ext i
  simp only [AlgHom.coe_comp, Function.comp_apply, ss12CurveMap_X]
  unfold ss12CurveVal proj
  rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
    Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]

/-- If the `1`-curve map stays outside `idealExtVar I`, then so does `ss12CurveMap` for `k + 1`. -/
theorem ss12CurveMap_not_mem_of_one {𝕂 : Type*} [Field 𝕂] {r n k : ℕ}
    {I : Ideal (MvPolynomial (Fin r) 𝕂)} {P : LocalPoly 𝕂 r n}
    (h : ss12CurveMap (MvPolynomial (Fin r) 𝕂) n 1 P ∉ idealExtVar I) :
    ss12CurveMap (MvPolynomial (Fin r) 𝕂) n (k + 1) P ∉ idealExtVar I := by
  intro hmem
  apply h
  rw [← ss12CurveMap_to_one]
  exact aeval_mem_idealExtVar _ hmem

/-! ## Section 2: Single-Gate Non-Vanishing Modulo Any `LocalHomogIdeal` -/

/-- The `1`-curve map sends every nonzero homogeneous linear form `m : LinForm 𝕂 n` to a nonzero
polynomial in `MvPolynomial (Fin 1 ⊕ Fin 1) 𝕂`. -/
theorem ss12CurveMap_one_linForm_ne_zero {𝕂 : Type*} [Field 𝕂] {n : ℕ}
    (m : LinForm 𝕂 n) (hm : m.coeffs ≠ 0) :
    ss12CurveMap 𝕂 n 1 m.toPoly ≠ 0 := by
  have hex : ∃ i₀ : Fin n, m.coeffs i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hm (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  intro h0
  let μ₀ : (Fin 1 ⊕ Fin 1) →₀ ℕ :=
    Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) i₀.val
  have hcoeff := congr_arg (fun p : MvPolynomial (Fin 1 ⊕ Fin 1) 𝕂 => p.coeff μ₀) h0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  have hval : (ss12CurveMap 𝕂 n 1 m.toPoly).coeff μ₀ = m.coeffs i₀ := by
    unfold LinForm.toPoly
    rw [map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single i₀]
    · simp only [map_mul, ss12CurveMap_X, ss12CurveVal, Fin.sum_univ_one]
      have hC : ss12CurveMap 𝕂 n 1 (MvPolynomial.C (m.coeffs i₀)) = MvPolynomial.C (m.coeffs i₀) := by
        simp [ss12CurveMap, MvPolynomial.algebraMap_eq]
      rw [hC, MvPolynomial.coeff_C_mul]
      have hmon :
          (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) ^ i₀.val :
            MvPolynomial (Fin 1 ⊕ Fin 1) 𝕂) = MvPolynomial.monomial μ₀ 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one]
      rw [hmon, MvPolynomial.coeff_monomial]
      simp
    · intro j _ hji
      simp only [map_mul, ss12CurveMap_X, ss12CurveVal, Fin.sum_univ_one]
      have hC : ss12CurveMap 𝕂 n 1 (MvPolynomial.C (m.coeffs j)) = MvPolynomial.C (m.coeffs j) := by
        simp [ss12CurveMap, MvPolynomial.algebraMap_eq]
      rw [hC, MvPolynomial.coeff_C_mul]
      let μj : (Fin 1 ⊕ Fin 1) →₀ ℕ :=
        Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) j.val
      have hmon :
          (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) ^ j.val :
            MvPolynomial (Fin 1 ⊕ Fin 1) 𝕂) = MvPolynomial.monomial μj 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one]
      have hne : μj ≠ μ₀ := by
        intro heq
        have hr := congr_arg (fun f : (Fin 1 ⊕ Fin 1) →₀ ℕ => f (Sum.inr 0)) heq
        simp only [μj, μ₀, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Sum.inr_ne_inl), zero_add] at hr
        exact hji (Fin.ext hr)
      rw [hmon, MvPolynomial.coeff_monomial]
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
  rw [hval] at hcoeff
  exact hi₀ hcoeff

/-- The `1`-curve map sends any product of `evalZZero` cluster specializations to a nonzero
polynomial in `MvPolynomial (Fin 1 ⊕ Fin 1) 𝕂`. -/
theorem ss12CurveMap_one_clusters_ne_zero {𝕂 : Type*} [Field 𝕂] {r n : ℕ}
    (clusters : List (LinearCluster 𝕂 r n)) :
    ss12CurveMap 𝕂 n 1 (evalZZero (clusters.map LinearCluster.toLocalPoly).prod) ≠ 0 := by
  induction clusters with
  | nil => simp [ss12CurveMap]
  | cons c tl ih =>
    rw [List.map_cons, List.prod_cons, map_mul, map_mul, c.evalZZero_toLocalPoly, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (ss12CurveMap_one_linForm_ne_zero c.uForm c.uForm_ne)) ih

/-- Single-gate non-vanishing modulo any `LocalHomogIdeal`: if `P - C (C λ * Z) * Q ∈ idealExt I`
with `λ ≠ 0`, `Z ∉ I` homogeneous of degree `b`, and `Q` a product of `LinearCluster` polynomials,
then the `1`-curve map keeps `P` outside `idealExtVar I`. -/
theorem ss12_single_gate_nonvanishing_mod_local {𝕂 : Type*} [Field 𝕂] {r n b : ℕ}
    (I : LocalHomogIdeal 𝕂 r) {Z : MvPolynomial (Fin r) 𝕂}
    (hZ : Z.IsHomogeneous b) (hZnot : Z ∉ I.ideal)
    {c : 𝕂} (hc : c ≠ 0)
    (clusters : List (LinearCluster 𝕂 r n))
    {P : LocalPoly 𝕂 r n}
    (hcong : P - MvPolynomial.C (MvPolynomial.C c * Z) *
      (clusters.map LinearCluster.toLocalPoly).prod ∈ idealExt I.ideal) :
    ss12CurveMap (MvPolynomial (Fin r) 𝕂) n 1 P ∉ idealExtVar I.ideal := by
  let R := MvPolynomial (Fin r) 𝕂
  let Q : LocalPoly 𝕂 r n := (clusters.map LinearCluster.toLocalPoly).prod
  intro hmem
  -- From `hcong` and `hmem`, deduce `C (C c * Z) * ss12CurveMap R n 1 Q ∈ idealExtVar I.ideal`.
  have hdiff : ss12CurveMap R n 1 (P - MvPolynomial.C (MvPolynomial.C c * Z) * Q) ∈
      idealExtVar I.ideal :=
    aeval_mem_idealExtVar (ss12CurveVal R n 1) hcong
  have hprod_mem : MvPolynomial.C (MvPolynomial.C c * Z) * ss12CurveMap R n 1 Q ∈
      idealExtVar I.ideal := by
    have hsub := (idealExtVar I.ideal).sub_mem hmem hdiff
    have hC : ss12CurveMap R n 1 (MvPolynomial.C (MvPolynomial.C c * Z)) =
        MvPolynomial.C (MvPolynomial.C c * Z) := by
      unfold ss12CurveMap; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [map_sub, map_mul, hC] at hsub
    have heq : ss12CurveMap R n 1 P -
        (ss12CurveMap R n 1 P - MvPolynomial.C (MvPolynomial.C c * Z) * ss12CurveMap R n 1 Q) =
        MvPolynomial.C (MvPolynomial.C c * Z) * ss12CurveMap R n 1 Q := sub_sub_cancel _ _
    rwa [heq] at hsub
  -- Pick a `(y, t)`-monomial `μ` where `ss12CurveMap 𝕂 n 1 (evalZZero Q)` has nonzero coefficient!
  have hQ0_ne : ss12CurveMap 𝕂 n 1 (evalZZero Q) ≠ 0 := ss12CurveMap_one_clusters_ne_zero clusters
  have hex_μ : ∃ μ : (Fin 1 ⊕ Fin 1) →₀ ℕ, (ss12CurveMap 𝕂 n 1 (evalZZero Q)).coeff μ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQ0_ne
    ext μ; exact hall μ
  obtain ⟨μ, hμ⟩ := hex_μ
  -- Extract the `μ`-th coefficient in `I.ideal` and take its `z`-degree-`b` homogeneous component!
  have hcoef_mem : (MvPolynomial.C c * Z) * (ss12CurveMap R n 1 Q).coeff μ ∈ I.ideal := by
    have h := hprod_mem μ
    rwa [MvPolynomial.coeff_C_mul] at h
  have hcZ_hom : (MvPolynomial.C c * Z).IsHomogeneous b := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin r) c).mul hZ
  have hcomp_mem : ((MvPolynomial.C c * Z) * (ss12CurveMap R n 1 Q).coeff μ).homogeneousComponent b ∈
      I.ideal := I.isHomog _ hcoef_mem b
  rw [homogeneousComponent_mul_of_isHomogeneous_left hcZ_hom _ b] at hcomp_mem
  simp only [le_refl, ↓reduceIte, Nat.sub_self] at hcomp_mem
  rw [homogeneousComponent_zero_eq_eval_zero] at hcomp_mem
  have heval0 : MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂)) ((ss12CurveMap R n 1 Q).coeff μ) =
      (ss12CurveMap 𝕂 n 1 (evalZZero Q)).coeff μ := by
    have hmap := map_ss12CurveMap (MvPolynomial.eval (fun _ : Fin r => (0 : 𝕂))) n 1 Q
    have h := congr_arg (fun p : MvPolynomial (Fin 1 ⊕ Fin 1) 𝕂 => p.coeff μ) hmap
    rw [MvPolynomial.coeff_map] at h
    exact h
  rw [heval0] at hcomp_mem
  -- Now `(C c * Z) * C ((ss12CurveMap 𝕂 n 1 (evalZZero Q)).coeff μ) ∈ I.ideal` with both scalars ≠ 0!
  let s : 𝕂 := c * (ss12CurveMap 𝕂 n 1 (evalZZero Q)).coeff μ
  have hs : s ≠ 0 := mul_ne_zero hc hμ
  have hsZ : MvPolynomial.C s * Z ∈ I.ideal := by
    have heq : MvPolynomial.C s * Z =
        (MvPolynomial.C c * Z) * MvPolynomial.C ((ss12CurveMap 𝕂 n 1 (evalZZero Q)).coeff μ) := by
      unfold s; rw [map_mul]; ring
    rw [heq]; exact hcomp_mem
  apply hZnot
  have hinv := I.ideal.mul_mem_left (MvPolynomial.C s⁻¹) hsZ
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul] at hinv
  exact hinv

/-! ## Section 3: The Projection-and-Lift Step Over `RatFunc 𝕂` -/

/-- The indeterminate `X` inside the rational function field `RatFunc 𝕂`. -/
noncomputable def ratFuncX (𝕂 : Type*) [Field 𝕂] : RatFunc 𝕂 :=
  algebraMap (Polynomial 𝕂) (RatFunc 𝕂) Polynomial.X

/-- The univariate curve evaluation `p = ∑ i, m.coeffs i * X^i` in `RatFunc 𝕂` is nonzero whenever
`m.coeffs ≠ 0`. -/
theorem ratFunc_curve_eval_ne_zero {𝕂 : Type*} [Field 𝕂] {n : ℕ}
    (m : LinForm 𝕂 n) (hm : m.coeffs ≠ 0) :
    (∑ i : Fin n, algebraMap 𝕂 (RatFunc 𝕂) (m.coeffs i) * (ratFuncX 𝕂) ^ i.val) ≠ 0 := by
  let pPoly : Polynomial 𝕂 := ∑ i : Fin n, Polynomial.C (m.coeffs i) * Polynomial.X ^ i.val
  have hpPoly_ne : pPoly ≠ 0 := by
    have hex : ∃ i₀ : Fin n, m.coeffs i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    intro h0
    have hc := congr_arg (fun p : Polynomial 𝕂 => p.coeff i₀.val) h0
    rw [Polynomial.coeff_zero] at hc
    have hval : pPoly.coeff i₀.val = m.coeffs i₀ := by
      unfold pPoly
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      · intro j _ hji
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : i₀.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
    rw [hval] at hc
    exact hi₀ hc
  have heq : algebraMap (Polynomial 𝕂) (RatFunc 𝕂) pPoly =
      ∑ i : Fin n, algebraMap 𝕂 (RatFunc 𝕂) (m.coeffs i) * (ratFuncX 𝕂) ^ i.val := by
    unfold pPoly ratFuncX
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow]
    rfl
  rw [← heq]
  intro h0
  apply hpPoly_ne
  exact (IsFractionRing.injective (Polynomial 𝕂) (RatFunc 𝕂)) (by rw [h0, map_zero])

-- Helper: image of `m` inside `LocalPoly 𝕂' (r + 1) n`.
private noncomputable def projMPoly {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ}
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) : LocalPoly 𝕂' (r + 1) n :=
  ∑ q : Fin n, MvPolynomial.C (MvPolynomial.C (φ (m.coeffs q))) * MvPolynomial.X q

-- Helper: coordinate values of the projection homomorphism `projTau`.
private noncomputable def projTauVal {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') :
    Fin n → LocalPoly 𝕂' (r + 1) n := fun i =>
  MvPolynomial.C (MvPolynomial.C (T ^ i.val / p) * MvPolynomial.X (Fin.last r)) +
    MvPolynomial.X i -
    MvPolynomial.C (MvPolynomial.C (T ^ i.val / p)) * projMPoly r φ m

-- Helper: the projection homomorphism `τ : LocalPoly 𝕂 r n →+* LocalPoly 𝕂' (r + 1) n`.
private noncomputable def projTau {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') :
    LocalPoly 𝕂 r n →+* LocalPoly 𝕂' (r + 1) n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (LocalHomogIdeal.embedZ φ)) (projTauVal r φ T m p)

/-- Helper: lifted local linear form matching the action of `projTau`. -/
private def projLiftForm {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) (p : 𝕂')
    (L : LocalLinForm 𝕂 r n) : LocalLinForm 𝕂' (r + 1) n :=
  let α : 𝕂' := (∑ i : Fin n, φ (L.uCoeffs i) * T ^ i.val) / p
  { zCoeffs := Fin.lastCases α (fun j => φ (L.zCoeffs j))
    uCoeffs := fun q => φ (L.uCoeffs q) - α * φ (m.coeffs q) }

/-- Helper: `projTau` evaluates on `C f` as `C (embedZ φ f)`. -/
private theorem projTau_C {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') (f : MvPolynomial (Fin r) 𝕂) :
    projTau r φ T m p (MvPolynomial.C f) = MvPolynomial.C (LocalHomogIdeal.embedZ φ f) := by
  unfold projTau; simp

/-- Helper: `projTau` evaluates on `X i` as `projTauVal r φ T m p i`. -/
private theorem projTau_X {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') (i : Fin n) :
    projTau r φ T m p (MvPolynomial.X i) = projTauVal r φ T m p i := by
  unfold projTau; simp

/-- Helper: `projTau` sends any `LocalLinForm` to `projLiftForm`. -/
private theorem projTau_form {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') (L : LocalLinForm 𝕂 r n) :
    projTau r φ T m p L.toLocalPoly = (projLiftForm φ T m p L).toLocalPoly := by
  let α : 𝕂' := (∑ i : Fin n, φ (L.uCoeffs i) * T ^ i.val) / p
  have hα_sum : (∑ i : Fin n, φ (L.uCoeffs i) * (T ^ i.val / p)) = α := by
    unfold α
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => by rw [div_eq_mul_inv, mul_assoc])
  unfold LocalLinForm.toLocalPoly
  rw [map_add, projTau_C, map_sum]
  have hz_eq : LocalHomogIdeal.embedZ φ L.zPart + MvPolynomial.C α * MvPolynomial.X (Fin.last r) =
      (projLiftForm φ T m p L).zPart := by
    unfold LocalLinForm.zPart projLiftForm
    dsimp only
    rw [Fin.sum_univ_castSucc, Fin.lastCases_last]
    congr 1
    change MvPolynomial.rename Fin.castSucc
        (MvPolynomial.map φ (∑ j : Fin r, MvPolynomial.C (L.zCoeffs j) * MvPolynomial.X j)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Fin.lastCases_castSucc, map_mul]
  have hu_sum :
      (∑ i : Fin n,
        projTau r φ T m p
          (MvPolynomial.C (MvPolynomial.C (L.uCoeffs i)) * MvPolynomial.X i)) =
      MvPolynomial.C (MvPolynomial.C α * MvPolynomial.X (Fin.last r)) +
        ∑ q : Fin n,
          MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs q) - α * φ (m.coeffs q))) *
            MvPolynomial.X q := by
    have hterm : ∀ i : Fin n,
        projTau r φ T m p
          (MvPolynomial.C (MvPolynomial.C (L.uCoeffs i)) * MvPolynomial.X i) =
        MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs i) * (T ^ i.val / p)) * MvPolynomial.X (Fin.last r)) +
          MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs i))) * MvPolynomial.X i -
          MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs i) * (T ^ i.val / p))) * projMPoly r φ m := by
      intro i
      rw [map_mul, projTau_C, projTau_X]
      have hembC : LocalHomogIdeal.embedZ φ (MvPolynomial.C (σ := Fin r) (L.uCoeffs i)) =
          MvPolynomial.C (φ (L.uCoeffs i)) := by
        change MvPolynomial.rename Fin.castSucc
            (MvPolynomial.map φ (MvPolynomial.C (σ := Fin r) (L.uCoeffs i))) = _
        simp
      rw [hembC]
      unfold projTauVal
      rw [mul_sub, mul_add]
      have hterm1 : (MvPolynomial.C (σ := Fin n) (MvPolynomial.C (φ (L.uCoeffs i))) :
            LocalPoly 𝕂' (r + 1) n) *
          MvPolynomial.C (MvPolynomial.C (T ^ i.val / p) * MvPolynomial.X (Fin.last r)) =
          MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs i) * (T ^ i.val / p)) *
            MvPolynomial.X (Fin.last r)) := by
        rw [← map_mul, ← mul_assoc, ← map_mul]
      have hterm3 : (MvPolynomial.C (σ := Fin n) (MvPolynomial.C (φ (L.uCoeffs i))) :
            LocalPoly 𝕂' (r + 1) n) *
          (MvPolynomial.C (MvPolynomial.C (T ^ i.val / p)) * projMPoly r φ m) =
          MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs i) * (T ^ i.val / p))) *
            projMPoly r φ m := by
        rw [← mul_assoc, ← map_mul, ← map_mul]
      rw [hterm1, hterm3]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 :
        (∑ i : Fin n, (MvPolynomial.C (σ := Fin n) (MvPolynomial.C (φ (L.uCoeffs i) * (T ^ i.val / p)) *
          MvPolynomial.X (Fin.last r)) : LocalPoly 𝕂' (r + 1) n)) =
        MvPolynomial.C (MvPolynomial.C α * MvPolynomial.X (Fin.last r)) := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum, hα_sum]
    have h3 :
        (∑ i : Fin n, MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs i) * (T ^ i.val / p))) *
          projMPoly r φ m) =
        ∑ q : Fin n, MvPolynomial.C (MvPolynomial.C (α * φ (m.coeffs q))) * MvPolynomial.X q := by
      rw [← Finset.sum_mul, ← map_sum, ← map_sum, hα_sum]
      unfold projMPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [← mul_assoc, ← map_mul, ← map_mul]
    rw [h1, h3]
    have hsub :
        ((∑ i : Fin n, MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs i))) * MvPolynomial.X i) -
          ∑ q : Fin n, MvPolynomial.C (MvPolynomial.C (α * φ (m.coeffs q))) * MvPolynomial.X q :
            LocalPoly 𝕂' (r + 1) n) =
        ∑ q : Fin n, MvPolynomial.C (MvPolynomial.C (φ (L.uCoeffs q) - α * φ (m.coeffs q))) *
          MvPolynomial.X q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [map_sub, map_sub, sub_mul]
    rw [add_sub_assoc, hsub]
  rw [hu_sum, ← add_assoc, ← map_add, hz_eq]
  rfl

/-- Helper: `projTau` sends a `LinearCluster` to `C Qtilde` when `p = ∑ i, φ (m.coeffs i) * T^i ≠ 0`. -/
private theorem projTau_cluster {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (c : LinearCluster 𝕂 r n)
    (hp : (∑ i : Fin n, φ (c.uForm.coeffs i) * T ^ i.val) ≠ 0) :
    projTau r φ T c.uForm (∑ i : Fin n, φ (c.uForm.coeffs i) * T ^ i.val) c.toLocalPoly =
      MvPolynomial.C ((c.zShifts.map (fun h =>
        MvPolynomial.X (Fin.last r) + LocalHomogIdeal.embedZ φ h)).prod) := by
  let p : 𝕂' := ∑ i : Fin n, φ (c.uForm.coeffs i) * T ^ i.val
  have hτ_m : projTau r φ T c.uForm p (MvPolynomial.map MvPolynomial.C c.uForm.toPoly) =
      MvPolynomial.C (MvPolynomial.X (Fin.last r)) := by
    have hform : MvPolynomial.map MvPolynomial.C c.uForm.toPoly =
        (⟨0, c.uForm.coeffs⟩ : LocalLinForm 𝕂 r n).toLocalPoly := by
      rw [LocalLinForm.toLocalPoly_eq_C_add_map]
      simp [LocalLinForm.zPart, LocalLinForm.uPart]
    rw [hform, projTau_form]
    unfold projLiftForm LocalLinForm.toLocalPoly LocalLinForm.zPart
    dsimp only
    have hdivp : (∑ i : Fin n, φ (c.uForm.coeffs i) * T ^ i.val) / p = 1 := div_self hp
    simp only [Pi.zero_apply, map_zero, hdivp, one_mul, sub_self, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [Fin.sum_univ_castSucc, Fin.lastCases_last]
    simp [Fin.lastCases_castSucc]
  unfold LinearCluster.toLocalPoly clusterPoly
  rw [map_list_prod, map_list_prod]
  congr 1
  rw [List.map_map, List.map_map]
  refine List.map_congr_left (fun h _ => ?_)
  dsimp only [Function.comp_apply]
  rw [map_add, hτ_m, projTau_C, ← map_add]
  exact congrArg MvPolynomial.C (add_comm _ _)

-- Helper: `z`-coefficient evaluation map for the right-inverse `projSigma`.
private noncomputable def projSigmaZ {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ}
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) :
    MvPolynomial (Fin (r + 1)) 𝕂' →+* LocalPoly 𝕂' r n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Fin.lastCases (MvPolynomial.map (MvPolynomial.C.comp φ) m.toPoly)
      (fun j => MvPolynomial.C (MvPolynomial.X j)))

-- Helper: right-inverse `σ : LocalPoly 𝕂' (r + 1) n →+* LocalPoly 𝕂' r n` of `projTau`.
private noncomputable def projSigma {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ}
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) :
    LocalPoly 𝕂' (r + 1) n →+* LocalPoly 𝕂' r n :=
  MvPolynomial.eval₂Hom (projSigmaZ r φ m) MvPolynomial.X

/-- Helper: `projSigmaZ` on `embedZ φ f` gives `C (map φ f)`. -/
private theorem projSigmaZ_emb {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n : ℕ}
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) (f : MvPolynomial (Fin r) 𝕂) :
    projSigmaZ r φ m (LocalHomogIdeal.embedZ φ f) = MvPolynomial.C (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hembC : LocalHomogIdeal.embedZ φ (MvPolynomial.C (σ := Fin r) a) = MvPolynomial.C (φ a) := by
      change MvPolynomial.rename Fin.castSucc
          (MvPolynomial.map φ (MvPolynomial.C (σ := Fin r) a)) = _
      simp
    rw [hembC, MvPolynomial.map_C]
    simp [projSigmaZ]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X f₁ j ih₁ =>
    have hembX : LocalHomogIdeal.embedZ φ (MvPolynomial.X j) =
        (MvPolynomial.X j.castSucc : MvPolynomial (Fin (r + 1)) 𝕂') := by
      change MvPolynomial.rename Fin.castSucc (MvPolynomial.map φ (MvPolynomial.X j)) = _
      simp
    rw [map_mul, map_mul, hembX, map_mul, MvPolynomial.map_X, map_mul, ih₁]
    congr 1
    simp [projSigmaZ, Fin.lastCases_castSucc]

/-- Helper: `projSigma` is a left inverse to `projTau` (recovering `mapLocalPoly φ`). -/
private theorem projSigma_tau {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') (P : LocalPoly 𝕂 r n) :
    projSigma r φ m (projTau r φ T m p P) = mapLocalPoly φ P := by
  have hσ_mPoly' : projSigma r φ m (projMPoly r φ m) =
      MvPolynomial.map ((MvPolynomial.C (σ := Fin r)).comp φ) m.toPoly := by
    unfold projMPoly LinForm.toPoly projSigma
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp [projSigmaZ, map_mul]
  induction P using MvPolynomial.induction_on with
  | C f =>
    rw [projTau_C]
    unfold projSigma mapLocalPoly
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, projSigmaZ_emb]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih₁ =>
    rw [map_mul, map_mul, map_mul, ih₁]
    refine congrArg (HMul.hMul _) ?_
    rw [projTau_X]
    unfold projTauVal
    rw [map_sub, map_add, map_mul (projSigma r φ m), hσ_mPoly']
    have h1 : projSigma r φ m
        (MvPolynomial.C (MvPolynomial.C (T ^ i.val / p) * MvPolynomial.X (Fin.last r))) =
        MvPolynomial.C (MvPolynomial.C (T ^ i.val / p)) *
          MvPolynomial.map ((MvPolynomial.C (σ := Fin r)).comp φ) m.toPoly := by
      unfold projSigma
      rw [MvPolynomial.eval₂Hom_C]
      simp [projSigmaZ, map_mul, Fin.lastCases_last]
    have h2 : projSigma r φ m (MvPolynomial.C (MvPolynomial.C (T ^ i.val / p))) =
        MvPolynomial.C (MvPolynomial.C (T ^ i.val / p)) := by
      unfold projSigma; rw [MvPolynomial.eval₂Hom_C]; simp [projSigmaZ]
    have h3 : projSigma r φ m (MvPolynomial.X i) = MvPolynomial.X i := by
      unfold projSigma; simp
    rw [h1, h2, h3, add_sub_cancel_left]
    simp [mapLocalPoly]

-- Helper: `L_prev` polynomial in `MvPolynomial (Fin (k + 1) ⊕ Fin k) (MvPolynomial (Fin r) 𝕂')`.
private noncomputable def projLPrevT {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ} (k : ℕ)
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) :
    MvPolynomial (Fin (k + 1) ⊕ Fin k) (MvPolynomial (Fin r) 𝕂') :=
  ∑ q : Fin n, MvPolynomial.C (MvPolynomial.C (φ (m.coeffs q))) *
    (∑ j : Fin k, MvPolynomial.X (Sum.inl j.castSucc) * MvPolynomial.X (Sum.inr j) ^ q.val)

-- Helper: `L_prev` polynomial in `MvPolynomial (Fin k ⊕ Fin k) (MvPolynomial (Fin (r + 1)) 𝕂')`.
private noncomputable def projLPrevS {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ} (k : ℕ)
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) :
    MvPolynomial (Fin k ⊕ Fin k) (MvPolynomial (Fin (r + 1)) 𝕂') :=
  ∑ q : Fin n, MvPolynomial.C (MvPolynomial.C (φ (m.coeffs q))) *
    (∑ j : Fin k, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) ^ q.val)

-- Helper: evaluation of the last curve parameter `t_k ↦ T`.
private noncomputable def projEvalLastT {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r k : ℕ)
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') :
    MvPolynomial (Fin (k + 1) ⊕ Fin (k + 1)) (MvPolynomial (Fin r) 𝕂) →+*
      MvPolynomial (Fin (k + 1) ⊕ Fin k) (MvPolynomial (Fin r) 𝕂') :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.map φ))
    (Sum.elim
      (fun j => MvPolynomial.X (Sum.inl j))
      (Fin.lastCases (MvPolynomial.C (MvPolynomial.C T)) (fun j => MvPolynomial.X (Sum.inr j))))

-- Helper: `z`-coordinate substitution `θZ` translating `z_r ↦ p * y_k + L_prev_T`.
private noncomputable def projThetaZ {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ} (k : ℕ)
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') :
    MvPolynomial (Fin (r + 1)) 𝕂' →+*
      MvPolynomial (Fin (k + 1) ⊕ Fin k) (MvPolynomial (Fin r) 𝕂') :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Fin.lastCases
      (MvPolynomial.C (MvPolynomial.C p) * MvPolynomial.X (Sum.inl (Fin.last k)) +
        projLPrevT r k φ m)
      (fun j => MvPolynomial.C (MvPolynomial.X j)))

-- Helper: forward map `θ` connecting `ss12CurveMap R' n k (projTau P)` to
-- `projEvalLastT (ss12CurveMap R n (k + 1) P)`.
private noncomputable def projTheta {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ} (k : ℕ)
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') :
    MvPolynomial (Fin k ⊕ Fin k) (MvPolynomial (Fin (r + 1)) 𝕂') →+*
      MvPolynomial (Fin (k + 1) ⊕ Fin k) (MvPolynomial (Fin r) 𝕂') :=
  MvPolynomial.eval₂Hom (projThetaZ r k φ m p)
    (Sum.elim (fun j => MvPolynomial.X (Sum.inl j.castSucc))
      (fun j => MvPolynomial.X (Sum.inr j)))

-- Helper: inverse map `θ_inv` sending `y_k ↦ p⁻¹ * (z_r - L_prev_S)`.
private noncomputable def projThetaInv {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] (r : ℕ) {n : ℕ} (k : ℕ)
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) (p : 𝕂') :
    MvPolynomial (Fin (k + 1) ⊕ Fin k) (MvPolynomial (Fin r) 𝕂') →+*
      MvPolynomial (Fin k ⊕ Fin k) (MvPolynomial (Fin (r + 1)) 𝕂') :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1))).toRingHom)
    (Sum.elim
      (Fin.lastCases
        (MvPolynomial.C (MvPolynomial.C p⁻¹) *
          (MvPolynomial.C (MvPolynomial.X (Fin.last r)) - projLPrevS r k φ m))
        (fun j => MvPolynomial.X (Sum.inl j)))
      (fun j => MvPolynomial.X (Sum.inr j)))

/-- Helper: `projThetaInv` is a left inverse of `projTheta`. -/
private theorem projThetaInv_theta {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n k : ℕ}
    (φ : 𝕂 →+* 𝕂') (m : LinForm 𝕂 n) {p : 𝕂'} (hp : p ≠ 0)
    (F : MvPolynomial (Fin k ⊕ Fin k) (MvPolynomial (Fin (r + 1)) 𝕂')) :
    projThetaInv r k φ m p (projTheta r k φ m p F) = F := by
  have hL : projThetaInv r k φ m p (projLPrevT r k φ m) = projLPrevS r k φ m := by
    unfold projLPrevT projLPrevS projThetaInv
    rw [map_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_sum]
    have hcoeff : MvPolynomial.C ((MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1))).toRingHom
        (MvPolynomial.C (φ (m.coeffs q)))) =
        (MvPolynomial.C (MvPolynomial.C (φ (m.coeffs q))) :
          MvPolynomial (Fin k ⊕ Fin k) (MvPolynomial (Fin (r + 1)) 𝕂')) := by
      change MvPolynomial.C (MvPolynomial.rename Fin.castSucc (MvPolynomial.C (φ (m.coeffs q)))) = _
      rw [MvPolynomial.rename_C]
    have hsum : (∑ x : Fin k, MvPolynomial.eval₂Hom
        (MvPolynomial.C.comp (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1))).toRingHom)
        (Sum.elim
          (Fin.lastCases
            (MvPolynomial.C (MvPolynomial.C p⁻¹) *
              (MvPolynomial.C (MvPolynomial.X (Fin.last r)) - projLPrevS r k φ m))
            (fun j => MvPolynomial.X (Sum.inl j)))
          (fun j => MvPolynomial.X (Sum.inr j)))
        (MvPolynomial.X (Sum.inl x.castSucc) * MvPolynomial.X (Sum.inr x) ^ q.val)) =
        ∑ j : Fin k, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) ^ q.val := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
        Sum.elim_inl, Sum.elim_inr, Fin.lastCases_castSucc]
    rw [hcoeff, hsum]
  induction F using MvPolynomial.induction_on with
  | C f =>
    unfold projTheta
    rw [MvPolynomial.eval₂Hom_C]
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp [projThetaZ, projThetaInv]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X f₁ j ih₁ =>
      rw [map_mul, map_mul, map_mul, ih₁]
      refine congrArg (HMul.hMul _) ?_
      refine Fin.lastCases ?_ ?_ j
      · unfold projThetaZ
        rw [MvPolynomial.eval₂Hom_X', Fin.lastCases_last, map_add, map_mul, hL]
        have hC : projThetaInv r k φ m p (MvPolynomial.C (MvPolynomial.C p)) =
            MvPolynomial.C (MvPolynomial.C p) := by simp [projThetaInv]
        have hY : projThetaInv r k φ m p (MvPolynomial.X (Sum.inl (Fin.last k))) =
            MvPolynomial.C (MvPolynomial.C p⁻¹) *
              (MvPolynomial.C (MvPolynomial.X (Fin.last r)) - projLPrevS r k φ m) := by
          simp [projThetaInv]
        rw [hC, hY, ← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hp, map_one, map_one,
          one_mul, sub_add_cancel]
      · intro j'
        simp [projThetaZ, projThetaInv, Fin.lastCases_castSucc]
  | add F₁ F₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]
  | mul_X F₁ v ih₁ =>
    rw [map_mul, map_mul, ih₁]
    refine congrArg (HMul.hMul _) ?_
    rcases v with j | j
    · simp [projTheta, projThetaInv, Fin.lastCases_castSucc]
    · simp [projTheta, projThetaInv]

/-- Helper: commutativity `projTheta (ss12CurveMap (projTau P)) = projEvalLastT (ss12CurveMap P)`. -/
private theorem projTheta_comm {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n k : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂') (m : LinForm 𝕂 n) {p : 𝕂'} (hp : p ≠ 0)
    (P : LocalPoly 𝕂 r n) :
    projTheta r k φ m p (ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k (projTau r φ T m p P)) =
      projEvalLastT r k φ T (ss12CurveMap (MvPolynomial (Fin r) 𝕂) n (k + 1) P) := by
  have hθ_emb : ∀ f : MvPolynomial (Fin r) 𝕂,
      projThetaZ r k φ m p (LocalHomogIdeal.embedZ φ f) = MvPolynomial.C (MvPolynomial.map φ f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hembC : LocalHomogIdeal.embedZ φ (MvPolynomial.C (σ := Fin r) a) =
          MvPolynomial.C (φ a) := by
        change MvPolynomial.rename Fin.castSucc
            (MvPolynomial.map φ (MvPolynomial.C (σ := Fin r) a)) = _
        simp
      rw [hembC, MvPolynomial.map_C]
      simp [projThetaZ]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X f₁ j ih₁ =>
      have hembX : LocalHomogIdeal.embedZ φ (MvPolynomial.X j) =
          (MvPolynomial.X j.castSucc : MvPolynomial (Fin (r + 1)) 𝕂') := by
        change MvPolynomial.rename Fin.castSucc (MvPolynomial.map φ (MvPolynomial.X j)) = _
        simp
      rw [map_mul, map_mul, hembX, map_mul, MvPolynomial.map_X, map_mul, ih₁]
      congr 1
      simp [projThetaZ, Fin.lastCases_castSucc]
  induction P using MvPolynomial.induction_on with
  | C f =>
    rw [projTau_C]
    have hC1 : ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k
        (MvPolynomial.C (LocalHomogIdeal.embedZ φ f)) =
        MvPolynomial.C (LocalHomogIdeal.embedZ φ f) := by
      unfold ss12CurveMap; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hC2 : ss12CurveMap (MvPolynomial (Fin r) 𝕂) n (k + 1) (MvPolynomial.C f) =
        MvPolynomial.C f := by
      unfold ss12CurveMap; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [hC1, hC2]
    unfold projTheta projEvalLastT
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, hθ_emb]
    rfl
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih₁ =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, ih₁]
    refine congrArg (HMul.hMul _) ?_
    have hLHS : projTheta r k φ m p (ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k
        (projTau r φ T m p (MvPolynomial.X i))) =
        MvPolynomial.C (MvPolynomial.C (T ^ i.val)) * MvPolynomial.X (Sum.inl (Fin.last k)) +
          ∑ j : Fin k, MvPolynomial.X (Sum.inl j.castSucc) * MvPolynomial.X (Sum.inr j) ^ i.val := by
      rw [projTau_X]
      unfold projTauVal
      have hC_curve : ∀ f : MvPolynomial (Fin (r + 1)) 𝕂',
          ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k (MvPolynomial.C f) = MvPolynomial.C f := by
        intro f; unfold ss12CurveMap; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [map_sub, map_add, map_mul (ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k),
        hC_curve, hC_curve, ss12CurveMap_X]
      have hmPoly'_curve : ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k (projMPoly r φ m) =
          projLPrevS r k φ m := by
        unfold projMPoly projLPrevS
        rw [map_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [map_mul, hC_curve, ss12CurveMap_X]
        rfl
      rw [hmPoly'_curve, map_sub, map_add, map_mul (projTheta r k φ m p)]
      have hθ_L : projTheta r k φ m p (projLPrevS r k φ m) = projLPrevT r k φ m := by
        unfold projLPrevS projLPrevT projTheta
        rw [map_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [map_mul, MvPolynomial.eval₂Hom_C, map_sum]
        refine congrArg₂ HMul.hMul (by simp [projThetaZ]) (Finset.sum_congr rfl (fun j _ => by
          simp [map_mul, map_pow]))
      have hθ_C1 : projTheta r k φ m p
          (MvPolynomial.C (MvPolynomial.C (T ^ i.val / p) * MvPolynomial.X (Fin.last r))) =
          MvPolynomial.C (MvPolynomial.C (T ^ i.val / p)) *
            (MvPolynomial.C (MvPolynomial.C p) * MvPolynomial.X (Sum.inl (Fin.last k)) +
              projLPrevT r k φ m) := by
        unfold projTheta
        rw [MvPolynomial.eval₂Hom_C, map_mul]
        simp [projThetaZ, Fin.lastCases_last]
      have hθ_C2 : projTheta r k φ m p (MvPolynomial.C (MvPolynomial.C (T ^ i.val / p))) =
          MvPolynomial.C (MvPolynomial.C (T ^ i.val / p)) := by
        unfold projTheta; rw [MvPolynomial.eval₂Hom_C]; simp [projThetaZ]
      have hθ_val : projTheta r k φ m p (ss12CurveVal (MvPolynomial (Fin (r + 1)) 𝕂') n k i) =
          ∑ j : Fin k, MvPolynomial.X (Sum.inl j.castSucc) * MvPolynomial.X (Sum.inr j) ^ i.val := by
        unfold ss12CurveVal projTheta
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [map_mul, map_pow]
      rw [hθ_C1, hθ_C2, hθ_L, hθ_val, mul_add, ← mul_assoc, ← map_mul, ← map_mul,
        div_mul_cancel₀ _ hp]
      ring
    have hRHS : projEvalLastT r k φ T
        (ss12CurveMap (MvPolynomial (Fin r) 𝕂) n (k + 1) (MvPolynomial.X i)) =
        MvPolynomial.C (MvPolynomial.C (T ^ i.val)) * MvPolynomial.X (Sum.inl (Fin.last k)) +
          ∑ j : Fin k, MvPolynomial.X (Sum.inl j.castSucc) * MvPolynomial.X (Sum.inr j) ^ i.val := by
      rw [ss12CurveMap_X]
      unfold ss12CurveVal projEvalLastT
      rw [map_sum, Fin.sum_univ_castSucc]
      refine (add_comm _ _).trans (congrArg₂ HAdd.hAdd ?_ ?_)
      · rw [map_mul, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
          Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last, ← map_pow, ← map_pow, mul_comm]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_mul, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
          Sum.elim_inl, Sum.elim_inr, Fin.lastCases_castSucc]
    rw [hLHS, hRHS]

/-- Abstract projection-and-lift core over any field extension `φ : 𝕂 →+* 𝕂'` with curve parameter
`T : 𝕂'` such that `p := ∑ i, φ (m.coeffs i) * T^i ≠ 0`. Parameterizing over opaque `𝕂'` avoids
unfolding `RatFunc 𝕂` during typechecking. -/
private theorem projection_lift_step_core {𝕂 𝕂' : Type*} [Field 𝕂] [Field 𝕂'] {r n k d : ℕ}
    (φ : 𝕂 →+* 𝕂') (T : 𝕂')
    (I : LocalHomogIdeal 𝕂 r)
    (c : LinearCluster 𝕂 r n)
    (hp : (∑ i : Fin n, φ (c.uForm.coeffs i) * T ^ i.val) ≠ 0)
    (C : LocalSPSCircuit 𝕂 r n (k + 1) d)
    (hCnot : C.evalLocalPoly ∉ idealExt I.ideal ⊔ Ideal.span {c.toLocalPoly})
    (hlast_dvd : (C.gates (Fin.last k)).toLocalPoly ∈ Ideal.span {c.toLocalPoly})
    (hIH : ∀ (I' : LocalHomogIdeal 𝕂' (r + 1)) (C' : LocalSPSCircuit 𝕂' (r + 1) n k d),
      C'.evalLocalPoly ∉ idealExt I'.ideal →
      ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k C'.evalLocalPoly ∉ idealExtVar I'.ideal) :
    ss12CurveMap (MvPolynomial (Fin r) 𝕂) n (k + 1) C.evalLocalPoly ∉ idealExtVar I.ideal := by
  let p : 𝕂' := ∑ i : Fin n, φ (c.uForm.coeffs i) * T ^ i.val
  let emb := LocalHomogIdeal.embedZ (r := r) φ
  let I_new : LocalHomogIdeal 𝕂' (r + 1) :=
    I.extendByCluster φ c.zShifts c.zShifts_ne c.zShifts_homog
  let Qtilde : MvPolynomial (Fin (r + 1)) 𝕂' :=
    (c.zShifts.map (fun h => MvPolynomial.X (Fin.last r) + emb h)).prod
  have hτ_cluster : projTau r φ T c.uForm p c.toLocalPoly = MvPolynomial.C Qtilde :=
    projTau_cluster φ T c hp
  have hσ_Qtilde : projSigmaZ r φ c.uForm Qtilde = mapLocalPoly φ c.toLocalPoly := by
    have h := congr_arg (projSigma r φ c.uForm) hτ_cluster
    rw [projSigma_tau] at h
    unfold projSigma at h
    rw [MvPolynomial.eval₂Hom_C] at h
    exact h.symm
  have hσ_Inew : ∀ F ∈ idealExt I_new.ideal,
      projSigma r φ c.uForm F ∈
        idealExt (Ideal.map (MvPolynomial.map φ) I.ideal) ⊔
          Ideal.span {mapLocalPoly φ c.toLocalPoly} := by
    intro F hF
    let TargetIdeal : Ideal (LocalPoly 𝕂' r n) :=
      idealExt (Ideal.map (MvPolynomial.map φ) I.ideal) ⊔
        Ideal.span {mapLocalPoly φ c.toLocalPoly}
    have hσZ_mem : ∀ f ∈ I_new.ideal, projSigmaZ r φ c.uForm f ∈ TargetIdeal := by
      intro f hf
      rw [LocalHomogIdeal.extendByCluster_ideal, Submodule.mem_sup] at hf
      rcases hf with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      refine TargetIdeal.add_mem ?_ ?_
      · induction hu using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨y, hy, rfl⟩
          rw [projSigmaZ_emb]
          refine Submodule.mem_sup_left ?_
          rw [C_mem_idealExt_iff]
          exact Ideal.mem_map_of_mem (MvPolynomial.map φ) hy
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact TargetIdeal.add_mem ha hb
        | smul a b _ hb => rw [smul_eq_mul, map_mul]; exact TargetIdeal.mul_mem_left _ hb
      · rw [Ideal.mem_span_singleton] at hv
        rcases hv with ⟨g, rfl⟩
        rw [map_mul, hσ_Qtilde]
        exact TargetIdeal.mul_mem_right _ (Submodule.mem_sup_right (Ideal.subset_span rfl))
    classical
    rw [MvPolynomial.as_sum F, map_sum]
    refine TargetIdeal.sum_mem (fun μ _ => ?_)
    unfold projSigma
    rw [MvPolynomial.eval₂Hom_monomial]
    exact TargetIdeal.mul_mem_right _ (hσZ_mem (F.coeff μ) (hF μ))
  let liftGate : LocalProdGate 𝕂 r n d → LocalProdGate 𝕂' (r + 1) n d := fun g =>
    { scalar := φ g.scalar
      factors := g.factors.map (projLiftForm φ T c.uForm p)
      length_eq := by rw [List.length_map, g.length_eq] }
  have hτ_gate : ∀ g : LocalProdGate 𝕂 r n d,
      projTau r φ T c.uForm p g.toLocalPoly = (liftGate g).toLocalPoly := by
    intro g
    unfold LocalProdGate.toLocalPoly liftGate
    rw [map_mul, projTau_C, map_list_prod]
    congr 1
    · congr 1
      change MvPolynomial.rename Fin.castSucc
          (MvPolynomial.map φ (MvPolynomial.C (σ := Fin r) g.scalar)) = _
      simp
    · rw [List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left (fun L _ => projTau_form φ T c.uForm p L)
  let C' : LocalSPSCircuit 𝕂' (r + 1) n k d :=
    { gates := fun j => liftGate (C.gates j.castSucc) }
  have hτC_split : projTau r φ T c.uForm p C.evalLocalPoly =
      C'.evalLocalPoly + projTau r φ T c.uForm p (C.gates (Fin.last k)).toLocalPoly := by
    unfold LocalSPSCircuit.evalLocalPoly
    rw [map_sum, Fin.sum_univ_castSucc]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hτ_gate (C.gates j.castSucc))
  have hlast_in_Inew :
      projTau r φ T c.uForm p (C.gates (Fin.last k)).toLocalPoly ∈ idealExt I_new.ideal := by
    rw [Ideal.mem_span_singleton] at hlast_dvd
    rcases hlast_dvd with ⟨B, hB⟩
    rw [hB, map_mul, hτ_cluster]
    refine (idealExt I_new.ideal).mul_mem_right _ ?_
    rw [C_mem_idealExt_iff, LocalHomogIdeal.extendByCluster_ideal]
    exact Submodule.mem_sup_right (Ideal.subset_span rfl)
  have hτC_not : projTau r φ T c.uForm p C.evalLocalPoly ∉ idealExt I_new.ideal := by
    intro hmem
    apply hCnot
    exact field_ext_local_ideal_faithful φ I.ideal c.toLocalPoly C.evalLocalPoly
      (projSigma_tau φ T c.uForm p C.evalLocalPoly ▸ hσ_Inew _ hmem)
  have hC'_not : C'.evalLocalPoly ∉ idealExt I_new.ideal := by
    intro hmem
    apply hτC_not
    rw [hτC_split]
    exact (idealExt I_new.ideal).add_mem hmem hlast_in_Inew
  have hIH_res := hIH I_new C' hC'_not
  have hτC_curve_not :
      ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k (projTau r φ T c.uForm p C.evalLocalPoly) ∉
        idealExtVar (Ideal.map emb I.ideal) := by
    intro hmem
    apply hIH_res
    have hIsub : Ideal.map emb I.ideal ≤ I_new.ideal := by
      rw [LocalHomogIdeal.extendByCluster_ideal]; exact le_sup_left
    have hmem_new := idealExtVar_mono hIsub hmem
    have hlast_curve :
        ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k
          ((projTau r φ T c.uForm p) (C.gates (Fin.last k)).toLocalPoly) ∈
          idealExtVar I_new.ideal :=
      aeval_mem_idealExtVar (ss12CurveVal (MvPolynomial (Fin (r + 1)) 𝕂') n k) hlast_in_Inew
    rw [hτC_split, map_add] at hmem_new
    have hsub := (idealExtVar I_new.ideal).sub_mem hmem_new hlast_curve
    rwa [add_sub_cancel_right] at hsub
  intro hmem
  apply hτC_curve_not
  have h1 : projEvalLastT r k φ T
      (ss12CurveMap (MvPolynomial (Fin r) 𝕂) n (k + 1) C.evalLocalPoly) ∈
      idealExtVar (Ideal.map (MvPolynomial.map φ) I.ideal) := by
    refine eval₂Hom_mem_idealExtVar _ (fun x hx => ?_) _ hmem
    intro μ
    rw [RingHom.comp_apply, MvPolynomial.coeff_C]
    split_ifs
    · exact Ideal.mem_map_of_mem (MvPolynomial.map φ) hx
    · exact Ideal.zero_mem _
  rw [← projTheta_comm φ T c.uForm hp C.evalLocalPoly] at h1
  have h2 : projThetaInv r k φ c.uForm p
      (projTheta r k φ c.uForm p
        (ss12CurveMap (MvPolynomial (Fin (r + 1)) 𝕂') n k
          (projTau r φ T c.uForm p C.evalLocalPoly))) ∈
      idealExtVar (Ideal.map emb I.ideal) := by
    refine eval₂Hom_mem_idealExtVar _ (fun x hx => ?_) _ h1
    intro μ
    rw [RingHom.comp_apply, MvPolynomial.coeff_C]
    split_ifs
    · have hcomp : Ideal.map (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1))).toRingHom
          (Ideal.map (MvPolynomial.map φ) I.ideal) = Ideal.map emb I.ideal := by
        rw [Ideal.map_map]; rfl
      rw [← hcomp]
      exact Ideal.mem_map_of_mem _ hx
    · exact Ideal.zero_mem _
  rwa [projThetaInv_theta φ c.uForm hp] at h2

/-! ## Section 4: Main Induction on Top Fan-In `k` and Arbitrary-Field Variable Reduction -/

/-- **Saxena–Seshadhri (2012) Local Inductive Non-Vanishing Theorem:**
For every top fan-in `k`, every field `𝕂` (arbitrary characteristic), every `r, n, d`, every
graded Artinian local ideal `I : LocalHomogIdeal 𝕂 r`, and every local homogeneous `ΣΠΣ(k, d)`
circuit `C`, if `C.evalLocalPoly ∉ idealExt I.ideal`, then applying the `2k`-variable curve map
`ss12CurveMap` keeps `C` outside `idealExtVar I.ideal`. -/
theorem ss12_local_induction :
    ∀ (k : ℕ) {𝕂 : Type*} [Field 𝕂] {r n d : ℕ}
      (I : LocalHomogIdeal 𝕂 r) (C : LocalSPSCircuit 𝕂 r n k d),
      C.evalLocalPoly ∉ idealExt I.ideal →
      ss12CurveMap (MvPolynomial (Fin r) 𝕂) n k C.evalLocalPoly ∉ idealExtVar I.ideal := by
  intro k
  induction k with
  | zero =>
    intro 𝕂 _ r n d I C hnot
    exfalso
    apply hnot
    unfold LocalSPSCircuit.evalLocalPoly
    simp
  | succ k ih =>
    intro 𝕂 _ r n d I C hnot
    let R := MvPolynomial (Fin r) 𝕂
    let C_prev : LocalSPSCircuit 𝕂 r n k d :=
      { gates := fun j => C.gates j.castSucc }
    have hsplit : C.evalLocalPoly = C_prev.evalLocalPoly + (C.gates (Fin.last k)).toLocalPoly := by
      unfold LocalSPSCircuit.evalLocalPoly C_prev
      rw [Fin.sum_univ_castSucc]
    -- Factor the last gate `C.gates (Fin.last k)` into `C Z * ∏ clusters`.
    obtain ⟨b, Z, clusters, hbd, hZ, hdeg_sum, hpair, hgate_eq⟩ :=
      factor_localProdGate (C.gates (Fin.last k))
    let Q : LocalPoly 𝕂 r n := (clusters.map LinearCluster.toLocalPoly).prod
    have hQ_hom : IsTotalHomog (d - b) Q := by
      have hgen : ∀ L : List (LinearCluster 𝕂 r n),
          IsTotalHomog (L.map (fun c => c.zShifts.length)).sum
            (L.map LinearCluster.toLocalPoly).prod := by
        intro L
        induction L with
        | nil =>
          simpa using (isTotalHomog_C_of_isHomogeneous (MvPolynomial.isHomogeneous_C (Fin r) (1 : 𝕂)) :
            IsTotalHomog 0 (1 : LocalPoly 𝕂 r n))
        | cons c tl ihtl =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
          exact isTotalHomog_mul c.isTotalHomog_toLocalPoly ihtl
      rw [← hdeg_sum]
      exact hgen clusters
    -- Case 1: `Z ∈ I.ideal` -> last gate vanishes mod `I`, drop to `k`!
    by_cases hZin : Z ∈ I.ideal
    · have hlast_in : (C.gates (Fin.last k)).toLocalPoly ∈ idealExt I.ideal := by
        rw [hgate_eq]
        exact (idealExt I.ideal).mul_mem_right _ (C_mem_idealExt_iff.mpr hZin)
      have hprev_not : C_prev.evalLocalPoly ∉ idealExt I.ideal := by
        intro hmem; apply hnot; rw [hsplit]; exact (idealExt I.ideal).add_mem hmem hlast_in
      have hprev_curve : ss12CurveMap R n k C_prev.evalLocalPoly ∉ idealExtVar I.ideal :=
        ih I C_prev hprev_not
      apply ss12CurveMap_not_mem_of_pred
      intro hmem
      apply hprev_curve
      have hlast_curve : ss12CurveMap R n k (C.gates (Fin.last k)).toLocalPoly ∈ idealExtVar I.ideal :=
        aeval_mem_idealExtVar (ss12CurveVal R n k) hlast_in
      change ss12CurveMap R n k C.evalLocalPoly ∈ idealExtVar I.ideal at hmem
      rw [hsplit, map_add] at hmem
      have hsub := (idealExtVar I.ideal).sub_mem hmem hlast_curve
      rwa [add_sub_cancel_right] at hsub
    -- Case 2: `Z ∉ I.ideal`. Check whether `C.evalLocalPoly ∈ idealExt (I.ideal ⊔ Ideal.span {Z})`.
    · by_cases hCZ : C.evalLocalPoly ∈ idealExt (n := n) (I.ideal ⊔ Ideal.span {Z})
      · -- Subcase 2b: extract total-homogeneous `C'` of degree `d - b` with `C - C Z * C' ∈ idealExt I`.
        obtain ⟨C', hC'_hom, hC'_cong⟩ :=
          exists_homog_quotient_of_mem_adjoin I hZ hbd C.isTotalHomog_evalLocalPoly hCZ
        let J : LocalHomogIdeal 𝕂 r := I.colonHomog Z b hZ hZin
        by_cases hC'Q : C' ∈ idealExt J.ideal ⊔ Ideal.span {Q}
        · -- Sub-subcase 2b(ii): equal-degree homogeneity gives `C' ≡ lam * Q (mod J)`,
          -- hence `C ≡ lam * Z * Q (mod I)` -> single-gate `k = 1` non-vanishing!
          obtain ⟨lam, hlam⟩ := homog_eq_deg_mem_ideal_imp_scalar J hC'_hom hQ_hom hC'Q
          have hZ_mul_J : ∀ F : LocalPoly 𝕂 r n, F ∈ idealExt J.ideal →
              MvPolynomial.C Z * F ∈ idealExt I.ideal := by
            intro F hF μ
            rw [MvPolynomial.coeff_C_mul, mul_comm]
            exact (LocalHomogIdeal.mem_colon_span_singleton I.ideal Z (F.coeff μ)).mp (hF μ)
          have hC_single :
              C.evalLocalPoly - MvPolynomial.C (MvPolynomial.C lam * Z) * Q ∈ idealExt I.ideal := by
            have h1 := hZ_mul_J _ hlam
            have h2 := (idealExt I.ideal).add_mem hC'_cong h1
            have heq : (C.evalLocalPoly - MvPolynomial.C Z * C') +
                MvPolynomial.C Z * (C' - MvPolynomial.C (MvPolynomial.C lam) * Q) =
                C.evalLocalPoly - MvPolynomial.C (MvPolynomial.C lam * Z) * Q := by
              rw [map_mul]; ring
            rwa [heq] at h2
          have hlam_ne : lam ≠ 0 := by
            intro h0
            apply hnot
            simpa [h0] using hC_single
          exact ss12CurveMap_not_mem_of_one
            (ss12_single_gate_nonvanishing_mod_local I hZ hZin hlam_ne clusters hC_single)
        · -- Sub-subcase 2b(i): Cluster-CRT finds a single cluster `c ∈ clusters` with
          -- `C' ∉ idealExt J ⊔ ⟨c.toLocalPoly⟩`, then monic colon transfer gives
          -- `C ∉ idealExt I ⊔ ⟨c.toLocalPoly⟩`, and `projection_lift_step_core` over `RatFunc 𝕂` finishes!
          have hpair_rel := pairwise_isRelPrime_of_clusters clusters hpair
          have hne_z : ∀ Q₀ ∈ clusters.map LinearCluster.toLocalPoly, evalZZero Q₀ ≠ 0 := by
            intro Q₀ hQ₀
            rw [List.mem_map] at hQ₀
            rcases hQ₀ with ⟨c, _, rfl⟩
            exact c.evalZZero_toLocalPoly_ne_zero
          obtain ⟨Q₀, hQ₀_mem, hQ₀_not⟩ :=
            list_cluster_crt_local J (clusters.map LinearCluster.toLocalPoly) C' hpair_rel hne_z hC'Q
          rw [List.mem_map] at hQ₀_mem
          rcases hQ₀_mem with ⟨c, hc_mem, rfl⟩
          have hZC'_not : MvPolynomial.C Z * C' ∉ idealExt I.ideal ⊔ Ideal.span {c.toLocalPoly} := by
            intro hmem
            exact hQ₀_not (monic_cluster_mul_mem_imp_colon I hZ hZin c.uForm c.uForm_ne
              c.zShifts c.zShifts_ne C' hmem)
          have hC_not_c : C.evalLocalPoly ∉ idealExt I.ideal ⊔ Ideal.span {c.toLocalPoly} := by
            intro hmem
            apply hZC'_not
            have hsub := (idealExt I.ideal ⊔ Ideal.span {c.toLocalPoly}).sub_mem hmem
              (Submodule.mem_sup_left hC'_cong)
            simpa using hsub
          have hlast_dvd : (C.gates (Fin.last k)).toLocalPoly ∈ Ideal.span {c.toLocalPoly} := by
            rw [hgate_eq]
            have hc_dvd_Q : c.toLocalPoly ∣ Q := by
              unfold Q
              exact List.dvd_prod (List.mem_map_of_mem hc_mem)
            rcases hc_dvd_Q with ⟨rest, hrest⟩
            rw [Ideal.mem_span_singleton]
            refine ⟨MvPolynomial.C Z * rest, ?_⟩
            change MvPolynomial.C Z * Q = c.toLocalPoly * (MvPolynomial.C Z * rest)
            rw [hrest]; ring
          exact projection_lift_step_core (algebraMap 𝕂 (RatFunc 𝕂)) (ratFuncX 𝕂)
            I c (ratFunc_curve_eval_ne_zero c.uForm c.uForm_ne) C hC_not_c hlast_dvd
            (fun I' C' h' => ih I' C' h')
      · -- Subcase 2a: `C.evalLocalPoly ∉ idealExt (I ⊔ ⟨Z⟩)`. First show `0 < b`.
        have hb_pos : 0 < b := by
          by_contra hb0
          have hb_eq : b = 0 := by omega
          subst hb_eq
          let z0 : 𝕂 := Z.coeff 0
          have hZ_eq : Z = MvPolynomial.C z0 := by
            have := homogeneousComponent_of_isHomogeneous hZ
            rw [homogeneousComponent_zero_eq_eval_zero, eval_zero_eq_coeff_zero] at this
            exact this.symm
          have hZ0_ne : z0 ≠ 0 := by
            intro h0; apply hZin; rw [hZ_eq, h0, map_zero]; exact I.ideal.zero_mem
          have h1_mem : (1 : R) ∈ I.ideal ⊔ Ideal.span {Z} := by
            refine Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨MvPolynomial.C z0⁻¹, ?_⟩)
            rw [hZ_eq, ← map_mul, mul_inv_cancel₀ hZ0_ne, map_one]
          apply hCZ
          intro μ
          have := (I.ideal ⊔ Ideal.span {Z}).mul_mem_left (C.evalLocalPoly.coeff μ) h1_mem
          simpa using this
        let I₁ : LocalHomogIdeal 𝕂 r := I.adjoinHomog Z b hb_pos hZ
        have hlast_in1 : (C.gates (Fin.last k)).toLocalPoly ∈ idealExt I₁.ideal := by
          rw [hgate_eq]
          refine (idealExt I₁.ideal).mul_mem_right _ ?_
          rw [C_mem_idealExt_iff]
          exact Submodule.mem_sup_right (Ideal.subset_span rfl)
        have hprev_not1 : C_prev.evalLocalPoly ∉ idealExt I₁.ideal := by
          intro hmem; apply hCZ; rw [hsplit]; exact (idealExt I₁.ideal).add_mem hmem hlast_in1
        have hprev_curve1 : ss12CurveMap R n k C_prev.evalLocalPoly ∉ idealExtVar I₁.ideal :=
          ih I₁ C_prev hprev_not1
        apply ss12CurveMap_not_mem_of_pred
        intro hmem
        apply hprev_curve1
        have hIsub : I.ideal ≤ I₁.ideal := le_sup_left
        have hmem1 : ss12CurveMap R n k C.evalLocalPoly ∈ idealExtVar I₁.ideal :=
          idealExtVar_mono hIsub hmem
        have hlast_curve1 : ss12CurveMap R n k (C.gates (Fin.last k)).toLocalPoly ∈
            idealExtVar I₁.ideal :=
          aeval_mem_idealExtVar (ss12CurveVal R n k) hlast_in1
        rw [hsplit, map_add] at hmem1
        have hsub := (idealExtVar I₁.ideal).sub_mem hmem1 hlast_curve1
        rwa [add_sub_cancel_right] at hsub

/-- Embed a homogeneous `SPSCircuit 𝔽 n k d` into a `LocalSPSCircuit 𝔽 0 n k d` with `0` auxiliary
local variables. -/
def SPSCircuit.toLocalZero {𝔽 : Type*} [Field 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d) :
    LocalSPSCircuit 𝔽 0 n k d where
  gates := fun i =>
    { scalar := (C.gates i).scalar
      factors := (List.ofFn (fun j : Fin d =>
        ({ zCoeffs := Fin.elim0, uCoeffs := ((C.gates i).factors j).coeffs } :
          LocalLinForm 𝔽 0 n)))
      length_eq := by simp }

/-- The `0`-local-variable polynomial of `C.toLocalZero` equals `map MvPolynomial.C C.evalPoly`. -/
theorem SPSCircuit.evalLocalPoly_toLocalZero {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) :
    C.toLocalZero.evalLocalPoly = MvPolynomial.map (MvPolynomial.C (σ := Fin 0)) C.evalPoly := by
  unfold LocalSPSCircuit.evalLocalPoly SPSCircuit.evalPoly SPSCircuit.toLocalZero
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold LocalProdGate.toLocalPoly ProdGate.toPoly
  rw [map_mul, MvPolynomial.map_C, map_prod]
  congr 1
  rw [List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  dsimp only [Function.comp_apply]
  rw [LocalLinForm.toLocalPoly_eq_C_add_map]
  have hz0 : ({ zCoeffs := Fin.elim0, uCoeffs := ((C.gates i).factors j).coeffs } :
      LocalLinForm 𝔽 0 n).zPart = 0 := by
    unfold LocalLinForm.zPart; simp
  rw [hz0, map_zero, zero_add]
  rfl

/-- **Saxena–Seshadhri (2012) Homogeneous Arbitrary-Field Variable Reduction:**
For every field `𝔽` (arbitrary characteristic), every `n, k, d : ℕ`, and every nonzero homogeneous
`ΣΠΣ(k, d)` circuit `C`, the `2k`-variable Vandermonde curve map `ss12CurveMap 𝔽 n k` preserves
non-vanishing (`ss12CurveMap 𝔽 n k C.evalPoly ≠ 0`). -/
theorem ss12_homog_curve_preserves_nonzero {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) (hC : ¬ C.IsZero) :
    ss12CurveMap 𝔽 n k C.evalPoly ≠ 0 := by
  have hnot_bot : C.toLocalZero.evalLocalPoly ∉ idealExt (LocalHomogIdeal.bot 𝔽).ideal := by
    rw [LocalHomogIdeal.bot, idealExt_bot, Ideal.mem_bot, C.evalLocalPoly_toLocalZero]
    intro h0
    apply hC
    exact MvPolynomial.map_injective (MvPolynomial.C (σ := Fin 0))
      (MvPolynomial.C_injective (Fin 0) 𝔽) (by rwa [map_zero])
  have hres := ss12_local_induction k (LocalHomogIdeal.bot 𝔽) C.toLocalZero hnot_bot
  intro h0
  apply hres
  rw [C.evalLocalPoly_toLocalZero, ← map_ss12CurveMap (MvPolynomial.C (σ := Fin 0)) n k C.evalPoly,
    h0, map_zero]
  exact (idealExtVar _).zero_mem

/-- **Saxena–Seshadhri (2012) Affine Arbitrary-Field Variable Reduction:**
For every field `𝔽` (arbitrary characteristic), every `n, k, d : ℕ`, and every nonzero affine
`ΣΠΣ(k, d)` circuit `C` (`k ≥ 1`), multiplying the curve image of `C.homogenize` by the homogenizing
coordinate `X₀(y, t) = ∑ j, yⱼ` stays nonzero in `MvPolynomial (Fin k ⊕ Fin k) 𝔽`. -/
theorem ss12_aff_curve_preserves_nonzero {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (hk : 1 ≤ k) (C : AffSPSCircuit 𝔽 n k d) (hC : ¬ C.IsZero) :
    (∑ j : Fin k, MvPolynomial.X (Sum.inl j)) *
      ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly ≠ 0 := by
  have hhom_ne : ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly ≠ 0 :=
    ss12_homog_curve_preserves_nonzero C.homogenize (C.homogenize_ne_zero hC)
  have hsum_ne : (∑ j : Fin k, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k ⊕ Fin k) 𝔽)) ≠ 0 := by
    let j₀ : Fin k := ⟨0, by omega⟩
    intro h0
    have hc := congr_arg (fun p : MvPolynomial (Fin k ⊕ Fin k) 𝔽 =>
      p.coeff (Finsupp.single (Sum.inl j₀) 1)) h0
    rw [MvPolynomial.coeff_sum] at hc
    have hval : (∑ j : Fin k, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin k ⊕ Fin k) 𝔽).coeff
        (Finsupp.single (Sum.inl j₀) 1)) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · rw [MvPolynomial.coeff_X]; simp
      · intro j _ hne
        rw [MvPolynomial.coeff_X]
        have hsing : Finsupp.single (Sum.inl j : Fin k ⊕ Fin k) 1 ≠
            Finsupp.single (Sum.inl j₀ : Fin k ⊕ Fin k) 1 := by
          intro h
          have := congr_arg (fun f : (Fin k ⊕ Fin k) →₀ ℕ => f (Sum.inl j)) h
          simp [hne] at this
        simp [hsing]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
    rw [hval] at hc
    simp at hc
  exact mul_ne_zero hsum_ne hhom_ne

/-! ## Section 5: Exact Individual Degree Bounds and Multivariate Grid Non-Vanishing -/

/-- The individual degree of `ss12CurveVal 𝔽 n k i` in `y_j` (`Sum.inl j`) is at most `1`. -/
theorem degreeOf_ss12CurveVal_inl_le {𝔽 : Type*} [Field 𝔽] (n k : ℕ) (i : Fin n) (j : Fin k) :
    (ss12CurveVal 𝔽 n k i).degreeOf (Sum.inl j) ≤ 1 := by
  unfold ss12CurveVal
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro j' _
  refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
  have h1 : (MvPolynomial.X (Sum.inl j') : MvPolynomial (Fin k ⊕ Fin k) 𝔽).degreeOf (Sum.inl j) ≤ 1 := by
    rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega
  have h2 : ((MvPolynomial.X (Sum.inr j') : MvPolynomial (Fin k ⊕ Fin k) 𝔽) ^ i.val).degreeOf
      (Sum.inl j) = 0 := by
    have hle := MvPolynomial.degreeOf_pow_le (Sum.inl j)
      (MvPolynomial.X (Sum.inr j') : MvPolynomial (Fin k ⊕ Fin k) 𝔽) i.val
    have hX : (MvPolynomial.X (Sum.inr j') : MvPolynomial (Fin k ⊕ Fin k) 𝔽).degreeOf (Sum.inl j) = 0 := by
      rw [MvPolynomial.degreeOf_X]; simp
    rw [hX, mul_zero] at hle
    omega
  omega

/-- The individual degree of `ss12CurveVal 𝔽 n k i` in `t_j` (`Sum.inr j`) is at most `n - 1`. -/
theorem degreeOf_ss12CurveVal_inr_le {𝔽 : Type*} [Field 𝔽] (n k : ℕ) (i : Fin n) (j : Fin k) :
    (ss12CurveVal 𝔽 n k i).degreeOf (Sum.inr j) ≤ n - 1 := by
  unfold ss12CurveVal
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro j' _
  refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
  have h1 : (MvPolynomial.X (Sum.inl j') : MvPolynomial (Fin k ⊕ Fin k) 𝔽).degreeOf (Sum.inr j) = 0 := by
    rw [MvPolynomial.degreeOf_X]; simp
  have h2 : ((MvPolynomial.X (Sum.inr j') : MvPolynomial (Fin k ⊕ Fin k) 𝔽) ^ i.val).degreeOf
      (Sum.inr j) ≤ i.val := by
    refine le_trans (MvPolynomial.degreeOf_pow_le _ _ _) ?_
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> omega
  have hi : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
  omega

/-- General individual-degree bound for `MvPolynomial.aeval f P` when `P` has total degree `≤ d`
and every `f i` has individual degree `≤ D` in variable `v`. -/
theorem degreeOf_aeval_le_of_totalDegree_le {𝔽 σ τ : Type*} [Field 𝔽] [DecidableEq τ]
    (f : σ → MvPolynomial τ 𝔽) (v : τ) (D d : ℕ)
    (hf : ∀ i, (f i).degreeOf v ≤ D)
    {P : MvPolynomial σ 𝔽} (hP : P.totalDegree ≤ d) :
    (MvPolynomial.aeval f P).degreeOf v ≤ d * D := by
  classical
  rw [MvPolynomial.as_sum P, map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro μ hμ
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
  have hC0 : (MvPolynomial.C (P.coeff μ) : MvPolynomial τ 𝔽).degreeOf v = 0 := by
    simp [MvPolynomial.degreeOf_C]
  rw [hC0, zero_add]
  have hprod : (μ.prod fun i e => f i ^ e).degreeOf v ≤ (μ.sum fun _ e => e) * D := by
    rw [Finsupp.prod, Finsupp.sum]
    have hgen : ∀ (s : Finset σ) (g : σ → ℕ),
        (∏ i ∈ s, f i ^ g i).degreeOf v ≤ (∑ i ∈ s, g i) * D := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.degreeOf_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
        refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
        have hpow : (f a ^ g a).degreeOf v ≤ g a * D :=
          le_trans (MvPolynomial.degreeOf_pow_le v (f a) (g a))
            (Nat.mul_le_mul_left (g a) (hf a))
        exact Nat.add_le_add hpow ih
    exact hgen μ.support μ
  have hdeg : (μ.sum fun _ e => e) ≤ d :=
    le_trans (MvPolynomial.le_totalDegree hμ) hP
  exact le_trans hprod (Nat.mul_le_mul_right D hdeg)

/-- Every homogeneous `ΣΠΣ(k, d)` circuit maps under `ss12CurveMap 𝔽 n k` to a polynomial of
individual degree at most `d` in each `y_j`. -/
theorem degreeOf_ss12CurveMap_homog_inl_le {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) (j : Fin k) :
    (ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inl j) ≤ d := by
  unfold ss12CurveMap
  have h := degreeOf_aeval_le_of_totalDegree_le (ss12CurveVal 𝔽 n k) (Sum.inl j) 1 d
    (fun i => degreeOf_ss12CurveVal_inl_le n k i j) C.isHomogeneous_evalPoly.totalDegree_le
  simpa using h

/-- Every homogeneous `ΣΠΣ(k, d)` circuit maps under `ss12CurveMap 𝔽 n k` to a polynomial of
individual degree at most `d * (n - 1)` in each `t_j`. -/
theorem degreeOf_ss12CurveMap_homog_inr_le {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) (j : Fin k) :
    (ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inr j) ≤ d * (n - 1) :=
  degreeOf_aeval_le_of_totalDegree_le (ss12CurveVal 𝔽 n k) (Sum.inr j) (n - 1) d
    (fun i => degreeOf_ss12CurveVal_inr_le n k i j) C.isHomogeneous_evalPoly.totalDegree_le

/-- For an affine `ΣΠΣ(k, d)` circuit `C`, the polynomial
`(∑ j, y_j) * ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly` has individual degree at most `d + 1`
in each `y_j` and at most `d * n` in each `t_j`. -/
theorem degreeOf_ss12CurveMap_aff_bounds {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : AffSPSCircuit 𝔽 n k d) (j : Fin k) :
    ((∑ j' : Fin k, MvPolynomial.X (Sum.inl j')) *
      ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly).degreeOf (Sum.inl j) ≤ d + 1 ∧
    ((∑ j' : Fin k, MvPolynomial.X (Sum.inl j')) *
      ss12CurveMap 𝔽 (n + 1) k C.homogenize.evalPoly).degreeOf (Sum.inr j) ≤ d * n := by
  constructor
  · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have hsum1 : (∑ j' : Fin k, (MvPolynomial.X (Sum.inl j') :
        MvPolynomial (Fin k ⊕ Fin k) 𝔽)).degreeOf (Sum.inl j) ≤ 1 := by
      refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
      rw [Finset.sup_le_iff]
      intro j' _; rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega
    have h2 := degreeOf_ss12CurveMap_homog_inl_le C.homogenize j
    omega
  · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have hsum0 : (∑ j' : Fin k, (MvPolynomial.X (Sum.inl j') :
        MvPolynomial (Fin k ⊕ Fin k) 𝔽)).degreeOf (Sum.inr j) = 0 := by
      have hle : (∑ j' : Fin k, (MvPolynomial.X (Sum.inl j') :
          MvPolynomial (Fin k ⊕ Fin k) 𝔽)).degreeOf (Sum.inr j) ≤ 0 := by
        refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
        rw [Finset.sup_le_iff]
        intro j' _; rw [MvPolynomial.degreeOf_X]; simp
      omega
    have h2 := degreeOf_ss12CurveMap_homog_inr_le C.homogenize j
    simp only [Nat.add_sub_cancel] at h2
    omega

/-- **Per-Variable Grid Non-Vanishing (Combinatorial Nullstellensatz / Alon–Tarsi Grid Lemma):**
Over any field `𝔽`, if a nonzero multivariate polynomial `P : MvPolynomial (Fin m) 𝔽` satisfies
`P.degreeOf i < (S i).card` for every coordinate `i : Fin m`, then there exists a grid point
`x : Fin m → 𝔽` with `∀ i, x i ∈ S i` such that `MvPolynomial.eval x P ≠ 0`. -/
theorem mvPoly_fin_ne_zero_exists_grid_point {𝔽 : Type*} [Field 𝔽] :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) 𝔽) (S : Fin m → Finset 𝔽),
      P ≠ 0 →
      (∀ i : Fin m, P.degreeOf i < (S i).card) →
      ∃ x : Fin m → 𝔽, (∀ i : Fin m, x i ∈ S i) ∧ MvPolynomial.eval x P ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro P S hP _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro h0
    apply hP
    have hC : P = MvPolynomial.C (P.coeff 0) := by
      ext μ
      have hμ : μ = 0 := by ext i; exact Fin.elim0 i
      subst hμ; simp
    rw [hC, MvPolynomial.eval_C] at h0
    rw [hC, h0, map_zero]
  | succ m ih =>
    intro P S hP hdeg
    let Q : Polynomial (MvPolynomial (Fin m) 𝔽) := MvPolynomial.finSuccEquiv 𝔽 m P
    have hQ_ne : Q ≠ 0 := by
      intro h0
      apply hP
      exact (MvPolynomial.finSuccEquiv 𝔽 m).injective (by rwa [map_zero])
    have hQ_deg : Q.natDegree = P.degreeOf 0 := by
      unfold Q
      exact MvPolynomial.natDegree_finSuccEquiv P
    let lead : MvPolynomial (Fin m) 𝔽 := Q.leadingCoeff
    have hlead_ne : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hlead_deg : ∀ j : Fin m, lead.degreeOf j < (S j.succ).card := by
      intro j
      refine lt_of_le_of_lt ?_ (hdeg j.succ)
      have hle := MvPolynomial.degreeOf_coeff_finSuccEquiv P j Q.natDegree
      exact hle
    obtain ⟨x_tail, hx_mem, hx_eval⟩ := ih lead (fun j => S j.succ) hlead_ne hlead_deg
    -- Specialize the tail variables `x_tail` to obtain a nonzero univariate polynomial `q : Polynomial 𝔽`.
    let q : Polynomial 𝔽 := Q.map (MvPolynomial.eval x_tail)
    have hq_ne : q ≠ 0 := by
      intro h0
      apply hx_eval
      have hc := congr_arg (fun f : Polynomial 𝔽 => f.coeff Q.natDegree) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      exact hc
    have hq_deg : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    have hcard : q.natDegree < (S 0).card := lt_of_le_of_lt hq_deg (hQ_deg ▸ hdeg 0)
    -- Since `q ≠ 0` has at most `q.natDegree < (S 0).card` roots, some `a ∈ S 0` has `q.eval a ≠ 0`!
    have hex_a : ∃ a ∈ S 0, q.eval a ≠ 0 := by
      classical
      by_contra hall
      push Not at hall
      have hsub : S 0 ⊆ q.roots.toFinset := by
        intro a ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
        exact hall a ha
      have hle1 : (S 0).card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      have hle2 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
      have hle3 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
      omega
    obtain ⟨a, ha_mem, ha_eval⟩ := hex_a
    refine ⟨Fin.cons a x_tail, fun i => Fin.cases ha_mem hx_mem i, ?_⟩
    have heval_eq : MvPolynomial.eval (Fin.cons a x_tail) P = q.eval a := by
      unfold q Q
      exact MvPolynomial.eval_eq_eval_mv_eval' x_tail a P
    rw [heval_eq]
    exact ha_eval

/-- **Product-Grid Non-Vanishing on `Fin k ⊕ Fin k`:**
If `P : MvPolynomial (Fin k ⊕ Fin k) 𝔽` is nonzero with individual degrees `≤ d_y` in each
`Sum.inl j` and `≤ d_t` in each `Sum.inr j`, and `S_y, S_t : Finset 𝔽` satisfy `d_y < S_y.card`
and `d_t < S_t.card`, then there exist `y : Fin k → 𝔽` in `S_y` and `t : Fin k → 𝔽` in `S_t`
such that `MvPolynomial.eval (Sum.elim y t) P ≠ 0`. -/
theorem mvPoly_ne_zero_exists_grid_point {𝔽 : Type*} [Field 𝔽] {k : ℕ}
    (P : MvPolynomial (Fin k ⊕ Fin k) 𝔽) (d_y d_t : ℕ)
    (S_y S_t : Finset 𝔽)
    (hP : P ≠ 0)
    (hdy : ∀ j : Fin k, P.degreeOf (Sum.inl j) ≤ d_y)
    (hdt : ∀ j : Fin k, P.degreeOf (Sum.inr j) ≤ d_t)
    (hSy : d_y < S_y.card) (hSt : d_t < S_t.card) :
    ∃ (y t : Fin k → 𝔽), (∀ j, y j ∈ S_y) ∧ (∀ j, t j ∈ S_t) ∧
      MvPolynomial.eval (Sum.elim y t) P ≠ 0 := by
  let e : (Fin k ⊕ Fin k) ≃ Fin (k + k) := finSumFinEquiv
  let P' : MvPolynomial (Fin (k + k)) 𝔽 := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := by
    intro h0
    apply hP
    exact MvPolynomial.rename_injective e e.injective (by rwa [map_zero])
  let S : Fin (k + k) → Finset 𝔽 := fun idx =>
    Sum.elim (fun _ => S_y) (fun _ => S_t) (e.symm idx)
  have hdeg' : ∀ idx : Fin (k + k), P'.degreeOf idx < (S idx).card := by
    intro idx
    have hdeg_eq : P'.degreeOf idx = P.degreeOf (e.symm idx) := by
      unfold P'
      have := MvPolynomial.degreeOf_rename_of_injective (p := P) e.injective (e.symm idx)
      simpa using this
    rw [hdeg_eq]
    unfold S
    cases h : e.symm idx with
    | inl j => exact lt_of_le_of_lt (hdy j) hSy
    | inr j => exact lt_of_le_of_lt (hdt j) hSt
  obtain ⟨x, hx_mem, hx_eval⟩ := mvPoly_fin_ne_zero_exists_grid_point (k + k) P' S hP' hdeg'
  refine ⟨fun j => x (e (Sum.inl j)), fun j => x (e (Sum.inr j)), ?_, ?_, ?_⟩
  · intro j
    have h := hx_mem (e (Sum.inl j))
    simpa [S] using h
  · intro j
    have h := hx_mem (e (Sum.inr j))
    simpa [S] using h
  · have hcomp : Sum.elim (fun j => x (e (Sum.inl j))) (fun j => x (e (Sum.inr j))) = x ∘ e := by
      funext v; cases v <;> rfl
    rw [hcomp, ← MvPolynomial.eval_rename]
    exact hx_eval

end PNP.SS12BlackboxPIT
