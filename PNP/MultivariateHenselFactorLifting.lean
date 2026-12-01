/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import PNP.AlgebraicNisanWigdersonHSG
import PNP.MonicShiftAndMultiplicityElimCore
import Mathlib.Algebra.Polynomial.Div

/-!
# Multivariate Linear Hensel Lifting for Monic Coprime Factorizations

This module implements the multivariate Hensel-lifting core of Kaltofen's (*STOC 1986* /
*SICOMP* 1989) and Bürgisser's (*2000*) polynomial-size factoring construction over an
arbitrary characteristic-zero field `[Field F] [CharZero F] [DecidableEq F]`:

1. **Univariate Polynomial Degree-Bounded Arithmetic & Bézout Lifting (`Section 1`):**
   - Defines coefficientwise homogeneous projection `homCompPoly`, `z`-degree truncation
     `truncDegPoly`, and prefix vanishing `VanishesBelowPoly` on `(MvPolynomial (Fin ℓ) F)[Y]`.
   - Precomputes the scalar Bézout quotient/remainder tables `bezoutRemG`, `bezoutQuoG`, and
     `bezoutDeltaH` in `F[Y]` so every Hensel lifting step becomes a fixed `F`-linear combination
     of the error coefficients `E_t.coeff m`, without polynomial division over `MvPolynomial`.
   - Proves the Hensel invariant (`henselPolyIter_invariant`) and exact `D_g`-step convergence
     `henselPolyIter_converges` under continuous `z`-degree truncation `truncDegPoly D_g`.

2. **Shared-Builder `HomogVec` & `PolyHomog` Lifting Circuits (`Section 2`):**
   - Uses parameterized `emitWireLoop` and `emitPolyLoop` combinators to implement Strassen
     homogenized vector addition, subtraction, scalar multiplication, linear combinations, and
     Cauchy convolution (`emitVecAdd`, `emitVecSub`, `emitVecScale`, `emitVecLinComb`,
     `emitVecMul`).
   - Reconstructs the `Y`-coefficients of `F_Y` up to `z`-degree `D_g` from the circuit `C_red`
     via Lagrange interpolation (`poly_eq_lagrange_sum_mvPoly`) and `emitHomogEmbed`, then executes
     `D_g` shared-builder Hensel steps (`emitHenselIter`) with `wireDeg (out i k) ≤ k`.

3. **Variable Lifting & Degree-Preserving Factor Reconstruction (`Section 3`):**
   - Lifts the `ℓ`-variable builder into `AlgBuilder F (ℓ + 1)` without copying gates
     (`AlgBuilder.liftSucc`) and sums only homogeneous components `k ≤ D_g - i` per `Y^i`
     (`finSuccEquiv_coeff_totalDegree_add_le`) so the reconstructed factor circuit `C_gt`
     satisfies `C_gt.formalDegree ≤ g_t.totalDegree` and explicit polynomial gate bound
     `henselFactorGateBound`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MultivariateHenselFactorLifting

open scoped Polynomial BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNisanWigdersonHSG
open PNP.MonicShiftAndMultiplicityElimCore

/-! ## Section 1: Coefficientwise Homogenization & Algebraic Multivariate Hensel Lifting -/

section AlgebraicHensel

/-- Apply `MvPolynomial.homogeneousComponent k` coefficientwise to a polynomial in
`(MvPolynomial (Fin ℓ) R)[Y]`. -/
noncomputable def homCompPoly {R : Type} [CommRing R] {ℓ : Nat} (k : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) : Polynomial (MvPolynomial (Fin ℓ) R) :=
  P.sum fun i c => Polynomial.C (MvPolynomial.homogeneousComponent k c) * Polynomial.X ^ i

/-- Every `Y`-coefficient of `homCompPoly k P` is `MvPolynomial.homogeneousComponent k (P.coeff i)`. -/
@[simp]
theorem coeff_homCompPoly {R : Type} [CommRing R] {ℓ : Nat} (k : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) (i : Nat) :
    (homCompPoly k P).coeff i = MvPolynomial.homogeneousComponent k (P.coeff i) := by
  unfold homCompPoly Polynomial.sum
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ P.support,
      (Polynomial.C (MvPolynomial.homogeneousComponent k (P.coeff j)) * Polynomial.X ^ j).coeff i =
        if i = j then MvPolynomial.homogeneousComponent k (P.coeff i) else 0 := fun j _ => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hi hnot
  · have hc0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hc0, map_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : i ≠ j := fun heq => hi (heq ▸ hj)
    simp [hne]

/-- `homCompPoly k` preserves zero. -/
@[simp]
theorem homCompPoly_zero {R : Type} [CommRing R] {ℓ : Nat} (k : Nat) :
    homCompPoly k (0 : Polynomial (MvPolynomial (Fin ℓ) R)) = 0 := by
  ext i; simp

/-- `homCompPoly k` distributes over addition. -/
theorem homCompPoly_add {R : Type} [CommRing R] {ℓ : Nat} (k : Nat)
    (P Q : Polynomial (MvPolynomial (Fin ℓ) R)) :
    homCompPoly k (P + Q) = homCompPoly k P + homCompPoly k Q := by
  ext i; simp [map_add]

/-- `homCompPoly k` distributes over subtraction. -/
theorem homCompPoly_sub {R : Type} [CommRing R] {ℓ : Nat} (k : Nat)
    (P Q : Polynomial (MvPolynomial (Fin ℓ) R)) :
    homCompPoly k (P - Q) = homCompPoly k P - homCompPoly k Q := by
  ext i; simp [map_sub]

/-- `homCompPoly k` preserves negation. -/
theorem homCompPoly_neg {R : Type} [CommRing R] {ℓ : Nat} (k : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) :
    homCompPoly k (-P) = -homCompPoly k P := by
  ext i; simp

/-- `homCompPoly k` bounds `natDegree`: `(homCompPoly k P).natDegree ≤ P.natDegree`. -/
theorem natDegree_homCompPoly_le {R : Type} [CommRing R] {ℓ : Nat} (k : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) :
    (homCompPoly k P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_homCompPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]

/-- Multiplication by a `z`-constant polynomial `p.map MvPolynomial.C` commutes with `homCompPoly k`
on the left. -/
theorem homCompPoly_mapC_mul {R : Type} [CommRing R] {ℓ : Nat} (k : Nat)
    (p : Polynomial R) (Q : Polynomial (MvPolynomial (Fin ℓ) R)) :
    homCompPoly k (p.map MvPolynomial.C * Q) = p.map MvPolynomial.C * homCompPoly k Q := by
  refine Polynomial.ext fun i => ?_
  rw [coeff_homCompPoly, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [Polynomial.coeff_map, coeff_homCompPoly, MvPolynomial.homogeneousComponent_C_mul]

/-- Apply `truncDeg D` coefficientwise to `(MvPolynomial (Fin ℓ) R)[Y]`. -/
noncomputable def truncDegPoly {R : Type} [CommRing R] {ℓ : Nat} (D : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) : Polynomial (MvPolynomial (Fin ℓ) R) :=
  P.sum fun i c => Polynomial.C (truncDeg D c) * Polynomial.X ^ i

/-- Every `Y`-coefficient of `truncDegPoly D P` is `truncDeg D (P.coeff i)`. -/
@[simp]
theorem coeff_truncDegPoly {R : Type} [CommRing R] {ℓ : Nat} (D : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) (i : Nat) :
    (truncDegPoly D P).coeff i = truncDeg D (P.coeff i) := by
  unfold truncDegPoly Polynomial.sum
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ P.support,
      (Polynomial.C (truncDeg D (P.coeff j)) * Polynomial.X ^ j).coeff i =
        if i = j then truncDeg D (P.coeff i) else 0 := fun j _ => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hi hnot
  · have hc0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hc0]
    have htr0 : truncDeg D (0 : MvPolynomial (Fin ℓ) R) = 0 := by unfold truncDeg; simp
    rw [htr0]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : i ≠ j := fun heq => hi (heq ▸ hj)
    simp [hne]

/-- `truncDeg D` distributes over addition. -/
theorem truncDeg_add {R : Type} [CommRing R] {ℓ : Nat} (D : Nat)
    (a b : MvPolynomial (Fin ℓ) R) : truncDeg D (a + b) = truncDeg D a + truncDeg D b := by
  unfold truncDeg
  simp_rw [map_add]
  exact Finset.sum_add_distrib

/-- `truncDeg D` distributes over subtraction. -/
theorem truncDeg_sub {R : Type} [CommRing R] {ℓ : Nat} (D : Nat)
    (a b : MvPolynomial (Fin ℓ) R) : truncDeg D (a - b) = truncDeg D a - truncDeg D b := by
  unfold truncDeg
  simp only [map_sub, Finset.sum_sub_distrib]

/-- `truncDeg D` commutes with scalar multiplication by `MvPolynomial.C r`. -/
theorem truncDeg_C_mul {R : Type} [CommRing R] {ℓ : Nat} (D : Nat)
    (r : R) (a : MvPolynomial (Fin ℓ) R) :
    truncDeg D (MvPolynomial.C r * a) = MvPolynomial.C r * truncDeg D a := by
  unfold truncDeg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.homogeneousComponent_C_mul]

/-- Every `Y`-coefficient of `truncDegPoly D P` has `z`-total degree at most `D`. -/
theorem totalDegree_coeff_truncDegPoly_le {R : Type} [CommRing R] {ℓ : Nat} (D : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) (i : Nat) :
    ((truncDegPoly D P).coeff i).totalDegree ≤ D := by
  rw [coeff_truncDegPoly]
  unfold truncDeg
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k hk => ?_)
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact le_trans (MvPolynomial.homogeneousComponent_isHomogeneous k _).totalDegree_le hkD

/-- `truncDegPoly D` never increases `Y`-`natDegree`. -/
theorem natDegree_truncDegPoly_le {R : Type} [CommRing R] {ℓ : Nat} (D : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) :
    (truncDegPoly D P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_truncDegPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
  unfold truncDeg; simp

/-- `VanishesBelowPoly t P` means every `Y`-coefficient of `P` vanishes in `z`-degrees `< t`. -/
def VanishesBelowPoly {R : Type} [CommRing R] {ℓ : Nat} (t : Nat)
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) : Prop :=
  ∀ i : Nat, VanishesBelow t (P.coeff i)

/-- Equivalence between coefficientwise `VanishesBelowPoly t P` and `∀ k < t, homCompPoly k P = 0`. -/
theorem vanishesBelowPoly_iff_homCompPoly {R : Type} [CommRing R] {ℓ t : Nat}
    {P : Polynomial (MvPolynomial (Fin ℓ) R)} :
    VanishesBelowPoly t P ↔ ∀ k < t, homCompPoly k P = 0 := by
  constructor
  · intro h k hk
    refine Polynomial.ext fun i => ?_
    rw [coeff_homCompPoly, Polynomial.coeff_zero]
    exact h i k hk
  · intro h i k hk
    have hi := congrArg (fun Q : Polynomial (MvPolynomial (Fin ℓ) R) => Q.coeff i) (h k hk)
    simpa [coeff_homCompPoly] using hi

/-- `VanishesBelowPoly` is closed under addition. -/
theorem vanishesBelowPoly_add {R : Type} [CommRing R] {ℓ t : Nat}
    {P Q : Polynomial (MvPolynomial (Fin ℓ) R)}
    (hP : VanishesBelowPoly t P) (hQ : VanishesBelowPoly t Q) : VanishesBelowPoly t (P + Q) :=
  fun i => by rw [Polynomial.coeff_add]; exact vanishesBelow_add (hP i) (hQ i)

/-- `VanishesBelowPoly` is closed under subtraction. -/
theorem vanishesBelowPoly_sub {R : Type} [CommRing R] {ℓ t : Nat}
    {P Q : Polynomial (MvPolynomial (Fin ℓ) R)}
    (hP : VanishesBelowPoly t P) (hQ : VanishesBelowPoly t Q) : VanishesBelowPoly t (P - Q) :=
  fun i => by rw [Polynomial.coeff_sub]; exact vanishesBelow_sub (hP i) (hQ i)

/-- `VanishesBelowPoly` is monotone downward in `t`. -/
theorem vanishesBelowPoly_mono {R : Type} [CommRing R] {ℓ t₁ t₂ : Nat}
    {P : Polynomial (MvPolynomial (Fin ℓ) R)} (hle : t₁ ≤ t₂) (hP : VanishesBelowPoly t₂ P) :
    VanishesBelowPoly t₁ P := fun i => vanishesBelow_mono hle (hP i)

/-- `VanishesBelowPoly` is additive under polynomial multiplication (`t₁ + t₂`). -/
theorem vanishesBelowPoly_mul {R : Type} [CommRing R] {ℓ t₁ t₂ : Nat}
    {P Q : Polynomial (MvPolynomial (Fin ℓ) R)}
    (hP : VanishesBelowPoly t₁ P) (hQ : VanishesBelowPoly t₂ Q) :
    VanishesBelowPoly (t₁ + t₂) (P * Q) := fun i k hk => by
  rw [Polynomial.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun uv _ => vanishesBelow_mul (hP uv.1) (hQ uv.2) k hk

/-- `P - truncDegPoly D P` always satisfies `VanishesBelowPoly (D + 1)`. -/
theorem vanishesBelowPoly_sub_truncDegPoly {R : Type} [CommRing R] {ℓ D : Nat}
    (P : Polynomial (MvPolynomial (Fin ℓ) R)) :
    VanishesBelowPoly (D + 1) (P - truncDegPoly D P) := fun i => by
  rw [Polynomial.coeff_sub, coeff_truncDegPoly]
  exact vanishesBelow_sub_truncDeg (P.coeff i)

/-- If `P.map (MvPolynomial.eval 0) = q`, then `P - q.map MvPolynomial.C` satisfies
`VanishesBelowPoly 1`. -/
theorem vanishesBelowPoly_one_of_map_eval0 {R : Type} [CommRing R] {ℓ : Nat}
    {P : Polynomial (MvPolynomial (Fin ℓ) R)} {q : Polynomial R}
    (hq : P.map (MvPolynomial.eval 0 : _ →+* R) = q) :
    VanishesBelowPoly 1 (P - q.map MvPolynomial.C) := fun i => by
  rw [Polynomial.coeff_sub, Polynomial.coeff_map]
  apply vanishesBelow_one_of_eval_zero
  have hi := congrArg (fun p : Polynomial R => p.coeff i) hq
  rw [Polynomial.coeff_map, MvPolynomial.eval_zero] at hi
  rw [MvPolynomial.eval_zero, map_sub, MvPolynomial.constantCoeff_C, hi, sub_self]

/-- Monic remainder-cancellation over `(MvPolynomial (Fin ℓ) R)[Y]`: if `G₀` is monic,
`G₀ * R' + W = 0`, and `W = 0 ∨ W.natDegree < G₀.natDegree`, then `R' = 0` and `W = 0`. -/
theorem eq_zero_of_monic_mul_add_lt {R : Type} [CommRing R] [Nontrivial R]
    {G₀ R' W : Polynomial R} (hG0 : G₀.Monic)
    (hdeg : W = 0 ∨ W.natDegree < G₀.natDegree)
    (heq : G₀ * R' + W = 0) : R' = 0 ∧ W = 0 := by
  rcases hdeg with rfl | hlt
  · have hR : R' = 0 := by
      rw [add_zero] at heq
      exact hG0.mul_right_eq_zero_iff.mp heq
    exact ⟨hR, rfl⟩
  · have hR : R' = 0 := by
      by_contra hnz
      have hmul_deg : (G₀ * R').natDegree = G₀.natDegree + R'.natDegree := hG0.natDegree_mul' hnz
      have hneg : G₀ * R' = -W := eq_neg_of_add_eq_zero_left heq
      have hw_deg : (G₀ * R').natDegree = W.natDegree := by rw [hneg, Polynomial.natDegree_neg]
      omega
    refine ⟨hR, ?_⟩
    simpa [hR] using heq

/-- Precomputed `F[Y]` Bézout remainders `(v₀ * X^m) %ₘ g₀`. -/
noncomputable def bezoutRemG {F : Type} [Field F] (g₀ v₀ : Polynomial F) (m : Nat) :
    Polynomial F :=
  (v₀ * Polynomial.X ^ m) %ₘ g₀

/-- Precomputed `F[Y]` Bézout quotients `(v₀ * X^m) /ₘ g₀`. -/
noncomputable def bezoutQuoG {F : Type} [Field F] (g₀ v₀ : Polynomial F) (m : Nat) :
    Polynomial F :=
  (v₀ * Polynomial.X ^ m) /ₘ g₀

/-- Precomputed `F[Y]` complementary update polynomial `u₀ * X^m + ((v₀ * X^m) /ₘ g₀) * h₀`. -/
noncomputable def bezoutDeltaH {F : Type} [Field F] (g₀ h₀ u₀ v₀ : Polynomial F) (m : Nat) :
    Polynomial F :=
  u₀ * Polynomial.X ^ m + bezoutQuoG g₀ v₀ m * h₀

/-- One algebraic Hensel lifting step with continuous `z`-degree truncation `truncDegPoly D`:
given `(G_t, H_t)`, computes `E_t = truncDegPoly D (F_Y - G_t * H_t)` and linearly updates
coefficients `0 .. d_g - 1` of `G` and `0 .. d_h - 1` of `H`, preserving monicity at `d_g, d_h`
and `z`-degree `≤ D`. -/
noncomputable def henselPolyStep {F : Type} [Field F] {ℓ : Nat} (D d_g d_h : Nat)
    (g₀ h₀ u₀ v₀ : Polynomial F) (F_Y G_t H_t : Polynomial (MvPolynomial (Fin ℓ) F)) :
    Polynomial (MvPolynomial (Fin ℓ) F) × Polynomial (MvPolynomial (Fin ℓ) F) :=
  let d_F := d_g + d_h
  let E_t := truncDegPoly D (F_Y - G_t * H_t)
  let deltaG := ∑ m ∈ Finset.range (d_F + 1),
    Polynomial.C (E_t.coeff m) * (bezoutRemG g₀ v₀ m).map MvPolynomial.C
  let deltaHfull := ∑ m ∈ Finset.range (d_F + 1),
    Polynomial.C (E_t.coeff m) * (bezoutDeltaH g₀ h₀ u₀ v₀ m).map MvPolynomial.C
  let deltaH := ∑ j ∈ Finset.range d_h,
    Polynomial.C (deltaHfull.coeff j) * Polynomial.X ^ j
  (truncDegPoly D (G_t + deltaG), truncDegPoly D (H_t + deltaH))

/-- `t`-step iterated algebraic Hensel lifting starting from `(g₀.map C, h₀.map C)`. -/
noncomputable def henselPolyIter {F : Type} [Field F] {ℓ : Nat} (D d_g d_h : Nat)
    (g₀ h₀ u₀ v₀ : Polynomial F) (F_Y : Polynomial (MvPolynomial (Fin ℓ) F)) :
    Nat → Polynomial (MvPolynomial (Fin ℓ) F) × Polynomial (MvPolynomial (Fin ℓ) F)
  | 0 => (g₀.map MvPolynomial.C, h₀.map MvPolynomial.C)
  | t + 1 =>
      let prev := henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ F_Y t
      henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y prev.1 prev.2

/-- Core algebraic invariant of `henselPolyIter`: for all `t ≤ D`, `G_t` and `H_t` remain monic of
degrees `d_g` and `d_h`, every `Y`-coefficient has `z`-totalDegree `≤ D`, and both `G_Y - G_t`
and `H_Y - H_t` satisfy `VanishesBelowPoly (t + 1)`. -/
theorem henselPolyIter_invariant {F : Type} [Field F] {ℓ : Nat}
    (D d_g d_h : Nat) (hdg_pos : 1 ≤ d_g)
    (G_Y H_Y : Polynomial (MvPolynomial (Fin ℓ) F))
    (hg_mon : G_Y.Monic) (hg_deg : G_Y.natDegree = d_g)
    (hh_mon : H_Y.Monic) (hh_deg : H_Y.natDegree = d_h)
    (g₀ h₀ u₀ v₀ : Polynomial F)
    (hg0 : G_Y.map (MvPolynomial.eval 0 : _ →+* F) = g₀)
    (hh0 : H_Y.map (MvPolynomial.eval 0 : _ →+* F) = h₀)
    (hbez : u₀ * g₀ + v₀ * h₀ = 1) :
    ∀ t : Nat, t ≤ D →
      let res := henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) t
      res.1.Monic ∧ res.1.natDegree = d_g ∧
      res.2.Monic ∧ res.2.natDegree = d_h ∧
      (∀ i, (res.1.coeff i).totalDegree ≤ D) ∧
      (∀ j, (res.2.coeff j).totalDegree ≤ D) ∧
      VanishesBelowPoly (t + 1) (G_Y - res.1) ∧
      VanishesBelowPoly (t + 1) (H_Y - res.2) := by
  have hg0_mon : g₀.Monic := by rw [← hg0]; exact hg_mon.map _
  have hg0_deg : g₀.natDegree = d_g := by rw [← hg0, hg_mon.natDegree_map, hg_deg]
  have hh0_mon : h₀.Monic := by rw [← hh0]; exact hh_mon.map _
  have hh0_deg : h₀.natDegree = d_h := by rw [← hh0, hh_mon.natDegree_map, hh_deg]
  have hg0_ne1 : g₀ ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hg0_deg
    omega
  let G₀ : Polynomial (MvPolynomial (Fin ℓ) F) := g₀.map MvPolynomial.C
  let H₀ : Polynomial (MvPolynomial (Fin ℓ) F) := h₀.map MvPolynomial.C
  let U₀ : Polynomial (MvPolynomial (Fin ℓ) F) := u₀.map MvPolynomial.C
  let V₀ : Polynomial (MvPolynomial (Fin ℓ) F) := v₀.map MvPolynomial.C
  have hG0_mon : G₀.Monic := hg0_mon.map _
  have hG0_deg : G₀.natDegree = d_g := by dsimp only [G₀]; rw [hg0_mon.natDegree_map, hg0_deg]
  have hH0_mon : H₀.Monic := hh0_mon.map _
  have hH0_deg : H₀.natDegree = d_h := by dsimp only [H₀]; rw [hh0_mon.natDegree_map, hh0_deg]
  have hG_van1 : VanishesBelowPoly 1 (G_Y - G₀) := vanishesBelowPoly_one_of_map_eval0 hg0
  have hH_van1 : VanishesBelowPoly 1 (H_Y - H₀) := vanishesBelowPoly_one_of_map_eval0 hh0
  have hBez_A : U₀ * G₀ + V₀ * H₀ = 1 := by
    have hmap := congrArg (Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin ℓ) F)) hbez
    simpa [U₀, G₀, V₀, H₀, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using hmap
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨hG0_mon, hG0_deg, hH0_mon, hH0_deg, ?_, ?_, hG_van1, hH_van1⟩
      · intro i
        dsimp only [henselPolyIter, G₀]
        rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
        exact Nat.zero_le D
      · intro j
        dsimp only [henselPolyIter, H₀]
        rw [Polynomial.coeff_map, MvPolynomial.totalDegree_C]
        exact Nat.zero_le D
  | succ t ih =>
      intro htD
      have hih := ih (Nat.le_of_succ_le htD)
      set prev := henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) t
      rcases hih with ⟨hGt_mon, hGt_deg, hHt_mon, hHt_deg, _, _, hG_van, hH_van⟩
      let d_F := d_g + d_h
      let E_t := truncDegPoly D (G_Y * H_Y - prev.1 * prev.2)
      let deltaG := ∑ m ∈ Finset.range (d_F + 1),
        Polynomial.C (E_t.coeff m) * (bezoutRemG g₀ v₀ m).map MvPolynomial.C
      let deltaHfull := ∑ m ∈ Finset.range (d_F + 1),
        Polynomial.C (E_t.coeff m) * (bezoutDeltaH g₀ h₀ u₀ v₀ m).map MvPolynomial.C
      let deltaH := ∑ j ∈ Finset.range d_h,
        Polynomial.C (deltaHfull.coeff j) * Polynomial.X ^ j
      let Q_t := ∑ m ∈ Finset.range (d_F + 1),
        Polynomial.C (E_t.coeff m) * (bezoutQuoG g₀ v₀ m).map MvPolynomial.C
      have hEt_top0 : (G_Y * H_Y - prev.1 * prev.2).coeff d_F = 0 := by
        rw [Polynomial.coeff_sub]
        have h1 : (G_Y * H_Y).coeff d_F = 1 := by
          have hdeg : (G_Y * H_Y).natDegree = d_F := by
            rw [hg_mon.natDegree_mul hh_mon, hg_deg, hh_deg]
          rw [← hdeg]
          exact (hg_mon.mul hh_mon).leadingCoeff
        have h2 : (prev.1 * prev.2).coeff d_F = 1 := by
          have hdeg : (prev.1 * prev.2).natDegree = d_F := by
            rw [hGt_mon.natDegree_mul hHt_mon, hGt_deg, hHt_deg]
          rw [← hdeg]
          exact (hGt_mon.mul hHt_mon).leadingCoeff
        rw [h1, h2, sub_self]
      have hEt_deg_le : (G_Y * H_Y - prev.1 * prev.2).natDegree ≤ d_F := by
        rw [sub_eq_add_neg]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · rw [hg_mon.natDegree_mul hh_mon, hg_deg, hh_deg]
        · rw [Polynomial.natDegree_neg, hGt_mon.natDegree_mul hHt_mon, hGt_deg, hHt_deg]
      have hEt_coeff_ge : ∀ m : Nat, d_F ≤ m → E_t.coeff m = 0 := by
        intro m hm
        rw [coeff_truncDegPoly]
        by_cases hmeq : m = d_F
        · subst hmeq; rw [hEt_top0]; unfold truncDeg; simp
        · have hgt : (G_Y * H_Y - prev.1 * prev.2).natDegree < m := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          unfold truncDeg; simp
      have hEt_sum : E_t = ∑ m ∈ Finset.range (d_F + 1),
          Polynomial.C (E_t.coeff m) * Polynomial.X ^ m := by
        have hlt : E_t.natDegree < d_F + 1 :=
          Nat.lt_succ_of_le (le_trans (natDegree_truncDegPoly_le D _) hEt_deg_le)
        calc E_t = ∑ m ∈ Finset.range (d_F + 1), Polynomial.monomial m (E_t.coeff m) :=
                Polynomial.as_sum_range' E_t (d_F + 1) hlt
          _ = ∑ m ∈ Finset.range (d_F + 1), Polynomial.C (E_t.coeff m) * Polynomial.X ^ m :=
                Finset.sum_congr rfl fun m _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
      have hdeltaG_lt : deltaG = 0 ∨ deltaG.natDegree < d_g := by
        by_cases h0 : deltaG = 0
        · exact Or.inl h0
        · right
          have hle : deltaG.natDegree ≤ d_g - 1 := by
            refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun m _ => ?_)
            refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
            refine le_trans Polynomial.natDegree_map_le ?_
            have hrem_lt : (bezoutRemG g₀ v₀ m).natDegree < d_g := by
              rw [← hg0_deg]
              exact Polynomial.natDegree_modByMonic_lt _ hg0_mon hg0_ne1
            omega
          omega
      have hdeltaG_coeff_ge : ∀ i, d_g ≤ i → deltaG.coeff i = 0 := by
        intro i hi
        rcases hdeltaG_lt with h0 | hlt
        · rw [h0, Polynomial.coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le hlt hi)
      have hdeltaH_lt : deltaH = 0 ∨ deltaH.natDegree < d_h := by
        by_cases h0 : deltaH = 0
        · exact Or.inl h0
        · right
          have hdh_pos : 1 ≤ d_h := by
            by_contra hlt0
            have hdh0 : d_h = 0 := by omega
            apply h0
            simp [deltaH, hdh0]
          have hle : deltaH.natDegree ≤ d_h - 1 := by
            refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
            refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
            refine le_trans (Polynomial.natDegree_X_pow_le j) ?_
            exact Nat.le_pred_of_lt (Finset.mem_range.mp hj)
          omega
      have hdeltaH_coeff_ge : ∀ j, d_h ≤ j → deltaH.coeff j = 0 := by
        intro j hj
        rcases hdeltaH_lt with h0 | hlt
        · rw [h0, Polynomial.coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le hlt hj)
      have hG_next_mon : (truncDegPoly D (prev.1 + deltaG)).Monic ∧
          (truncDegPoly D (prev.1 + deltaG)).natDegree = d_g := by
        have hsum_deg : (prev.1 + deltaG).natDegree = d_g := by
          rcases hdeltaG_lt with h0 | hlt
          · simp [h0, hGt_deg]
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hGt_deg]; exact hlt)]
            exact hGt_deg
        have hGt_top : prev.1.coeff d_g = 1 := by
          simpa [Polynomial.leadingCoeff, hGt_deg] using hGt_mon.leadingCoeff
        have htop1 : (prev.1 + deltaG).coeff d_g = 1 := by
          rw [Polynomial.coeff_add, hdeltaG_coeff_ge d_g (le_refl d_g), add_zero, hGt_top]
        have htop_tr : (truncDegPoly D (prev.1 + deltaG)).coeff d_g = 1 := by
          rw [coeff_truncDegPoly, htop1]
          unfold truncDeg
          rw [Finset.sum_eq_single 0]
          · simp [MvPolynomial.homogeneousComponent_zero]
          · intro k _ hk; exact MvPolynomial.homogeneousComponent_eq_zero k 1 (by simp; omega)
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) hnot
        have hle : (truncDegPoly D (prev.1 + deltaG)).natDegree ≤ d_g := by
          simpa [hsum_deg] using natDegree_truncDegPoly_le D (prev.1 + deltaG)
        have hge : d_g ≤ (truncDegPoly D (prev.1 + deltaG)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [htop_tr]; exact one_ne_zero)
        have heq_deg := le_antisymm hle hge
        exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, heq_deg, htop_tr], heq_deg⟩
      have hH_next_mon : (truncDegPoly D (prev.2 + deltaH)).Monic ∧
          (truncDegPoly D (prev.2 + deltaH)).natDegree = d_h := by
        have hsum_deg : (prev.2 + deltaH).natDegree = d_h := by
          rcases hdeltaH_lt with h0 | hlt
          · simp [h0, hHt_deg]
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hHt_deg]; exact hlt)]
            exact hHt_deg
        have hHt_top : prev.2.coeff d_h = 1 := by
          simpa [Polynomial.leadingCoeff, hHt_deg] using hHt_mon.leadingCoeff
        have htop1 : (prev.2 + deltaH).coeff d_h = 1 := by
          rw [Polynomial.coeff_add, hdeltaH_coeff_ge d_h (le_refl d_h), add_zero, hHt_top]
        have htop_tr : (truncDegPoly D (prev.2 + deltaH)).coeff d_h = 1 := by
          rw [coeff_truncDegPoly, htop1]
          unfold truncDeg
          rw [Finset.sum_eq_single 0]
          · simp [MvPolynomial.homogeneousComponent_zero]
          · intro k _ hk; exact MvPolynomial.homogeneousComponent_eq_zero k 1 (by simp; omega)
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) hnot
        have hle : (truncDegPoly D (prev.2 + deltaH)).natDegree ≤ d_h := by
          simpa [hsum_deg] using natDegree_truncDegPoly_le D (prev.2 + deltaH)
        have hge : d_h ≤ (truncDegPoly D (prev.2 + deltaH)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [htop_tr]; exact one_ne_zero)
        have heq_deg := le_antisymm hle hge
        exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, heq_deg, htop_tr], heq_deg⟩
      have hbez_id : G₀ * Q_t + deltaG = V₀ * E_t := by
        dsimp only [Q_t, deltaG]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        have hterm : ∀ m ∈ Finset.range (d_F + 1),
            G₀ * (Polynomial.C (E_t.coeff m) * (bezoutQuoG g₀ v₀ m).map MvPolynomial.C) +
              Polynomial.C (E_t.coeff m) * (bezoutRemG g₀ v₀ m).map MvPolynomial.C =
            V₀ * (Polynomial.C (E_t.coeff m) * Polynomial.X ^ m) := fun m _ => by
          have hm0 := Polynomial.modByMonic_add_div (v₀ * Polynomial.X ^ m) g₀
          have hmA := congrArg
            (Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin ℓ) F)) hm0
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow] at hmA
          change (bezoutRemG g₀ v₀ m).map MvPolynomial.C +
              G₀ * (bezoutQuoG g₀ v₀ m).map MvPolynomial.C = V₀ * Polynomial.X ^ m at hmA
          calc G₀ * (Polynomial.C (E_t.coeff m) * (bezoutQuoG g₀ v₀ m).map MvPolynomial.C) +
                Polynomial.C (E_t.coeff m) * (bezoutRemG g₀ v₀ m).map MvPolynomial.C
              = Polynomial.C (E_t.coeff m) *
                  ((bezoutRemG g₀ v₀ m).map MvPolynomial.C +
                    G₀ * (bezoutQuoG g₀ v₀ m).map MvPolynomial.C) := by ring
            _ = Polynomial.C (E_t.coeff m) * (V₀ * Polynomial.X ^ m) := by rw [hmA]
            _ = V₀ * (Polynomial.C (E_t.coeff m) * Polynomial.X ^ m) := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hEt_sum]
      have hdeltaH_id : deltaHfull = U₀ * E_t + Q_t * H₀ := by
        dsimp only [deltaHfull, Q_t]
        have hterm : ∀ m ∈ Finset.range (d_F + 1),
            Polynomial.C (E_t.coeff m) * (bezoutDeltaH g₀ h₀ u₀ v₀ m).map MvPolynomial.C =
              U₀ * (Polynomial.C (E_t.coeff m) * Polynomial.X ^ m) +
                (Polynomial.C (E_t.coeff m) * (bezoutQuoG g₀ v₀ m).map MvPolynomial.C) * H₀ :=
          fun m _ => by
            dsimp only [bezoutDeltaH]
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
            change Polynomial.C (E_t.coeff m) *
                (U₀ * Polynomial.X ^ m + (bezoutQuoG g₀ v₀ m).map MvPolynomial.C * H₀) = _
            ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← hEt_sum]
      have hG0_deltaHfull : G₀ * deltaHfull + H₀ * deltaG = E_t := by
        calc G₀ * deltaHfull + H₀ * deltaG
            = G₀ * (U₀ * E_t + Q_t * H₀) + H₀ * deltaG := by rw [hdeltaH_id]
          _ = (U₀ * G₀) * E_t + (G₀ * Q_t + deltaG) * H₀ := by ring
          _ = (1 - V₀ * H₀) * E_t + (V₀ * E_t) * H₀ := by
                rw [show U₀ * G₀ = 1 - V₀ * H₀ from eq_sub_of_add_eq hBez_A, hbez_id]
          _ = E_t := by ring
      have hdeltaH_eq_full : deltaHfull = deltaH := by
        have hmul_coeff : ∀ m, d_F ≤ m → (G₀ * deltaHfull).coeff m = 0 := by
          intro m hm
          have heq_sub : G₀ * deltaHfull = E_t - H₀ * deltaG := eq_sub_of_add_eq hG0_deltaHfull
          rw [heq_sub, Polynomial.coeff_sub, hEt_coeff_ge m hm, zero_sub, neg_eq_zero]
          rcases hdeltaG_lt with h0 | hlt
          · simp [h0]
          · have hdeg_hg : (H₀ * deltaG).natDegree < d_F := by
              have hle := Polynomial.natDegree_mul_le (p := H₀) (q := deltaG)
              rw [hH0_deg] at hle
              omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le hdeg_hg hm)
        have hfull_coeff : ∀ j, d_h ≤ j → deltaHfull.coeff j = 0 := by
          intro j hj
          by_contra hne
          have hnz : deltaHfull ≠ 0 := fun h0 => hne (by simp [h0])
          have hmul_deg : (G₀ * deltaHfull).natDegree = d_g + deltaHfull.natDegree := by
            rw [← hG0_deg]
            exact hG0_mon.natDegree_mul' hnz
          have hj_le : j ≤ deltaHfull.natDegree := Polynomial.le_natDegree_of_ne_zero hne
          have hle_m : d_F ≤ d_g + deltaHfull.natDegree := by omega
          have htop_nz : (G₀ * deltaHfull).coeff (G₀ * deltaHfull).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr (hG0_mon.mul_right_eq_zero_iff.not.mpr hnz)
          rw [hmul_deg] at htop_nz
          exact htop_nz (hmul_coeff _ hle_m)
        have hlt_dh : deltaHfull = 0 ∨ deltaHfull.natDegree < d_h := by
          by_cases h0 : deltaHfull = 0
          · exact Or.inl h0
          · right
            by_contra hge
            have hge' : d_h ≤ deltaHfull.natDegree := by omega
            exact (Polynomial.leadingCoeff_ne_zero.mpr h0) (hfull_coeff _ hge')
        dsimp only [deltaH]
        rcases hlt_dh with h0 | hlt
        · simp only [h0, Polynomial.coeff_zero, Polynomial.C_0, zero_mul, Finset.sum_const_zero]
        · calc deltaHfull = ∑ j ∈ Finset.range d_h, Polynomial.monomial j (deltaHfull.coeff j) :=
                  Polynomial.as_sum_range' deltaHfull d_h hlt
            _ = ∑ j ∈ Finset.range d_h, Polynomial.C (deltaHfull.coeff j) * Polynomial.X ^ j :=
                  Finset.sum_congr rfl fun j _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
      have hG0_deltaH : G₀ * deltaH + H₀ * deltaG = E_t := by
        rw [← hdeltaH_eq_full]; exact hG0_deltaHfull
      have hGt_sub_G0 : VanishesBelowPoly 1 (prev.1 - G₀) := by
        rw [show prev.1 - G₀ = (G_Y - G₀) - (G_Y - prev.1) by ring]
        exact vanishesBelowPoly_sub hG_van1 (vanishesBelowPoly_mono (by omega) hG_van)
      have herr_XY : VanishesBelowPoly (t + 2)
          ((G_Y * H_Y - prev.1 * prev.2) - ((G_Y - prev.1) * H₀ + G₀ * (H_Y - prev.2))) := by
        rw [show (G_Y * H_Y - prev.1 * prev.2) - ((G_Y - prev.1) * H₀ + G₀ * (H_Y - prev.2)) =
            (G_Y - prev.1) * (H_Y - H₀) + (prev.1 - G₀) * (H_Y - prev.2) by ring]
        refine vanishesBelowPoly_add ?_ ?_
        · exact vanishesBelowPoly_mono (by omega : t + 2 ≤ (t + 1) + 1)
            (vanishesBelowPoly_mul hG_van hH_van1)
        · exact vanishesBelowPoly_mono (by omega : t + 2 ≤ 1 + (t + 1))
            (vanishesBelowPoly_mul hGt_sub_G0 hH_van)
      have herr_truncE : VanishesBelowPoly (t + 2) ((G_Y * H_Y - prev.1 * prev.2) - E_t) :=
        vanishesBelowPoly_mono (by omega) (vanishesBelowPoly_sub_truncDegPoly _)
      have hR_van : VanishesBelowPoly (t + 2)
          (G₀ * ((H_Y - prev.2) - deltaH) + H₀ * ((G_Y - prev.1) - deltaG)) := by
        rw [show G₀ * ((H_Y - prev.2) - deltaH) + H₀ * ((G_Y - prev.1) - deltaG) =
            ((G_Y * H_Y - prev.1 * prev.2) - E_t) -
              ((G_Y * H_Y - prev.1 * prev.2) - ((G_Y - prev.1) * H₀ + G₀ * (H_Y - prev.2))) by
          rw [← hG0_deltaH]; ring]
        exact vanishesBelowPoly_sub herr_truncE herr_XY
      let dG_err := (G_Y - prev.1) - deltaG
      let dH_err := (H_Y - prev.2) - deltaH
      have hdG_deg : dG_err = 0 ∨ dG_err.natDegree < d_g := by
        by_cases h0 : dG_err = 0
        · exact Or.inl h0
        · right
          have hcoeff_ge : ∀ i, d_g ≤ i → dG_err.coeff i = 0 := fun i hi => by
            dsimp only [dG_err]
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hdeltaG_coeff_ge i hi, sub_zero]
            by_cases hieq : i = d_g
            · rw [hieq]
              have h1 : G_Y.coeff d_g = 1 := by
                simpa [Polynomial.leadingCoeff, hg_deg] using hg_mon.leadingCoeff
              have h2 : prev.1.coeff d_g = 1 := by
                simpa [Polynomial.leadingCoeff, hGt_deg] using hGt_mon.leadingCoeff
              rw [h1, h2, sub_self]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
          by_contra hge
          have hge' : d_g ≤ dG_err.natDegree := by omega
          exact (Polynomial.leadingCoeff_ne_zero.mpr h0) (hcoeff_ge _ hge')
      have hdH_deg : dH_err = 0 ∨ dH_err.natDegree < d_h := by
        by_cases h0 : dH_err = 0
        · exact Or.inl h0
        · right
          have hcoeff_ge : ∀ j, d_h ≤ j → dH_err.coeff j = 0 := fun j hj => by
            dsimp only [dH_err]
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hdeltaH_coeff_ge j hj, sub_zero]
            by_cases hjeq : j = d_h
            · rw [hjeq]
              have h1 : H_Y.coeff d_h = 1 := by
                simpa [Polynomial.leadingCoeff, hh_deg] using hh_mon.leadingCoeff
              have h2 : prev.2.coeff d_h = 1 := by
                simpa [Polynomial.leadingCoeff, hHt_deg] using hHt_mon.leadingCoeff
              rw [h1, h2, sub_self]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
          by_contra hge
          have hge' : d_h ≤ dH_err.natDegree := by omega
          exact (Polynomial.leadingCoeff_ne_zero.mpr h0) (hcoeff_ge _ hge')
      have hdG_van : VanishesBelowPoly (t + 2) dG_err := by
        have hV0_id : G₀ * (V₀ * dH_err - U₀ * dG_err) + dG_err =
            V₀ * (G₀ * dH_err + H₀ * dG_err) := by
          calc G₀ * (V₀ * dH_err - U₀ * dG_err) + dG_err
              = V₀ * (G₀ * dH_err) + (1 - U₀ * G₀) * dG_err := by ring
            _ = V₀ * (G₀ * dH_err) + (V₀ * H₀) * dG_err := by
                  rw [show 1 - U₀ * G₀ = V₀ * H₀ from (eq_sub_of_add_eq' hBez_A).symm]
            _ = V₀ * (G₀ * dH_err + H₀ * dG_err) := by ring
        rw [vanishesBelowPoly_iff_homCompPoly]
        intro k hk
        have hR0 : homCompPoly k (G₀ * dH_err + H₀ * dG_err) = 0 :=
          vanishesBelowPoly_iff_homCompPoly.mp hR_van k hk
        have hcomp := congrArg (homCompPoly k) hV0_id
        rw [homCompPoly_add, show G₀ = g₀.map MvPolynomial.C from rfl, homCompPoly_mapC_mul,
          show V₀ = v₀.map MvPolynomial.C from rfl, homCompPoly_mapC_mul, hR0, mul_zero] at hcomp
        have hdeg_hom : homCompPoly k dG_err = 0 ∨
            (homCompPoly k dG_err).natDegree < G₀.natDegree := by
          rcases hdG_deg with h0 | hlt
          · left; simp [h0]
          · right
            refine lt_of_le_of_lt (natDegree_homCompPoly_le k dG_err) ?_
            rw [hG0_deg]; exact hlt
        exact (eq_zero_of_monic_mul_add_lt hG0_mon hdeg_hom hcomp).2
      have hdH_van : VanishesBelowPoly (t + 2) dH_err := by
        by_cases hdh0 : d_h = 0
        · have hdH0 : dH_err = 0 := by
            rcases hdH_deg with h0 | hlt
            · exact h0
            · omega
          intro j k _; rw [hdH0, Polynomial.coeff_zero, map_zero]
        · have hU0_id : H₀ * (U₀ * dG_err - V₀ * dH_err) + dH_err =
              U₀ * (G₀ * dH_err + H₀ * dG_err) := by
            calc H₀ * (U₀ * dG_err - V₀ * dH_err) + dH_err
                = U₀ * (H₀ * dG_err) + (1 - V₀ * H₀) * dH_err := by ring
              _ = U₀ * (H₀ * dG_err) + (U₀ * G₀) * dH_err := by
                    rw [show 1 - V₀ * H₀ = U₀ * G₀ from (eq_sub_of_add_eq hBez_A).symm]
              _ = U₀ * (G₀ * dH_err + H₀ * dG_err) := by ring
          rw [vanishesBelowPoly_iff_homCompPoly]
          intro k hk
          have hR0 : homCompPoly k (G₀ * dH_err + H₀ * dG_err) = 0 :=
            vanishesBelowPoly_iff_homCompPoly.mp hR_van k hk
          have hcomp := congrArg (homCompPoly k) hU0_id
          rw [homCompPoly_add, show H₀ = h₀.map MvPolynomial.C from rfl, homCompPoly_mapC_mul,
            show U₀ = u₀.map MvPolynomial.C from rfl, homCompPoly_mapC_mul, hR0, mul_zero] at hcomp
          have hdeg_hom : homCompPoly k dH_err = 0 ∨
              (homCompPoly k dH_err).natDegree < H₀.natDegree := by
            rcases hdH_deg with h0 | hlt
            · left; simp [h0]
            · right
              refine lt_of_le_of_lt (natDegree_homCompPoly_le k dH_err) ?_
              rw [hH0_deg]; exact hlt
          exact (eq_zero_of_monic_mul_add_lt hH0_mon hdeg_hom hcomp).2
      have hG_final_van : VanishesBelowPoly (t + 2) (G_Y - truncDegPoly D (prev.1 + deltaG)) := by
        rw [show G_Y - truncDegPoly D (prev.1 + deltaG) =
            dG_err + ((prev.1 + deltaG) - truncDegPoly D (prev.1 + deltaG)) by
          dsimp only [dG_err]; ring]
        exact vanishesBelowPoly_add hdG_van
          (vanishesBelowPoly_mono (by omega) (vanishesBelowPoly_sub_truncDegPoly _))
      have hH_final_van : VanishesBelowPoly (t + 2) (H_Y - truncDegPoly D (prev.2 + deltaH)) := by
        rw [show H_Y - truncDegPoly D (prev.2 + deltaH) =
            dH_err + ((prev.2 + deltaH) - truncDegPoly D (prev.2 + deltaH)) by
          dsimp only [dH_err]; ring]
        exact vanishesBelowPoly_add hdH_van
          (vanishesBelowPoly_mono (by omega) (vanishesBelowPoly_sub_truncDegPoly _))
      refine ⟨hG_next_mon.1, hG_next_mon.2, hH_next_mon.1, hH_next_mon.2, ?_, ?_,
        hG_final_van, hH_final_van⟩
      · intro i; exact totalDegree_coeff_truncDegPoly_le D _ i
      · intro j; exact totalDegree_coeff_truncDegPoly_le D _ j

/-- **Exact Multivariate Hensel Convergence (`henselPolyIter_converges`):**
After `D` steps, `(henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) D).1 = G_Y` whenever every
`Y`-coefficient of `G_Y` has `z`-total degree at most `D`, `G_Y, H_Y` are monic of degrees
`d_g, d_h`, and the `z = 0` specializations `g₀, h₀` satisfy `u₀ * g₀ + v₀ * h₀ = 1`. -/
theorem henselPolyIter_converges {F : Type} [Field F] {ℓ : Nat}
    (D d_g d_h : Nat) (hdg_pos : 1 ≤ d_g)
    (G_Y H_Y : Polynomial (MvPolynomial (Fin ℓ) F))
    (hg_mon : G_Y.Monic) (hg_deg : G_Y.natDegree = d_g)
    (hh_mon : H_Y.Monic) (hh_deg : H_Y.natDegree = d_h)
    (hg_zdeg : ∀ i, (G_Y.coeff i).totalDegree ≤ D)
    (g₀ h₀ u₀ v₀ : Polynomial F)
    (hg0 : G_Y.map (MvPolynomial.eval 0 : _ →+* F) = g₀)
    (hh0 : H_Y.map (MvPolynomial.eval 0 : _ →+* F) = h₀)
    (hbez : u₀ * g₀ + v₀ * h₀ = 1) :
    (henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) D).1 = G_Y := by
  have hinv := henselPolyIter_invariant D d_g d_h hdg_pos G_Y H_Y hg_mon hg_deg hh_mon hh_deg
    g₀ h₀ u₀ v₀ hg0 hh0 hbez D (le_refl D)
  refine Polynomial.ext fun i => ?_
  symm
  exact eq_of_vanishesBelow_of_deg_le (hg_zdeg i) (hinv.2.2.2.2.1 i)
    (by simpa [Polynomial.coeff_sub] using hinv.2.2.2.2.2.2.1 i)

end AlgebraicHensel

/-! ## Section 2: Shared-Builder `HomogVec` & `PolyHomog` Lifting Circuits -/

section HomogPolyCircuits

/-- Representation invariant for a `HomogVec D` wire tuple computing `truncDeg D p`. -/
def HomogVecRep {F : Type} [CommRing F] {ℓ D : Nat}
    (b : AlgBuilder F ℓ) (v : HomogVec D) (p : MvPolynomial (Fin ℓ) F) : Prop :=
  (∀ k : Fin (D + 1), v k < b.gates.length) ∧
  (∀ k : Fin (D + 1), b.evalWire MvPolynomial.C MvPolynomial.X (v k) =
    MvPolynomial.homogeneousComponent k.val p) ∧
  (∀ k : Fin (D + 1), b.wireDeg (v k) ≤ k.val)

/-- `HomogVecRep` is preserved under any builder extension `b.IsPrefix b'`. -/
theorem HomogVecRep.mono {F : Type} [CommRing F] {ℓ D : Nat}
    {b b' : AlgBuilder F ℓ} (hp : b.IsPrefix b') {v : HomogVec D}
    {p : MvPolynomial (Fin ℓ) F} (hrep : HomogVecRep b v p) :
    HomogVecRep b' v p :=
  ⟨fun k => Nat.lt_of_lt_of_le (hrep.1 k) hp.length_le,
   fun k => by rw [hp.evalWire_eq (hrep.1 k)]; exact hrep.2.1 k,
   fun k => by rw [hp.wireDeg_eq (hrep.1 k)]; exact hrep.2.2 k⟩

/-- Replacing `p` by `truncDeg D p` preserves `HomogVecRep` since every `k ≤ D` agrees. -/
theorem HomogVecRep.of_truncDeg {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} {v : HomogVec D} {p : MvPolynomial (Fin ℓ) F}
    (hrep : HomogVecRep b v p) : HomogVecRep b v (truncDeg D p) :=
  ⟨hrep.1,
   fun k => by
     have hk : k.val ≤ D := Nat.lt_succ_iff.mp k.isLt
     rw [homogeneousComponent_truncDeg]
     simp only [hk, ↓reduceIte]
     exact hrep.2.1 k,
   hrep.2.2⟩

/-- Zero `HomogVec D` represents `0` on any seeded builder with `0` extra gates. -/
theorem zeroHomogVec_rep {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) :
    HomogVecRep b (zeroHomogVec D) 0 := by
  have hb := hs.base_wires MvPolynomial.C MvPolynomial.X
  refine ⟨fun _ => by change 0 < b.gates.length; omega, fun k => ?_, fun _ => ?_⟩
  · change b.evalWire MvPolynomial.C MvPolynomial.X 0 = _
    rw [hb.2.1, map_zero]
  · change b.wireDeg 0 ≤ _
    rw [hb.2.2.2.2.1]; exact Nat.zero_le _

/-- Emit a constant `MvPolynomial.C c` as a `HomogVec D` in `1` gate. -/
def emitVecConst {F : Type} {ℓ : Nat} (D : Nat) (b : AlgBuilder F ℓ) (c : F) :
    AlgBuilder F ℓ × HomogVec D :=
  let s := b.emitConst c
  (s.1, fun k => if k.val = 0 then s.2 else 0)

/-- Exact specification of `emitVecConst`. -/
theorem emitVecConst_spec {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) (c : F) :
    let res := emitVecConst D b c
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 1 ∧
    HomogVecRep res.1 res.2 (MvPolynomial.C c) := by
  have h1 := b.emitConst_spec c MvPolynomial.C MvPolynomial.X
  have hb := (hs.mono h1.1).base_wires MvPolynomial.C MvPolynomial.X
  refine ⟨h1.1, by simp [emitVecConst, h1.2.1], ?_, ?_, ?_⟩
  · intro k
    dsimp only [emitVecConst]
    split_ifs
    · exact h1.2.2.1
    · omega
  · intro k
    dsimp only [emitVecConst]
    split_ifs with hk0
    · rw [hk0, h1.2.2.2.1, MvPolynomial.homogeneousComponent_zero, MvPolynomial.coeff_C]
      simp only [↓reduceIte]
    · rw [hb.2.1]; symm
      exact MvPolynomial.homogeneousComponent_eq_zero k.val _
        (by rw [MvPolynomial.totalDegree_C]; omega)
  · intro k
    dsimp only [emitVecConst]
    split_ifs
    · rw [h1.2.2.2.2]; exact Nat.zero_le _
    · rw [hb.2.2.2.2.1]; exact Nat.zero_le _

/-- Parameterized loop building a wire tuple `Fin n → Nat` over `0 .. m - 1` on a shared
`AlgBuilder F ℓ`. -/
def emitWireLoop {F : Type} {ℓ : Nat} (n : Nat)
    (step : AlgBuilder F ℓ → Fin n → AlgBuilder F ℓ × Nat) :
    Nat → AlgBuilder F ℓ → AlgBuilder F ℓ × (Nat → Nat)
  | 0, b => (b, fun _ => 0)
  | m + 1, b =>
      if hm : m < n then
        let prev := emitWireLoop n step m b
        let curr := step prev.1 ⟨m, hm⟩
        (curr.1, fun i => if i = m then curr.2 else prev.2 i)
      else emitWireLoop n step m b

/-- Generic invariant for `emitWireLoop`. -/
theorem emitWireLoop_spec {F : Type} [CommRing F] {ℓ : Nat} (n : Nat)
    (step : AlgBuilder F ℓ → Fin n → AlgBuilder F ℓ × Nat)
    (cost : Nat) (target : Fin n → MvPolynomial (Fin ℓ) F) (degBound : Fin n → Nat)
    (b : AlgBuilder F ℓ) (_hs : b.Seeded)
    (hstep : ∀ b' : AlgBuilder F ℓ, b.IsPrefix b' → ∀ k : Fin n,
      let res := step b' k
      b'.IsPrefix res.1 ∧
      res.1.gates.length ≤ b'.gates.length + cost ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire MvPolynomial.C MvPolynomial.X res.2 = target k ∧
      res.1.wireDeg res.2 ≤ degBound k) :
    ∀ m : Nat, m ≤ n →
      let res := emitWireLoop n step m b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + m * cost ∧
      (∀ k : Fin n, k.val < m →
        res.2 k.val < res.1.gates.length ∧
        res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 k.val) = target k ∧
        res.1.wireDeg (res.2 k.val) ≤ degBound k) := by
  intro m hmn
  induction m with
  | zero =>
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitWireLoop], fun k hk => by omega⟩
  | succ m ih =>
      have hm_lt : m < n := hmn
      rcases ih (Nat.le_of_lt hm_lt) with ⟨hpre_p, hlen_p, hk_p⟩
      set prev := emitWireLoop n step m b
      have hc := hstep prev.1 hpre_p ⟨m, hm_lt⟩
      set curr := step prev.1 ⟨m, hm_lt⟩
      have hpre : b.IsPrefix curr.1 := hpre_p.trans hc.1
      have hdef : emitWireLoop n step (m + 1) b =
          (curr.1, fun i => if i = m then curr.2 else prev.2 i) := by
        simp [emitWireLoop, hm_lt, prev, curr]
      rw [hdef]
      dsimp only
      refine ⟨hpre, ?_, ?_⟩
      · have h1 : curr.1.gates.length ≤ prev.1.gates.length + cost := hc.2.1
        rw [Nat.succ_mul]
        omega
      · intro k hk
        by_cases hkm : k.val = m
        · have hkeq : k = ⟨m, hm_lt⟩ := Fin.ext hkm
          subst hkeq
          simp only [↓reduceIte]
          exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
        · have hlt : k.val < m := by omega
          simp only [hkm, ↓reduceIte]
          have hpm := hk_p k hlt
          refine ⟨Nat.lt_of_lt_of_le hpm.1 hc.1.length_le, ?_, ?_⟩
          · rw [hc.1.evalWire_eq hpm.1]; exact hpm.2.1
          · rw [hc.1.wireDeg_eq hpm.1]; exact hpm.2.2

/-- Emit homogeneous componentwise sum of two `HomogVec D` tuples in `D + 1` gates. -/
def emitVecAdd {F : Type} {ℓ D : Nat} (b : AlgBuilder F ℓ) (v₁ v₂ : HomogVec D) :
    AlgBuilder F ℓ × HomogVec D :=
  let res := emitWireLoop (D + 1) (fun b' k => b'.emitAdd (v₁ k) (v₂ k)) (D + 1) b
  (res.1, fun k => res.2 k.val)

/-- Exact specification of `emitVecAdd`. -/
theorem emitVecAdd_spec {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) {v₁ v₂ : HomogVec D}
    {p₁ p₂ : MvPolynomial (Fin ℓ) F}
    (hv₁ : HomogVecRep b v₁ p₁) (hv₂ : HomogVecRep b v₂ p₂) :
    let res := emitVecAdd b v₁ v₂
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + (D + 1) ∧
    HomogVecRep res.1 res.2 (p₁ + p₂) := by
  have hloop := emitWireLoop_spec (D + 1) (fun b' k => b'.emitAdd (v₁ k) (v₂ k)) 1
    (fun k => MvPolynomial.homogeneousComponent k.val (p₁ + p₂)) (fun k => k.val) b hs
    (fun b' hb' k => by
      have ha := b'.emitAdd_spec (v₁ k) (v₂ k) MvPolynomial.C MvPolynomial.X
      refine ⟨ha.1, by omega, ha.2.2.1, ?_, ?_⟩
      · rw [ha.2.2.2.1, hb'.evalWire_eq (hv₁.1 k), hb'.evalWire_eq (hv₂.1 k),
          hv₁.2.1 k, hv₂.2.1 k, map_add]
      · rw [ha.2.2.2.2, hb'.wireDeg_eq (hv₁.1 k), hb'.wireDeg_eq (hv₂.1 k)]
        exact max_le (hv₁.2.2 k) (hv₂.2.2 k))
    (D + 1) (le_refl _)
  dsimp only [emitVecAdd]
  refine ⟨hloop.1, by simpa using hloop.2.1, ?_⟩
  refine ⟨fun k => (hloop.2.2 k k.isLt).1, fun k => (hloop.2.2 k k.isLt).2.1,
    fun k => (hloop.2.2 k k.isLt).2.2⟩

/-- Emit homogeneous componentwise difference of two `HomogVec D` tuples in `2 * (D + 1)` gates. -/
def emitVecSub {F : Type} {ℓ D : Nat} (b : AlgBuilder F ℓ) (v₁ v₂ : HomogVec D) :
    AlgBuilder F ℓ × HomogVec D :=
  let res := emitWireLoop (D + 1) (fun b' k => b'.emitSub (v₁ k) (v₂ k)) (D + 1) b
  (res.1, fun k => res.2 k.val)

/-- Exact specification of `emitVecSub`. -/
theorem emitVecSub_spec {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) {v₁ v₂ : HomogVec D}
    {p₁ p₂ : MvPolynomial (Fin ℓ) F}
    (hv₁ : HomogVecRep b v₁ p₁) (hv₂ : HomogVecRep b v₂ p₂) :
    let res := emitVecSub b v₁ v₂
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * (D + 1) ∧
    HomogVecRep res.1 res.2 (p₁ - p₂) := by
  have hloop := emitWireLoop_spec (D + 1) (fun b' k => b'.emitSub (v₁ k) (v₂ k)) 2
    (fun k => MvPolynomial.homogeneousComponent k.val (p₁ - p₂)) (fun k => k.val) b hs
    (fun b' hb' k => by
      have ha := AlgBuilder.emitSub_spec (hs.mono hb')
        (Nat.lt_of_lt_of_le (hv₁.1 k) hb'.length_le) (v₂ k) MvPolynomial.C MvPolynomial.X
      refine ⟨ha.1, by omega, ha.2.2.1, ?_, ?_⟩
      · rw [ha.2.2.2.1, hb'.evalWire_eq (hv₁.1 k), hb'.evalWire_eq (hv₂.1 k),
          hv₁.2.1 k, hv₂.2.1 k, map_sub]
      · rw [ha.2.2.2.2, hb'.wireDeg_eq (hv₁.1 k), hb'.wireDeg_eq (hv₂.1 k)]
        exact max_le (hv₁.2.2 k) (hv₂.2.2 k))
    (D + 1) (le_refl _)
  dsimp only [emitVecSub]
  refine ⟨hloop.1, by simpa [Nat.mul_comm] using hloop.2.1, ?_⟩
  refine ⟨fun k => (hloop.2.2 k k.isLt).1, fun k => (hloop.2.2 k k.isLt).2.1,
    fun k => (hloop.2.2 k k.isLt).2.2⟩

/-- Emit scalar multiple `MvPolynomial.C c * p` on a `HomogVec D` in `D + 2` gates. -/
def emitVecScale {F : Type} {ℓ D : Nat} (b : AlgBuilder F ℓ) (c : F) (v : HomogVec D) :
    AlgBuilder F ℓ × HomogVec D :=
  let sc := b.emitConst c
  let res := emitWireLoop (D + 1) (fun b' k => b'.emitMul sc.2 (v k)) (D + 1) sc.1
  (res.1, fun k => res.2 k.val)

/-- Exact specification of `emitVecScale`. -/
theorem emitVecScale_spec {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) (c : F) {v : HomogVec D}
    {p : MvPolynomial (Fin ℓ) F} (hv : HomogVecRep b v p) :
    let res := emitVecScale b c v
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + (D + 2) ∧
    HomogVecRep res.1 res.2 (MvPolynomial.C c * p) := by
  have hc := b.emitConst_spec c MvPolynomial.C MvPolynomial.X
  set sc := b.emitConst c
  have hvc := hv.mono hc.1
  have hloop := emitWireLoop_spec (D + 1) (fun b' k => b'.emitMul sc.2 (v k)) 1
    (fun k => MvPolynomial.homogeneousComponent k.val (MvPolynomial.C c * p)) (fun k => k.val)
    sc.1 (hs.mono hc.1)
    (fun b' hb' k => by
      have hm := b'.emitMul_spec sc.2 (v k) MvPolynomial.C MvPolynomial.X
      refine ⟨hm.1, by omega, hm.2.2.1, ?_, ?_⟩
      · rw [hm.2.2.2.1, hb'.evalWire_eq hc.2.2.1, hc.2.2.2.1,
          hb'.evalWire_eq (hvc.1 k), hvc.2.1 k, MvPolynomial.homogeneousComponent_C_mul]
      · rw [hm.2.2.2.2, hb'.wireDeg_eq hc.2.2.1, hc.2.2.2.2,
          hb'.wireDeg_eq (hvc.1 k), Nat.zero_add]
        exact hvc.2.2 k)
    (D + 1) (le_refl _)
  dsimp only [emitVecScale]
  refine ⟨hc.1.trans hloop.1, ?_, ?_⟩
  · have h1 := hc.2.1
    have h2 := hloop.2.1
    change (emitWireLoop (D + 1) (fun b' k => b'.emitMul sc.2 (v k)) (D + 1) sc.1).1.gates.length ≤ _
    omega
  · refine ⟨fun k => (hloop.2.2 k k.isLt).1, fun k => (hloop.2.2 k k.isLt).2.1,
      fun k => (hloop.2.2 k k.isLt).2.2⟩

/-- Emit an `F`-linear combination `∑ (c, v) ∈ terms, MvPolynomial.C c * p_v` as a `HomogVec D`,
using at most `terms.length * (2 * D + 3)` gates. -/
def emitVecLinComb {F : Type} {ℓ D : Nat} :
    List (F × HomogVec D) → AlgBuilder F ℓ → AlgBuilder F ℓ × HomogVec D
  | [], b => (b, zeroHomogVec D)
  | (c, v) :: rest, b =>
      let s1 := emitVecLinComb rest b
      let s2 := emitVecScale s1.1 c v
      emitVecAdd s2.1 s2.2 s1.2

/-- Exact specification of `emitVecLinComb`. -/
theorem emitVecLinComb_spec {F : Type} [CommRing F] {ℓ D : Nat} :
    ∀ (terms : List (F × (HomogVec D × MvPolynomial (Fin ℓ) F))) (b : AlgBuilder F ℓ),
      b.Seeded →
      (∀ t ∈ terms, HomogVecRep b t.2.1 t.2.2) →
      let res := emitVecLinComb (terms.map fun t => (t.1, t.2.1)) b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + terms.length * (2 * D + 3) ∧
      HomogVecRep res.1 res.2 ((terms.map fun t => MvPolynomial.C t.1 * t.2.2).sum)
  | [], b, hs, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitVecLinComb], zeroHomogVec_rep hs⟩
  | (c, (v, p)) :: rest, b, hs, hreps => by
      have hrest := emitVecLinComb_spec rest b hs (fun t ht => hreps t (List.mem_cons_of_mem _ ht))
      set s1 := emitVecLinComb (rest.map fun t => (t.1, t.2.1)) b
      have hv_orig : HomogVecRep b v p := hreps (c, (v, p)) List.mem_cons_self
      have hv_s1 := hv_orig.mono hrest.1
      have hsc := emitVecScale_spec (hs.mono hrest.1) c hv_s1
      set s2 := emitVecScale s1.1 c v
      have hadd := emitVecAdd_spec ((hs.mono hrest.1).mono hsc.1) hsc.2.2 (hrest.2.2.mono hsc.1)
      set s3 := emitVecAdd s2.1 s2.2 s1.2
      have hdef : emitVecLinComb (((c, (v, p)) :: rest).map fun t => (t.1, t.2.1)) b = s3 := rfl
      rw [hdef]
      refine ⟨hrest.1.trans (hsc.1.trans hadd.1), ?_, ?_⟩
      · have h1 := hrest.2.1
        have h2 := hsc.2.1
        have h3 := hadd.2.1
        rw [List.length_cons, Nat.succ_mul]
        omega
      · simpa only [List.map_cons, List.sum_cons] using hadd.2.2

/-- Emit the Strassen homogeneous Cauchy product `p₁ * p₂` of two `HomogVec D` tuples in at most
`2 * (D + 1) ^ 2` gates. -/
def emitVecMul {F : Type} {ℓ D : Nat} (b : AlgBuilder F ℓ) (v₁ v₂ : HomogVec D) :
    AlgBuilder F ℓ × HomogVec D :=
  let res := emitWireLoop (D + 1) (fun b' k =>
    let conv := emitWireLoop (k.val + 1)
      (fun b'' r => b''.emitMul (v₁ ⟨r.val, by omega⟩) (v₂ ⟨k.val - r.val, by omega⟩))
      (k.val + 1) b'
    conv.1.emitSum ((List.finRange (k.val + 1)).map fun r => conv.2 r.val)) (D + 1) b
  (res.1, fun k => res.2 k.val)

/-- Exact specification of `emitVecMul`. -/
theorem emitVecMul_spec {F : Type} [CommRing F] {ℓ D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) {v₁ v₂ : HomogVec D}
    {p₁ p₂ : MvPolynomial (Fin ℓ) F}
    (hv₁ : HomogVecRep b v₁ p₁) (hv₂ : HomogVecRep b v₂ p₂) :
    let res := emitVecMul b v₁ v₂
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * (D + 1) ^ 2 ∧
    HomogVecRep res.1 res.2 (p₁ * p₂) := by
  let step : AlgBuilder F ℓ → Fin (D + 1) → AlgBuilder F ℓ × Nat := fun b' k =>
    let conv := emitWireLoop (k.val + 1)
      (fun b'' r => b''.emitMul (v₁ ⟨r.val, by omega⟩) (v₂ ⟨k.val - r.val, by omega⟩))
      (k.val + 1) b'
    conv.1.emitSum ((List.finRange (k.val + 1)).map fun r => conv.2 r.val)
  have hstep : ∀ b' : AlgBuilder F ℓ, b.IsPrefix b' → ∀ k : Fin (D + 1),
      let res := step b' k
      b'.IsPrefix res.1 ∧
      res.1.gates.length ≤ b'.gates.length + 2 * (D + 1) ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire MvPolynomial.C MvPolynomial.X res.2 =
        MvPolynomial.homogeneousComponent k.val (p₁ * p₂) ∧
      res.1.wireDeg res.2 ≤ k.val := by
    intro b' hb' k
    have hv1' := hv₁.mono hb'
    have hv2' := hv₂.mono hb'
    have hconv := emitWireLoop_spec (k.val + 1)
      (fun b'' r => b''.emitMul (v₁ ⟨r.val, by omega⟩) (v₂ ⟨k.val - r.val, by omega⟩)) 1
      (fun r => MvPolynomial.homogeneousComponent r.val p₁ *
        MvPolynomial.homogeneousComponent (k.val - r.val) p₂)
      (fun _ => k.val) b' (hs.mono hb')
      (fun b'' hb'' r => by
        let i₁ : Fin (D + 1) := ⟨r.val, by omega⟩
        let i₂ : Fin (D + 1) := ⟨k.val - r.val, by omega⟩
        have hm := b''.emitMul_spec (v₁ i₁) (v₂ i₂) MvPolynomial.C MvPolynomial.X
        refine ⟨hm.1, le_of_eq hm.2.1, hm.2.2.1, ?_, ?_⟩
        · rw [hm.2.2.2.1, hb''.evalWire_eq (hv1'.1 i₁), hb''.evalWire_eq (hv2'.1 i₂),
            hv1'.2.1 i₁, hv2'.2.1 i₂]
        · rw [hm.2.2.2.2, hb''.wireDeg_eq (hv1'.1 i₁), hb''.wireDeg_eq (hv2'.1 i₂)]
          have h1 : b'.wireDeg (v₁ i₁) ≤ r.val := hv1'.2.2 i₁
          have h2 : b'.wireDeg (v₂ i₂) ≤ k.val - r.val := hv2'.2.2 i₂
          have hr : r.val ≤ k.val := Nat.lt_succ_iff.mp r.isLt
          change b'.wireDeg (v₁ i₁) + b'.wireDeg (v₂ i₂) ≤ k.val
          omega)
      (k.val + 1) (le_refl _)
    set conv := emitWireLoop (k.val + 1)
      (fun b'' r => b''.emitMul (v₁ ⟨r.val, by omega⟩) (v₂ ⟨k.val - r.val, by omega⟩))
      (k.val + 1) b'
    let ws := (List.finRange (k.val + 1)).map fun r => conv.2 r.val
    have hws_lt : ∀ w ∈ ws, w < conv.1.gates.length := fun w hw => by
      rcases List.mem_map.mp hw with ⟨r, _, rfl⟩
      exact (hconv.2.2 r r.isLt).1
    have hsum := AlgBuilder.emitSum_spec ws ((hs.mono hb').mono hconv.1) hws_lt
      MvPolynomial.C MvPolynomial.X
    dsimp only [step]
    refine ⟨hconv.1.trans hsum.1, ?_, hsum.2.2.1, ?_, ?_⟩
    · have h1 := hconv.2.1
      have h2 := hsum.2.1
      have hws_len : ws.length = k.val + 1 := by simp [ws]
      have hk_le : k.val + 1 ≤ D + 1 := k.isLt
      have hlen : (step b' k).1.gates.length = (conv.1.emitSum ws).1.gates.length := rfl
      rw [hlen]
      omega
    · rw [hsum.2.2.2.1, homogeneousComponent_mul]
      have hmap : (ws.map (conv.1.evalWire MvPolynomial.C MvPolynomial.X)).sum =
          ∑ r : Fin (k.val + 1), MvPolynomial.homogeneousComponent r.val p₁ *
            MvPolynomial.homogeneousComponent (k.val - r.val) p₂ := by
        dsimp only [ws]
        rw [List.map_map, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun r _ => (hconv.2.2 r r.isLt).2.1
      rw [hmap, Fin.sum_univ_eq_sum_range
        (fun i => MvPolynomial.homogeneousComponent i p₁ *
          MvPolynomial.homogeneousComponent (k.val - i) p₂) (k.val + 1)]
    · refine hsum.2.2.2.2 k.val fun w hw => ?_
      rcases List.mem_map.mp hw with ⟨r, _, rfl⟩
      exact (hconv.2.2 r r.isLt).2.2
  have hloop := emitWireLoop_spec (D + 1) step (2 * (D + 1))
    (fun k => MvPolynomial.homogeneousComponent k.val (p₁ * p₂)) (fun k => k.val)
    b hs hstep (D + 1) (le_refl _)
  dsimp only [emitVecMul]
  refine ⟨hloop.1, ?_, ?_⟩
  · have hmul : (D + 1) * (2 * (D + 1)) = 2 * (D + 1) ^ 2 := by ring
    simpa [hmul] using hloop.2.1
  · refine ⟨fun k => (hloop.2.2 k k.isLt).1, fun k => (hloop.2.2 k k.isLt).2.1,
      fun k => (hloop.2.2 k k.isLt).2.2⟩

/-- Univariate polynomial of `Y`-degree `≤ d` represented by `d + 1` homogeneous `HomogVec D`
wire tuples over `MvPolynomial (Fin ℓ) F`. -/
abbrev PolyHomog (d D : Nat) := Fin (d + 1) → HomogVec D

/-- Representation invariant for `PolyHomog d D` computing `truncDegPoly D P` where
`P.natDegree ≤ d`. -/
def PolyHomogRep {F : Type} [CommRing F] {ℓ d D : Nat}
    (b : AlgBuilder F ℓ) (pv : PolyHomog d D) (P : Polynomial (MvPolynomial (Fin ℓ) F)) : Prop :=
  P.natDegree ≤ d ∧
  ∀ i : Fin (d + 1), HomogVecRep b (pv i) (P.coeff i.val)

/-- `PolyHomogRep` is preserved under `b.IsPrefix b'`. -/
theorem PolyHomogRep.mono {F : Type} [CommRing F] {ℓ d D : Nat}
    {b b' : AlgBuilder F ℓ} (hp : b.IsPrefix b') {pv : PolyHomog d D}
    {P : Polynomial (MvPolynomial (Fin ℓ) F)} (hrep : PolyHomogRep b pv P) :
    PolyHomogRep b' pv P :=
  ⟨hrep.1, fun i => (hrep.2 i).mono hp⟩

/-- Parameterized loop constructing a `PolyHomog d D` across `Y`-degrees `0 .. d`. -/
def emitPolyLoop {F : Type} {ℓ : Nat} (d D : Nat)
    (step : AlgBuilder F ℓ → Fin (d + 1) → AlgBuilder F ℓ × HomogVec D) :
    Nat → AlgBuilder F ℓ → AlgBuilder F ℓ × PolyHomog d D
  | 0, b => (b, fun _ => zeroHomogVec D)
  | m + 1, b =>
      if hm : m < d + 1 then
        let prev := emitPolyLoop d D step m b
        let curr := step prev.1 ⟨m, hm⟩
        (curr.1, fun i => if i.val = m then curr.2 else prev.2 i)
      else emitPolyLoop d D step m b

/-- Generic specification for `emitPolyLoop`. -/
theorem emitPolyLoop_spec {F : Type} [CommRing F] {ℓ : Nat} (d D : Nat)
    (step : AlgBuilder F ℓ → Fin (d + 1) → AlgBuilder F ℓ × HomogVec D)
    (cost : Nat) (target : Fin (d + 1) → MvPolynomial (Fin ℓ) F)
    (b : AlgBuilder F ℓ) (_hs : b.Seeded)
    (hstep : ∀ b' : AlgBuilder F ℓ, b.IsPrefix b' → ∀ i : Fin (d + 1),
      let res := step b' i
      b'.IsPrefix res.1 ∧
      res.1.gates.length ≤ b'.gates.length + cost ∧
      HomogVecRep res.1 res.2 (target i)) :
    ∀ m : Nat, m ≤ d + 1 →
      let res := emitPolyLoop d D step m b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + m * cost ∧
      (∀ i : Fin (d + 1), i.val < m → HomogVecRep res.1 (res.2 i) (target i)) := by
  intro m hmd
  induction m with
  | zero =>
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitPolyLoop], fun i hi => by omega⟩
  | succ m ih =>
      have hm_lt : m < d + 1 := hmd
      rcases ih (Nat.le_of_lt hm_lt) with ⟨hpre_p, hlen_p, hi_p⟩
      set prev := emitPolyLoop d D step m b
      have hc := hstep prev.1 hpre_p ⟨m, hm_lt⟩
      set curr := step prev.1 ⟨m, hm_lt⟩
      have hpre : b.IsPrefix curr.1 := hpre_p.trans hc.1
      have hdef : emitPolyLoop d D step (m + 1) b =
          (curr.1, fun i => if i.val = m then curr.2 else prev.2 i) := by
        simp [emitPolyLoop, hm_lt, prev, curr]
      rw [hdef]
      dsimp only
      refine ⟨hpre, ?_, ?_⟩
      · have h1 : curr.1.gates.length ≤ prev.1.gates.length + cost := hc.2.1
        rw [Nat.succ_mul]
        omega
      · intro i hi
        by_cases him : i.val = m
        · have hieq : i = ⟨m, hm_lt⟩ := Fin.ext him
          subst hieq
          simp only [↓reduceIte]
          exact hc.2.2
        · have hlt : i.val < m := by omega
          simp only [him, ↓reduceIte]
          exact (hi_p i hlt).mono hc.1

/-- Emit a `z`-constant polynomial `p.map MvPolynomial.C` (`p.natDegree ≤ d`) as a `PolyHomog d D`
in `d + 1` gates. -/
def emitPolyConst {F : Type} [Semiring F] {ℓ : Nat} (d D : Nat) (b : AlgBuilder F ℓ)
    (p : Polynomial F) : AlgBuilder F ℓ × PolyHomog d D :=
  emitPolyLoop d D (fun b' i => emitVecConst D b' (p.coeff i.val)) (d + 1) b

/-- Exact specification of `emitPolyConst`. -/
theorem emitPolyConst_spec {F : Type} [CommRing F] {ℓ : Nat} (d D : Nat)
    {b : AlgBuilder F ℓ} (hs : b.Seeded) (p : Polynomial F) (hp : p.natDegree ≤ d) :
    let res := emitPolyConst d D b p
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + (d + 1) ∧
    PolyHomogRep res.1 res.2 (p.map MvPolynomial.C) := by
  have hloop := emitPolyLoop_spec d D (fun b' i => emitVecConst D b' (p.coeff i.val)) 1
    (fun i => MvPolynomial.C (p.coeff i.val)) b hs
    (fun b' hb' i => emitVecConst_spec (D := D) (hs.mono hb') (p.coeff i.val))
    (d + 1) (le_refl _)
  dsimp only [emitPolyConst]
  refine ⟨hloop.1, by simpa using hloop.2.1, ?_, ?_⟩
  · exact le_trans Polynomial.natDegree_map_le hp
  · intro i
    simpa [Polynomial.coeff_map] using hloop.2.2 i i.isLt

/-- Emit coefficientwise difference of two `PolyHomog d D` polynomials in `(d + 1) * 2 * (D + 1)` gates. -/
def emitPolySub {F : Type} {ℓ d D : Nat} (b : AlgBuilder F ℓ)
    (v₁ v₂ : PolyHomog d D) : AlgBuilder F ℓ × PolyHomog d D :=
  emitPolyLoop d D (fun b' i => emitVecSub b' (v₁ i) (v₂ i)) (d + 1) b

/-- Exact specification of `emitPolySub`. -/
theorem emitPolySub_spec {F : Type} [CommRing F] {ℓ d D : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) {v₁ v₂ : PolyHomog d D}
    {P₁ P₂ : Polynomial (MvPolynomial (Fin ℓ) F)}
    (h₁ : PolyHomogRep b v₁ P₁) (h₂ : PolyHomogRep b v₂ P₂) :
    let res := emitPolySub b v₁ v₂
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + (d + 1) * (2 * (D + 1)) ∧
    PolyHomogRep res.1 res.2 (P₁ - P₂) := by
  have hloop := emitPolyLoop_spec d D (fun b' i => emitVecSub b' (v₁ i) (v₂ i)) (2 * (D + 1))
    (fun i => (P₁ - P₂).coeff i.val) b hs
    (fun b' hb' i => by
      have hs' := emitVecSub_spec (hs.mono hb') ((h₁.2 i).mono hb') ((h₂.2 i).mono hb')
      simpa only [Polynomial.coeff_sub] using hs')
    (d + 1) (le_refl _)
  dsimp only [emitPolySub]
  refine ⟨hloop.1, hloop.2.1, ?_, fun i => hloop.2.2 i i.isLt⟩
  rw [sub_eq_add_neg]
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le h₁.1 (by rw [Polynomial.natDegree_neg]; exact h₂.1))

/-- Accumulate `∑_{i ∈ is, i ≤ m ∧ m - i ≤ d_h} G[i] * H[m - i]` into a `HomogVec D`. -/
def emitMulAccum {F : Type} {ℓ D d_g d_h : Nat} (m : Nat)
    (vG : PolyHomog d_g D) (vH : PolyHomog d_h D) :
    List (Fin (d_g + 1)) → AlgBuilder F ℓ → AlgBuilder F ℓ × HomogVec D
  | [], b => (b, zeroHomogVec D)
  | i :: is, b =>
      let rest := emitMulAccum m vG vH is b
      if h : i.val ≤ m ∧ m - i.val ≤ d_h then
        let sp := emitVecMul rest.1 (vG i) (vH ⟨m - i.val, by omega⟩)
        emitVecAdd sp.1 rest.2 sp.2
      else rest

/-- Exact specification of `emitMulAccum`. -/
theorem emitMulAccum_spec {F : Type} [CommRing F] {ℓ D d_g d_h : Nat} (m : Nat)
    (vG : PolyHomog d_g D) (vH : PolyHomog d_h D)
    (G H : Polynomial (MvPolynomial (Fin ℓ) F)) :
    ∀ (is : List (Fin (d_g + 1))) (b : AlgBuilder F ℓ), b.Seeded →
      PolyHomogRep b vG G → PolyHomogRep b vH H →
      let res := emitMulAccum m vG vH is b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + is.length * (2 * (D + 1) ^ 2 + (D + 1)) ∧
      HomogVecRep res.1 res.2
        ((is.map fun i => if i.val ≤ m ∧ m - i.val ≤ d_h then
          G.coeff i.val * H.coeff (m - i.val) else 0).sum)
  | [], b, hs, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitMulAccum], zeroHomogVec_rep hs⟩
  | i :: is, b, hs, hG, hH => by
      have hih := emitMulAccum_spec m vG vH G H is b hs hG hH
      set rest := emitMulAccum m vG vH is b
      by_cases hcond : i.val ≤ m ∧ m - i.val ≤ d_h
      · have hG_r := (hG.2 i).mono hih.1
        have hH_r := (hH.2 ⟨m - i.val, by omega⟩).mono hih.1
        have hsp := emitVecMul_spec (hs.mono hih.1) hG_r hH_r
        set sp := emitVecMul rest.1 (vG i) (vH ⟨m - i.val, by omega⟩)
        have hadd := emitVecAdd_spec ((hs.mono hih.1).mono hsp.1) (hih.2.2.mono hsp.1) hsp.2.2
        have hdef : emitMulAccum m vG vH (i :: is) b = emitVecAdd sp.1 rest.2 sp.2 := by
          dsimp only [emitMulAccum]
          split_ifs
          rfl
        rw [hdef]
        refine ⟨hih.1.trans (hsp.1.trans hadd.1), ?_, ?_⟩
        · have h1 := hih.2.1
          have h2 := hsp.2.1
          have h3 := hadd.2.1
          rw [List.length_cons, Nat.succ_mul]
          omega
        · rw [List.map_cons, List.sum_cons]
          split_ifs
          rw [add_comm]
          exact hadd.2.2
      · have hdef : emitMulAccum m vG vH (i :: is) b = rest := by
          dsimp only [emitMulAccum]
          split_ifs
          rfl
        rw [hdef]
        refine ⟨hih.1, ?_, ?_⟩
        · have h1 := hih.2.1
          rw [List.length_cons, Nat.succ_mul]
          omega
        · rw [List.map_cons, List.sum_cons]
          split_ifs
          rw [zero_add]
          exact hih.2.2

/-- Emit the polynomial product `truncDegPoly D (G * H)` as a `PolyHomog (d_g + d_h) D`. -/
def emitPolyMul {F : Type} {ℓ D d_g d_h : Nat} (b : AlgBuilder F ℓ)
    (vG : PolyHomog d_g D) (vH : PolyHomog d_h D) :
    AlgBuilder F ℓ × PolyHomog (d_g + d_h) D :=
  emitPolyLoop (d_g + d_h) D
    (fun b' m => emitMulAccum m.val vG vH (List.finRange (d_g + 1)) b')
    (d_g + d_h + 1) b

/-- Exact specification of `emitPolyMul`. -/
theorem emitPolyMul_spec {F : Type} [CommRing F] {ℓ D d_g d_h : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) {vG : PolyHomog d_g D} {vH : PolyHomog d_h D}
    {G H : Polynomial (MvPolynomial (Fin ℓ) F)}
    (hG : PolyHomogRep b vG G) (hH : PolyHomogRep b vH H) :
    let res := emitPolyMul b vG vH
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤
      b.gates.length + (d_g + d_h + 1) * ((d_g + 1) * (2 * (D + 1) ^ 2 + (D + 1))) ∧
    PolyHomogRep res.1 res.2 (G * H) := by
  have hmul_coeff : ∀ m : Fin (d_g + d_h + 1),
      ((List.finRange (d_g + 1)).map fun i =>
        if i.val ≤ m.val ∧ m.val - i.val ≤ d_h then G.coeff i.val * H.coeff (m.val - i.val)
        else 0).sum = (G * H).coeff m.val := fun m => by
    rw [← Fin.sum_univ_def, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => G.coeff i * H.coeff j),
      Fin.sum_univ_eq_sum_range
        (fun i => if i ≤ m.val ∧ m.val - i ≤ d_h then G.coeff i * H.coeff (m.val - i) else 0)
        (d_g + 1)]
    let K := max (m.val + 1) (d_g + 1)
    have hL : ∑ i ∈ Finset.range (d_g + 1),
        (if i ≤ m.val ∧ m.val - i ≤ d_h then G.coeff i * H.coeff (m.val - i) else 0) =
        ∑ i ∈ Finset.range K,
          (if i ≤ m.val ∧ m.val - i ≤ d_h ∧ i ≤ d_g then
            G.coeff i * H.coeff (m.val - i) else 0) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right (m.val + 1) (d_g + 1)))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hid : i ≤ d_g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [hid]
      · intro i _ hi
        have hid : ¬ i ≤ d_g := by simp only [Finset.mem_range] at hi; omega
        simp [hid]
    have hR : ∑ i ∈ Finset.range (m.val + 1), G.coeff i * H.coeff (m.val - i) =
        ∑ i ∈ Finset.range K,
          (if i ≤ m.val ∧ m.val - i ≤ d_h ∧ i ≤ d_g then
            G.coeff i * H.coeff (m.val - i) else 0) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left (m.val + 1) (d_g + 1)))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hid : i ≤ d_g
        · by_cases hjh : m.val - i ≤ d_h
          · simp [him, hid, hjh]
          · have hgt : H.natDegree < m.val - i := by have := hH.1; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
            simp [him, hid, hjh]
        · have hgt : G.natDegree < i := by have := hG.1; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
          simp [him, hid]
      · intro i _ hi
        have him : ¬ i ≤ m.val := by simp only [Finset.mem_range] at hi; omega
        simp [him]
    rw [hL, hR]
  have hloop := emitPolyLoop_spec (d_g + d_h) D
    (fun b' m => emitMulAccum m.val vG vH (List.finRange (d_g + 1)) b')
    ((d_g + 1) * (2 * (D + 1) ^ 2 + (D + 1))) (fun m => (G * H).coeff m.val) b hs
    (fun b' hb' m => by
      have hm := emitMulAccum_spec m.val vG vH G H (List.finRange (d_g + 1)) b'
        (hs.mono hb') (hG.mono hb') (hH.mono hb')
      rw [List.length_finRange, hmul_coeff m] at hm
      exact hm)
    (d_g + d_h + 1) (le_refl _)
  dsimp only [emitPolyMul]
  refine ⟨hloop.1, hloop.2.1, ?_, fun m => hloop.2.2 m m.isLt⟩
  exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hG.1 hH.1)

/-- Evaluate `C_red : AlgCircuit F (ℓ + 1)` on the `d_F + 1` Lagrange nodes `natNodes F d_F j`
and interpolate to obtain `PolyHomogRep b' vF (MvPolynomial.finSuccEquiv F ℓ C_red.toMvPoly)`. -/
noncomputable def emitFYFromLagrange {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    (D d_F : Nat) (b : AlgBuilder F ℓ) (C_red : AlgCircuit F (ℓ + 1)) (zWires : Fin ℓ → Nat) :
    AlgBuilder F ℓ × PolyHomog d_F D :=
  let sEval := emitPolyLoop d_F D (fun b' j =>
    let sNode := emitVecConst D b' (natNodes F d_F j)
    emitHomogEmbed sNode.1 C_red sNode.2 zWires) (d_F + 1) b
  emitPolyLoop d_F D (fun b' m =>
    emitVecLinComb ((List.finRange (d_F + 1)).map fun j =>
      ((Lagrange.basis Finset.univ (natNodes F d_F) j).coeff m.val, sEval.2 j)) b')
    (d_F + 1) sEval.1

/-- Exact specification of `emitFYFromLagrange`. -/
theorem emitFYFromLagrange_spec {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    (D d_F : Nat) {b : AlgBuilder F ℓ} (hs : b.Seeded) (C_red : AlgCircuit F (ℓ + 1))
    (zWires : Fin ℓ → Nat)
    (hz_lt : ∀ j : Fin ℓ, zWires j < b.gates.length)
    (hz_ev : ∀ j : Fin ℓ, b.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j)
    (hz_deg : ∀ j : Fin ℓ, b.wireDeg (zWires j) ≤ 1)
    (hdeg_FY : (MvPolynomial.finSuccEquiv F ℓ C_red.toMvPoly).natDegree ≤ d_F) :
    let res := emitFYFromLagrange D d_F b C_red zWires
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤
      b.gates.length + (d_F + 1) * (1 + C_red.numGates * (2 * (D + 1) ^ 2)) +
        (d_F + 1) ^ 2 * (2 * D + 3) ∧
    PolyHomogRep res.1 res.2 (MvPolynomial.finSuccEquiv F ℓ C_red.toMvPoly) := by
  let F_Y := MvPolynomial.finSuccEquiv F ℓ C_red.toMvPoly
  let sEval := emitPolyLoop d_F D (fun b' j =>
    let sNode := emitVecConst D b' (natNodes F d_F j)
    emitHomogEmbed sNode.1 C_red sNode.2 zWires) (d_F + 1) b
  have hsEval := emitPolyLoop_spec d_F D (fun b' j =>
    let sNode := emitVecConst D b' (natNodes F d_F j)
    emitHomogEmbed sNode.1 C_red sNode.2 zWires)
    (1 + C_red.numGates * (2 * (D + 1) ^ 2))
    (fun j => F_Y.eval (MvPolynomial.C (natNodes F d_F j))) b hs
    (fun b' hb' j => by
      have hn := emitVecConst_spec (D := D) (hs.mono hb') (natNodes F d_F j)
      set sNode := emitVecConst D b' (natNodes F d_F j)
      have hpre_z : b.IsPrefix sNode.1 := hb'.trans hn.1
      have hemb := emitHomogEmbed_spec ((hs.mono hb').mono hn.1) C_red
        (MvPolynomial.C (natNodes F d_F j)) sNode.2 zWires
        hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
        (fun u => Nat.lt_of_lt_of_le (hz_lt u) hpre_z.length_le)
        (fun u => by rw [hpre_z.evalWire_eq (hz_lt u)]; exact hz_ev u)
        (fun u => by rw [hpre_z.wireDeg_eq (hz_lt u)]; exact hz_deg u)
      refine ⟨hn.1.trans hemb.1, ?_, hemb.2.2.1, hemb.2.2.2.1, hemb.2.2.2.2⟩
      have h1 := hn.2.1
      have h2 := hemb.2.1
      change (emitHomogEmbed sNode.1 C_red sNode.2 zWires).1.gates.length ≤ _
      omega)
    (d_F + 1) (le_refl _)
  have hlag_coeff : ∀ m : Fin (d_F + 1),
      ((List.finRange (d_F + 1)).map fun j =>
        MvPolynomial.C ((Lagrange.basis Finset.univ (natNodes F d_F) j).coeff m.val) *
          F_Y.eval (MvPolynomial.C (natNodes F d_F j))).sum = F_Y.coeff m.val := fun m => by
    rw [← Fin.sum_univ_def]
    conv_rhs => rw [poly_eq_lagrange_sum_mvPoly F_Y hdeg_FY]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
  have hsCoeffs := emitPolyLoop_spec d_F D (fun b' m =>
    emitVecLinComb ((List.finRange (d_F + 1)).map fun j =>
      ((Lagrange.basis Finset.univ (natNodes F d_F) j).coeff m.val, sEval.2 j)) b')
    ((d_F + 1) * (2 * D + 3)) (fun m => F_Y.coeff m.val) sEval.1 (hs.mono hsEval.1)
    (fun b' hb' m => by
      let terms := (List.finRange (d_F + 1)).map fun j =>
        ((Lagrange.basis Finset.univ (natNodes F d_F) j).coeff m.val,
          (sEval.2 j, F_Y.eval (MvPolynomial.C (natNodes F d_F j))))
      have hlc := emitVecLinComb_spec terms b' ((hs.mono hsEval.1).mono hb') (fun t ht => by
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
        exact (hsEval.2.2 j j.isLt).mono hb')
      have hlen_t : terms.length = d_F + 1 := by simp [terms]
      have hmap_eq : (terms.map fun t => (t.1, t.2.1)) = (List.finRange (d_F + 1)).map fun j =>
          ((Lagrange.basis Finset.univ (natNodes F d_F) j).coeff m.val, sEval.2 j) := by
        simp [terms]
      have hsum_eq : (terms.map fun t => MvPolynomial.C t.1 * t.2.2).sum = F_Y.coeff m.val := by
        dsimp only [terms]
        rw [List.map_map]
        exact hlag_coeff m
      rw [hmap_eq, hlen_t, hsum_eq] at hlc
      exact hlc)
    (d_F + 1) (le_refl _)
  dsimp only [emitFYFromLagrange]
  refine ⟨hsEval.1.trans hsCoeffs.1, ?_, hdeg_FY, fun m => hsCoeffs.2.2 m m.isLt⟩
  have h1 : sEval.1.gates.length ≤ b.gates.length + (d_F + 1) * (1 + C_red.numGates * (2 * (D + 1) ^ 2)) :=
    hsEval.2.1
  have h2 := hsCoeffs.2.1
  have hsq : (d_F + 1) * ((d_F + 1) * (2 * D + 3)) = (d_F + 1) ^ 2 * (2 * D + 3) := by ring
  rw [hsq] at h2
  change _ ≤ _
  dsimp only [sEval] at h1 h2 ⊢
  omega

/-- Gate cost upper bound for one Hensel lifting step `emitHenselStep`. -/
def henselStepGateCost (D d_g d_h : Nat) : Nat :=
  let d_F := d_g + d_h
  (d_F + 1) * ((d_g + 1) * (2 * (D + 1) ^ 2 + (D + 1))) +
    (d_F + 1) * (2 * (D + 1)) +
    (d_g + d_h + 2) * ((d_F + 1) * (2 * D + 3) + (D + 1))

/-- Emit one shared-builder multivariate Hensel lifting step updating `(vG, vH)` to represent
`henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y G_t H_t`. -/
noncomputable def emitHenselStep {F : Type} [Field F] {ℓ : Nat} (D d_g d_h : Nat)
    (g₀ h₀ u₀ v₀ : Polynomial F) (vF : PolyHomog (d_g + d_h) D)
    (b : AlgBuilder F ℓ) (vG : PolyHomog d_g D) (vH : PolyHomog d_h D) :
    AlgBuilder F ℓ × PolyHomog d_g D × PolyHomog d_h D :=
  let d_F := d_g + d_h
  let sProd := emitPolyMul b vG vH
  let sErr := emitPolySub sProd.1 vF sProd.2
  let sG := emitPolyLoop d_g D (fun b' i =>
    if i.val < d_g then
      let sDelta := emitVecLinComb ((List.finRange (d_F + 1)).map fun m =>
        ((bezoutRemG g₀ v₀ m.val).coeff i.val, sErr.2 m)) b'
      emitVecAdd sDelta.1 (vG i) sDelta.2
    else (b', vG i)) (d_g + 1) sErr.1
  let sH := emitPolyLoop d_h D (fun b' j =>
    if j.val < d_h then
      let sDelta := emitVecLinComb ((List.finRange (d_F + 1)).map fun m =>
        ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val, sErr.2 m)) b'
      emitVecAdd sDelta.1 (vH j) sDelta.2
    else (b', vH j)) (d_h + 1) sG.1
  (sH.1, sG.2, sH.2)

/-- Exact specification of `emitHenselStep`. -/
theorem emitHenselStep_spec {F : Type} [Field F] {ℓ : Nat} (D d_g d_h : Nat)
    (g₀ h₀ u₀ v₀ : Polynomial F) (vF : PolyHomog (d_g + d_h) D)
    {b : AlgBuilder F ℓ} (hs : b.Seeded) {vG : PolyHomog d_g D} {vH : PolyHomog d_h D}
    {F_Y G_t H_t : Polynomial (MvPolynomial (Fin ℓ) F)}
    (hF : PolyHomogRep b vF F_Y) (hG : PolyHomogRep b vG G_t) (hH : PolyHomogRep b vH H_t)
    (hstep_degG : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y G_t H_t).1.natDegree ≤ d_g)
    (hstep_degH : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y G_t H_t).2.natDegree ≤ d_h)
    (htopG : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y G_t H_t).1.coeff d_g = G_t.coeff d_g)
    (htopH : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y G_t H_t).2.coeff d_h = H_t.coeff d_h) :
    let res := emitHenselStep D d_g d_h g₀ h₀ u₀ v₀ vF b vG vH
    let next := henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y G_t H_t
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + henselStepGateCost D d_g d_h ∧
    PolyHomogRep res.1 res.2.1 next.1 ∧
    PolyHomogRep res.1 res.2.2 next.2 := by
  let d_F := d_g + d_h
  have hsProd := emitPolyMul_spec hs hG hH
  set sProd := emitPolyMul b vG vH
  have hsErr := emitPolySub_spec (hs.mono hsProd.1) (hF.mono hsProd.1) hsProd.2.2
  set sErr := emitPolySub sProd.1 vF sProd.2
  have hpre_E : b.IsPrefix sErr.1 := hsProd.1.trans hsErr.1
  let E_t := truncDegPoly D (F_Y - G_t * H_t)
  have hsErr_rep : PolyHomogRep sErr.1 sErr.2 E_t := by
    refine ⟨le_trans (natDegree_truncDegPoly_le D _) hsErr.2.2.1, fun m => ?_⟩
    rw [coeff_truncDegPoly]
    exact (hsErr.2.2.2 m).of_truncDeg
  let next := henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ F_Y G_t H_t
  have hdeltaG_coeff : ∀ i : Fin (d_g + 1), i.val < d_g →
      next.1.coeff i.val = truncDeg D (G_t.coeff i.val +
        ((List.finRange (d_F + 1)).map fun m =>
          MvPolynomial.C ((bezoutRemG g₀ v₀ m.val).coeff i.val) * E_t.coeff m.val).sum) := by
    intro i _
    dsimp only [next, henselPolyStep, d_F, E_t]
    rw [coeff_truncDegPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    congr 1; congr 1
    rw [← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range
      (fun m => MvPolynomial.C ((bezoutRemG g₀ v₀ m).coeff i.val) * E_t.coeff m) (d_F + 1)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
  have hdeltaH_coeff : ∀ j : Fin (d_h + 1), j.val < d_h →
      next.2.coeff j.val = truncDeg D (H_t.coeff j.val +
        ((List.finRange (d_F + 1)).map fun m =>
          MvPolynomial.C ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val) * E_t.coeff m.val).sum) := by
    intro j hj
    dsimp only [next, henselPolyStep, d_F, E_t]
    rw [coeff_truncDegPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    congr 1
    have hcoeff_H : ∑ j' ∈ Finset.range d_h,
        (Polynomial.C ((∑ m ∈ Finset.range (d_F + 1),
          Polynomial.C ((truncDegPoly D (F_Y - G_t * H_t)).coeff m) *
            (bezoutDeltaH g₀ h₀ u₀ v₀ m).map MvPolynomial.C).coeff j') *
          Polynomial.X ^ j').coeff j.val =
        ((List.finRange (d_F + 1)).map fun m =>
          MvPolynomial.C ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val) *
            (truncDegPoly D (F_Y - G_t * H_t)).coeff m.val).sum := by
      have hterm : ∀ j' ∈ Finset.range d_h,
          (Polynomial.C ((∑ m ∈ Finset.range (d_F + 1),
            Polynomial.C ((truncDegPoly D (F_Y - G_t * H_t)).coeff m) *
              (bezoutDeltaH g₀ h₀ u₀ v₀ m).map MvPolynomial.C).coeff j') *
            Polynomial.X ^ j').coeff j.val =
            if j.val = j' then
              (∑ m ∈ Finset.range (d_F + 1),
                Polynomial.C ((truncDegPoly D (F_Y - G_t * H_t)).coeff m) *
                  (bezoutDeltaH g₀ h₀ u₀ v₀ m).map MvPolynomial.C).coeff j.val
            else 0 := fun j' _ => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with heq
        · subst heq; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single j.val]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff, ← Fin.sum_univ_def]
        rw [Fin.sum_univ_eq_sum_range
          (fun m => MvPolynomial.C ((bezoutDeltaH g₀ h₀ u₀ v₀ m).coeff j.val) *
            (truncDegPoly D (F_Y - G_t * H_t)).coeff m) (d_F + 1)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
      · intro j' _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    dsimp only [d_F] at hcoeff_H
    rw [hcoeff_H]
  have hsG := emitPolyLoop_spec d_g D (fun b' i =>
    if i.val < d_g then
      let sDelta := emitVecLinComb ((List.finRange (d_F + 1)).map fun m =>
        ((bezoutRemG g₀ v₀ m.val).coeff i.val, sErr.2 m)) b'
      emitVecAdd sDelta.1 (vG i) sDelta.2
    else (b', vG i))
    ((d_F + 1) * (2 * D + 3) + (D + 1)) (fun i => next.1.coeff i.val)
    sErr.1 (hs.mono hpre_E)
    (fun b' hb' i => by
      by_cases hi : i.val < d_g
      · dsimp only
        simp only [hi, ↓reduceIte]
        let terms := (List.finRange (d_F + 1)).map fun m =>
          ((bezoutRemG g₀ v₀ m.val).coeff i.val, (sErr.2 m, E_t.coeff m.val))
        have hlc := emitVecLinComb_spec terms b' ((hs.mono hpre_E).mono hb') (fun t ht => by
          rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
          exact (hsErr_rep.2 m).mono hb')
        have hlen_t : terms.length = d_F + 1 := by simp [terms]
        have hmap_eq : (terms.map fun t => (t.1, t.2.1)) = (List.finRange (d_F + 1)).map fun m =>
            ((bezoutRemG g₀ v₀ m.val).coeff i.val, sErr.2 m) := by
          simp [terms]
        rw [hmap_eq, hlen_t] at hlc
        let rawTerms := (List.finRange (d_F + 1)).map fun m =>
          ((bezoutRemG g₀ v₀ m.val).coeff i.val, sErr.2 m)
        set sDelta := emitVecLinComb rawTerms b'
        have hvG' := ((hG.2 i).mono hpre_E).mono (hb'.trans hlc.1)
        have hadd := emitVecAdd_spec (((hs.mono hpre_E).mono hb').mono hlc.1) hvG' hlc.2.2
        have hsum_eq : next.1.coeff i.val =
            truncDeg D (G_t.coeff i.val + (terms.map fun t => MvPolynomial.C t.1 * t.2.2).sum) := by
          rw [hdeltaG_coeff i hi]
          dsimp only [terms]; rw [List.map_map]; rfl
        refine ⟨hlc.1.trans hadd.1, ?_, ?_⟩
        · have h1 : sDelta.1.gates.length ≤ b'.gates.length + (d_F + 1) * (2 * D + 3) := hlc.2.1
          have h2 : (emitVecAdd sDelta.1 (vG i) sDelta.2).1.gates.length ≤
              sDelta.1.gates.length + (D + 1) := hadd.2.1
          change (emitVecAdd sDelta.1 (vG i) sDelta.2).1.gates.length ≤ _
          omega
        · rw [hsum_eq]; exact hadd.2.2.of_truncDeg
      · dsimp only
        simp only [hi, ↓reduceIte]
        have hieq : i.val = d_g := by have := i.isLt; omega
        refine ⟨AlgBuilder.IsPrefix.refl b', by omega, ?_⟩
        rw [hieq, htopG, ← hieq]
        exact (hG.2 i).mono (hpre_E.trans hb'))
    (d_g + 1) (le_refl _)
  set sG := emitPolyLoop d_g D (fun b' i =>
    if i.val < d_g then
      let sDelta := emitVecLinComb ((List.finRange (d_F + 1)).map fun m =>
        ((bezoutRemG g₀ v₀ m.val).coeff i.val, sErr.2 m)) b'
      emitVecAdd sDelta.1 (vG i) sDelta.2
    else (b', vG i)) (d_g + 1) sErr.1
  have hpre_G : b.IsPrefix sG.1 := hpre_E.trans hsG.1
  have hsH := emitPolyLoop_spec d_h D (fun b' j =>
    if j.val < d_h then
      let sDelta := emitVecLinComb ((List.finRange (d_F + 1)).map fun m =>
        ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val, sErr.2 m)) b'
      emitVecAdd sDelta.1 (vH j) sDelta.2
    else (b', vH j))
    ((d_F + 1) * (2 * D + 3) + (D + 1)) (fun j => next.2.coeff j.val)
    sG.1 (hs.mono hpre_G)
    (fun b' hb' j => by
      by_cases hj : j.val < d_h
      · dsimp only
        simp only [hj, ↓reduceIte]
        let terms := (List.finRange (d_F + 1)).map fun m =>
          ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val, (sErr.2 m, E_t.coeff m.val))
        have hlc := emitVecLinComb_spec terms b' ((hs.mono hpre_G).mono hb') (fun t ht => by
          rcases List.mem_map.mp ht with ⟨m, _, rfl⟩
          exact (hsErr_rep.2 m).mono (hsG.1.trans hb'))
        have hlen_t : terms.length = d_F + 1 := by simp [terms]
        have hmap_eq : (terms.map fun t => (t.1, t.2.1)) = (List.finRange (d_F + 1)).map fun m =>
            ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val, sErr.2 m) := by
          simp [terms]
        rw [hmap_eq, hlen_t] at hlc
        let rawTerms := (List.finRange (d_F + 1)).map fun m =>
          ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val, sErr.2 m)
        set sDelta := emitVecLinComb rawTerms b'
        have hvH' := ((hH.2 j).mono hpre_G).mono (hb'.trans hlc.1)
        have hadd := emitVecAdd_spec (((hs.mono hpre_G).mono hb').mono hlc.1) hvH' hlc.2.2
        have hsum_eq : next.2.coeff j.val =
            truncDeg D (H_t.coeff j.val + (terms.map fun t => MvPolynomial.C t.1 * t.2.2).sum) := by
          rw [hdeltaH_coeff j hj]
          dsimp only [terms]; rw [List.map_map]; rfl
        refine ⟨hlc.1.trans hadd.1, ?_, ?_⟩
        · have h1 : sDelta.1.gates.length ≤ b'.gates.length + (d_F + 1) * (2 * D + 3) := hlc.2.1
          have h2 : (emitVecAdd sDelta.1 (vH j) sDelta.2).1.gates.length ≤
              sDelta.1.gates.length + (D + 1) := hadd.2.1
          change (emitVecAdd sDelta.1 (vH j) sDelta.2).1.gates.length ≤ _
          omega
        · rw [hsum_eq]; exact hadd.2.2.of_truncDeg
      · dsimp only
        simp only [hj, ↓reduceIte]
        have hjeq : j.val = d_h := by have := j.isLt; omega
        refine ⟨AlgBuilder.IsPrefix.refl b', by omega, ?_⟩
        rw [hjeq, htopH, ← hjeq]
        exact (hH.2 j).mono (hpre_G.trans hb'))
    (d_h + 1) (le_refl _)
  set sH := emitPolyLoop d_h D (fun b' j =>
    if j.val < d_h then
      let sDelta := emitVecLinComb ((List.finRange (d_F + 1)).map fun m =>
        ((bezoutDeltaH g₀ h₀ u₀ v₀ m.val).coeff j.val, sErr.2 m)) b'
      emitVecAdd sDelta.1 (vH j) sDelta.2
    else (b', vH j)) (d_h + 1) sG.1
  dsimp only [emitHenselStep]
  refine ⟨hpre_G.trans hsH.1, ?_, ⟨hstep_degG, fun i => (hsG.2.2 i i.isLt).mono hsH.1⟩,
    ⟨hstep_degH, fun j => hsH.2.2 j j.isLt⟩⟩
  have h1 := hsProd.2.1
  have h2 := hsErr.2.1
  have h3 := hsG.2.1
  have h4 := hsH.2.1
  dsimp only [henselStepGateCost]
  have hadd_cost : (d_g + 1) * ((d_g + d_h + 1) * (2 * D + 3) + (D + 1)) +
      (d_h + 1) * ((d_g + d_h + 1) * (2 * D + 3) + (D + 1)) =
      (d_g + d_h + 2) * ((d_g + d_h + 1) * (2 * D + 3) + (D + 1)) := by ring
  change sH.1.gates.length ≤ _
  dsimp only [sH, sG, sErr, sProd, d_F] at h1 h2 h3 h4 ⊢
  omega

/-- Iterate `emitHenselStep` `steps` times on a shared `AlgBuilder F ℓ`. -/
noncomputable def emitHenselIter {F : Type} [Field F] {ℓ : Nat} (D d_g d_h : Nat)
    (g₀ h₀ u₀ v₀ : Polynomial F) (vF : PolyHomog (d_g + d_h) D) :
    Nat → AlgBuilder F ℓ → PolyHomog d_g D → PolyHomog d_h D →
      AlgBuilder F ℓ × PolyHomog d_g D × PolyHomog d_h D
  | 0, b, vG, vH => (b, vG, vH)
  | t + 1, b, vG, vH =>
      let prev := emitHenselIter D d_g d_h g₀ h₀ u₀ v₀ vF t b vG vH
      emitHenselStep D d_g d_h g₀ h₀ u₀ v₀ vF prev.1 prev.2.1 prev.2.2

/-- Exact specification of `emitHenselIter` matching `henselPolyIter`. -/
theorem emitHenselIter_spec {F : Type} [Field F] {ℓ : Nat} (D d_g d_h : Nat)
    (hdg_pos : 1 ≤ d_g) (G_Y H_Y : Polynomial (MvPolynomial (Fin ℓ) F))
    (hg_mon : G_Y.Monic) (hg_deg : G_Y.natDegree = d_g)
    (hh_mon : H_Y.Monic) (hh_deg : H_Y.natDegree = d_h)
    (g₀ h₀ u₀ v₀ : Polynomial F)
    (hg0 : G_Y.map (MvPolynomial.eval 0 : _ →+* F) = g₀)
    (hh0 : H_Y.map (MvPolynomial.eval 0 : _ →+* F) = h₀)
    (hbez : u₀ * g₀ + v₀ * h₀ = 1)
    (vF : PolyHomog (d_g + d_h) D) {b : AlgBuilder F ℓ} (hs : b.Seeded)
    (hF : PolyHomogRep b vF (G_Y * H_Y))
    (vG0 : PolyHomog d_g D) (vH0 : PolyHomog d_h D)
    (hG0 : PolyHomogRep b vG0 (g₀.map MvPolynomial.C))
    (hH0 : PolyHomogRep b vH0 (h₀.map MvPolynomial.C)) :
    ∀ t : Nat, t ≤ D →
      let res := emitHenselIter D d_g d_h g₀ h₀ u₀ v₀ vF t b vG0 vH0
      let alg := henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) t
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + t * henselStepGateCost D d_g d_h ∧
      PolyHomogRep res.1 res.2.1 alg.1 ∧
      PolyHomogRep res.1 res.2.2 alg.2
  | 0, _ => ⟨AlgBuilder.IsPrefix.refl b, by simp [emitHenselIter], hG0, hH0⟩
  | t + 1, htD => by
      have hih := emitHenselIter_spec D d_g d_h hdg_pos G_Y H_Y hg_mon hg_deg hh_mon hh_deg
        g₀ h₀ u₀ v₀ hg0 hh0 hbez vF hs hF vG0 vH0 hG0 hH0 t (Nat.le_of_succ_le htD)
      set prevC := emitHenselIter D d_g d_h g₀ h₀ u₀ v₀ vF t b vG0 vH0
      set prevA := henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) t
      have hinv_t := henselPolyIter_invariant D d_g d_h hdg_pos G_Y H_Y hg_mon hg_deg hh_mon hh_deg
        g₀ h₀ u₀ v₀ hg0 hh0 hbez t (Nat.le_of_succ_le htD)
      have hinv_s := henselPolyIter_invariant D d_g d_h hdg_pos G_Y H_Y hg_mon hg_deg hh_mon hh_deg
        g₀ h₀ u₀ v₀ hg0 hh0 hbez (t + 1) htD
      have htopG : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) prevA.1 prevA.2).1.coeff d_g =
          prevA.1.coeff d_g := by
        have h1 : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) prevA.1 prevA.2).1.coeff d_g = 1 := by
          have := hinv_s.1.leadingCoeff; rw [Polynomial.leadingCoeff, hinv_s.2.1] at this; exact this
        have h2 : prevA.1.coeff d_g = 1 := by
          have := hinv_t.1.leadingCoeff; rw [Polynomial.leadingCoeff, hinv_t.2.1] at this; exact this
        rw [h1, h2]
      have htopH : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) prevA.1 prevA.2).2.coeff d_h =
          prevA.2.coeff d_h := by
        have h1 : (henselPolyStep D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) prevA.1 prevA.2).2.coeff d_h = 1 := by
          have := hinv_s.2.2.1.leadingCoeff; rw [Polynomial.leadingCoeff, hinv_s.2.2.2.1] at this; exact this
        have h2 : prevA.2.coeff d_h = 1 := by
          have := hinv_t.2.2.1.leadingCoeff; rw [Polynomial.leadingCoeff, hinv_t.2.2.2.1] at this; exact this
        rw [h1, h2]
      have hsStep := emitHenselStep_spec D d_g d_h g₀ h₀ u₀ v₀ vF (hs.mono hih.1)
        (hF.mono hih.1) hih.2.2.1 hih.2.2.2
        (le_of_eq hinv_s.2.1) (le_of_eq hinv_s.2.2.2.1) htopG htopH
      refine ⟨hih.1.trans hsStep.1, ?_, hsStep.2.2.1, hsStep.2.2.2⟩
      have h1 := hih.2.1
      have h2 := hsStep.2.1
      dsimp only [emitHenselIter]
      change (emitHenselStep D d_g d_h g₀ h₀ u₀ v₀ vF prevC.1 prevC.2.1 prevC.2.2).1.gates.length ≤ _
      dsimp only [prevC] at h1 h2 ⊢
      rw [Nat.succ_mul]
      omega

end HomogPolyCircuits

/-! ## Section 3: Variable Lifting & Degree-Preserving Factor Circuit -/

section FactorCircuitLift

/-- Map gate variable indices along `f : Fin m → Fin n`. -/
def mapGateVars {R : Type} {m n : Nat} (f : Fin m → Fin n) : AlgGate R m → AlgGate R n
  | .const c => .const c
  | .var v => .var (f v)
  | .add i j => .add i j
  | .mul i j => .mul i j

private theorem evalAlgGates_mapVars {R S : Type} [CommRing R] [CommRing S] {m n : Nat}
    (f : Fin m → Fin n) (ι : R →+* S) (x : Fin n → S) (gs : List (AlgGate R m)) (vals : List S) :
    evalAlgGates (⇑ι) x vals (gs.map (mapGateVars f)) =
      evalAlgGates (⇑ι) (fun j => x (f j)) vals gs := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      have hg : evalAlgGate (⇑ι) x vals (mapGateVars f g) =
          evalAlgGate (⇑ι) (fun j => x (f j)) vals g := by
        cases g with
        | const _ => rfl
        | var _ => rfl
        | add _ _ => rfl
        | mul _ _ => rfl
      simp only [List.map_cons, evalAlgGates, hg]
      exact ih _

private theorem evalGateDegs_mapVars {R : Type} {m n : Nat} (f : Fin m → Fin n)
    (gs : List (AlgGate R m)) (degs : List Nat) :
    evalGateDegs degs (gs.map (mapGateVars f)) = evalGateDegs degs gs := by
  induction gs generalizing degs with
  | nil => rfl
  | cons g gs ih =>
      have hg : evalGateDeg degs (mapGateVars f g) = evalGateDeg degs g := by
        cases g <;> rfl
      simp only [List.map_cons, evalGateDegs, hg]
      exact ih _

/-- Lift an `ℓ`-variable `AlgBuilder F ℓ` into `AlgBuilder F (ℓ + 1)` by shifting variables via
`Fin.succ`, adding `0` gates and preserving gate indices, `Seeded`, and `wireDeg`. -/
def liftSuccBuilder {R : Type} {ℓ : Nat} (b : AlgBuilder R ℓ) : AlgBuilder R (ℓ + 1) :=
  { gates := b.gates.map (mapGateVars Fin.succ) }

/-- Lifting preserves gate count (`(liftSuccBuilder b).gates.length = b.gates.length`). -/
theorem liftSuccBuilder_length {R : Type} {ℓ : Nat} (b : AlgBuilder R ℓ) :
    (liftSuccBuilder b).gates.length = b.gates.length :=
  List.length_map _

/-- Lifting preserves `Seeded`. -/
theorem liftSuccBuilder_seeded {R : Type} [CommRing R] {ℓ : Nat} {b : AlgBuilder R ℓ}
    (hs : b.Seeded) : (liftSuccBuilder b).Seeded := by
  obtain ⟨extra, hextra⟩ := hs
  refine ⟨extra.map (mapGateVars Fin.succ), ?_⟩
  change b.gates.map (mapGateVars Fin.succ) =
    (AlgBuilder.init R (ℓ + 1)).gates ++ extra.map (mapGateVars Fin.succ)
  rw [hextra, List.map_append]
  rfl

/-- Lifting preserves `wireDeg` identically at every wire index. -/
theorem liftSuccBuilder_wireDeg {R : Type} {ℓ : Nat} (b : AlgBuilder R ℓ) (w : Nat) :
    (liftSuccBuilder b).wireDeg w = b.wireDeg w := by
  unfold AlgBuilder.wireDeg liftSuccBuilder
  rw [evalGateDegs_mapVars]

/-- Evaluating a lifted wire in `MvPolynomial (Fin (ℓ + 1)) R` applies `MvPolynomial.rename Fin.succ`. -/
theorem liftSuccBuilder_evalWire {R : Type} [CommRing R] {ℓ : Nat} (b : AlgBuilder R ℓ)
    (w : Nat) :
    (liftSuccBuilder b).evalWire MvPolynomial.C MvPolynomial.X w =
      MvPolynomial.rename Fin.succ (b.evalWire MvPolynomial.C MvPolynomial.X w) := by
  have h1 : (liftSuccBuilder b).evalWire MvPolynomial.C MvPolynomial.X w =
      (b.toCircuit w).evalHom MvPolynomial.C (fun j : Fin ℓ => MvPolynomial.X j.succ) := by
    change (evalAlgGates MvPolynomial.C MvPolynomial.X []
      (b.gates.map (mapGateVars Fin.succ))).getD w 0 = _
    rw [evalAlgGates_mapVars]
    rfl
  rw [h1, ← AlgCircuit.eval₂Hom_toMvPoly]
  change MvPolynomial.eval₂ MvPolynomial.C (fun j : Fin ℓ => MvPolynomial.X j.succ)
    (b.toCircuit w).toMvPoly = MvPolynomial.rename Fin.succ (b.evalWire MvPolynomial.C MvPolynomial.X w)
  rw [MvPolynomial.rename_eq_aeval]
  rfl

private theorem finSuccEquiv_rename_succ {R : Type} [CommRing R] {ℓ : Nat}
    (p : MvPolynomial (Fin ℓ) R) :
    MvPolynomial.finSuccEquiv R ℓ (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [MvPolynomial.rename_C]
      exact (MvPolynomial.finSuccEquiv R ℓ).commutes c
  | add p q ihp ihq =>
      rw [map_add, map_add, Polynomial.C_add, ihp, ihq]
  | mul_X p j ih =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, MvPolynomial.finSuccEquiv_X_succ,
        ih, ← Polynomial.C_mul]

/-- Emit powers `X_0 ^ 0, ..., X_0 ^ d` in `AlgBuilder F (ℓ + 1)` with `wireDeg = i`. -/
private def emitYPows {F : Type} {ℓ : Nat} (yWire : Nat) :
    Nat → AlgBuilder F (ℓ + 1) → AlgBuilder F (ℓ + 1) × (Nat → Nat)
  | 0, b => (b, fun _ => 1)
  | d + 1, b =>
      let prev := emitYPows yWire d b
      let sm := prev.1.emitMul (prev.2 d) yWire
      (sm.1, fun i => if i = d + 1 then sm.2 else prev.2 i)

private theorem emitYPows_spec {F : Type} [CommRing F] {ℓ : Nat} (yWire : Nat) :
    ∀ (d : Nat) (b : AlgBuilder F (ℓ + 1)), b.Seeded →
      yWire < b.gates.length →
      b.evalWire MvPolynomial.C MvPolynomial.X yWire = MvPolynomial.X 0 →
      b.wireDeg yWire = 1 →
      let res := emitYPows yWire d b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + d ∧
      (∀ i ≤ d,
        res.2 i < res.1.gates.length ∧
        res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 i) = MvPolynomial.X 0 ^ i ∧
        res.1.wireDeg (res.2 i) ≤ i)
  | 0, b, hs, _, _, _ => by
      have hb := hs.base_wires MvPolynomial.C MvPolynomial.X
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp [emitYPows], fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [emitYPows]
      refine ⟨by omega, ?_, ?_⟩
      · simpa using hb.2.2.1
      · rw [hb.2.2.2.2.2.1]
  | d + 1, b, hs, hy_lt, hy_ev, hy_deg => by
      have hih := emitYPows_spec yWire d b hs hy_lt hy_ev hy_deg
      set prev := emitYPows yWire d b
      have hd := hih.2.2 d (le_refl d)
      have hm := prev.1.emitMul_spec (prev.2 d) yWire MvPolynomial.C MvPolynomial.X
      set sm := prev.1.emitMul (prev.2 d) yWire
      have hdef : emitYPows yWire (d + 1) b =
          (sm.1, fun i => if i = d + 1 then sm.2 else prev.2 i) := rfl
      rw [hdef]
      dsimp only
      refine ⟨hih.1.trans hm.1, ?_, ?_⟩
      · have h1 := hih.2.1; have h2 := hm.2.1; omega
      · intro i hi
        by_cases hid : i = d + 1
        · subst hid
          simp only [↓reduceIte]
          refine ⟨hm.2.2.1, ?_, ?_⟩
          · rw [hm.2.2.2.1, hd.2.1, hih.1.evalWire_eq hy_lt, hy_ev, pow_succ]
          · rw [hm.2.2.2.2, hih.1.wireDeg_eq hy_lt, hy_deg]
            exact Nat.add_le_add_right hd.2.2 1
        · have hid_le : i ≤ d := by omega
          simp only [hid, ↓reduceIte]
          have hdi := hih.2.2 i hid_le
          refine ⟨Nat.lt_of_lt_of_le hdi.1 hm.1.length_le, ?_, ?_⟩
          · rw [hm.1.evalWire_eq hdi.1]; exact hdi.2.1
          · rw [hm.1.wireDeg_eq hdi.1]; exact hdi.2.2

/-- Reconstruct an `(ℓ + 1)`-variable circuit from `vG : PolyHomog d_g D`, summing ONLY
homogeneous components `k ≤ D - i` per `Y^i` so `formalDegree ≤ D` whenever `d_g ≤ D`. -/
def emitReconstructMonic {F : Type} {ℓ : Nat} (D d_g : Nat)
    (b : AlgBuilder F ℓ) (vG : PolyHomog d_g D) : AlgCircuit F (ℓ + 1) :=
  let bL := liftSuccBuilder b
  let sy := bL.emitVar 0
  let sPows := emitYPows sy.2 d_g sy.1
  let sTerms := emitWireLoop d_g (fun b' i =>
    let ks := (List.finRange (D - i.val + 1)).map fun k =>
      vG ⟨i.val, by omega⟩ ⟨k.val, by
        have hk : k.val < D - i.val + 1 := k.isLt
        omega⟩
    let sSum := b'.emitSum ks
    sSum.1.emitMul sSum.2 (sPows.2 i.val)) d_g sPows.1
  let allWires := sPows.2 d_g :: (List.finRange d_g).map fun i => sTerms.2 i.val
  let sOut := sTerms.1.emitSum allWires
  sOut.1.toCircuit sOut.2

/-- Exact specification of `emitReconstructMonic`: recovers `G_Y` with `formalDegree ≤ D`. -/
theorem emitReconstructMonic_spec {F : Type} [CommRing F] {ℓ : Nat} (D d_g : Nat)
    (hdle : d_g ≤ D) {b : AlgBuilder F ℓ} (hs : b.Seeded) {vG : PolyHomog d_g D}
    {G_Y : Polynomial (MvPolynomial (Fin ℓ) F)}
    (hG : PolyHomogRep b vG G_Y) (hG_deg : G_Y.natDegree = d_g) (hG_top : G_Y.coeff d_g = 1)
    (hG_zdeg : ∀ i : Nat, (G_Y.coeff i).totalDegree ≤ D - i) :
    let C := emitReconstructMonic D d_g b vG
    MvPolynomial.finSuccEquiv F ℓ C.toMvPoly = G_Y ∧
    C.formalDegree ≤ D ∧
    C.numGates ≤ b.gates.length + d_g * (D + 4) + 2 := by
  let bL := liftSuccBuilder b
  have hsL : bL.Seeded := liftSuccBuilder_seeded hs
  have hsy := bL.emitVar_spec (0 : Fin (ℓ + 1)) MvPolynomial.C MvPolynomial.X
  set sy := bL.emitVar 0
  have hsPows := emitYPows_spec sy.2 d_g sy.1 (hsL.mono hsy.1) hsy.2.2.1 hsy.2.2.2.1 hsy.2.2.2.2
  set sPows := emitYPows sy.2 d_g sy.1
  have hpre_pows : bL.IsPrefix sPows.1 := hsy.1.trans hsPows.1
  let step : AlgBuilder F (ℓ + 1) → Fin d_g → AlgBuilder F (ℓ + 1) × Nat := fun b' i =>
    let ks := (List.finRange (D - i.val + 1)).map fun k =>
      vG ⟨i.val, by omega⟩ ⟨k.val, by
        have hk : k.val < D - i.val + 1 := k.isLt
        omega⟩
    let sSum := b'.emitSum ks
    sSum.1.emitMul sSum.2 (sPows.2 i.val)
  have hstep : ∀ b' : AlgBuilder F (ℓ + 1), sPows.1.IsPrefix b' → ∀ i : Fin d_g,
      let res := step b' i
      b'.IsPrefix res.1 ∧
      res.1.gates.length ≤ b'.gates.length + (D + 2) ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire MvPolynomial.C MvPolynomial.X res.2 =
        MvPolynomial.rename Fin.succ (G_Y.coeff i.val) * MvPolynomial.X 0 ^ i.val ∧
      res.1.wireDeg res.2 ≤ D := by
    intro b' hb' i
    let i_dg : Fin (d_g + 1) := ⟨i.val, by omega⟩
    have hvG := hG.2 i_dg
    let ks := (List.finRange (D - i.val + 1)).map fun k =>
      vG i_dg ⟨k.val, by
        have hk : k.val < D - i.val + 1 := k.isLt
        omega⟩
    have hpre_all : bL.IsPrefix b' := hpre_pows.trans hb'
    have hks_lt : ∀ w ∈ ks, w < b'.gates.length := fun w hw => by
      rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
      let kD : Fin (D + 1) := ⟨k.val, by have hk := k.isLt; omega⟩
      have hlt0 : vG i_dg kD < b.gates.length := hvG.1 kD
      rw [← liftSuccBuilder_length b] at hlt0
      exact Nat.lt_of_lt_of_le hlt0 hpre_all.length_le
    have hsum := AlgBuilder.emitSum_spec ks ((hsL.mono hpre_pows).mono hb') hks_lt
      MvPolynomial.C MvPolynomial.X
    set sSum := b'.emitSum ks
    have hpow_i := hsPows.2.2 i.val (Nat.le_of_lt i.isLt)
    have hpow_lt : sPows.2 i.val < sSum.1.gates.length :=
      Nat.lt_of_lt_of_le hpow_i.1 (hb'.trans hsum.1).length_le
    have hmul := sSum.1.emitMul_spec sSum.2 (sPows.2 i.val) MvPolynomial.C MvPolynomial.X
    dsimp only [step]
    refine ⟨hsum.1.trans hmul.1, ?_, hmul.2.2.1, ?_, ?_⟩
    · have h1 := hsum.2.1
      have h2 := hmul.2.1
      have hkl : ks.length = D - i.val + 1 := by simp [ks]
      change (sSum.1.emitMul sSum.2 (sPows.2 i.val)).1.gates.length ≤ _
      dsimp only [sSum] at h1 h2 ⊢
      omega
    · have hsSum_ev : sSum.1.evalWire MvPolynomial.C MvPolynomial.X sSum.2 =
          MvPolynomial.rename Fin.succ (G_Y.coeff i.val) := by
        rw [hsum.2.2.2.1]
        have hmap : (ks.map (b'.evalWire MvPolynomial.C MvPolynomial.X)).sum =
            ∑ k : Fin (D - i.val + 1), MvPolynomial.rename Fin.succ
              (MvPolynomial.homogeneousComponent k.val (G_Y.coeff i.val)) := by
          dsimp only [ks]
          rw [List.map_map, ← Fin.sum_univ_def]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Function.comp_apply]
          let kD : Fin (D + 1) := ⟨k.val, by have hk := k.isLt; omega⟩
          have hlt0 : vG i_dg kD < b.gates.length := hvG.1 kD
          rw [hpre_all.evalWire_eq (by rw [liftSuccBuilder_length]; exact hlt0),
            liftSuccBuilder_evalWire]
          congr 1
          exact hvG.2.1 kD
        rw [hmap, ← map_sum, Fin.sum_univ_eq_sum_range
          (fun k => MvPolynomial.homogeneousComponent k (G_Y.coeff i.val)) (D - i.val + 1)]
        change MvPolynomial.rename Fin.succ (truncDeg (D - i.val) (G_Y.coeff i.val)) = _
        rw [truncDeg_eq_self (hG_zdeg i.val)]
      rw [hmul.2.2.2.1, hsum.1.evalWire_eq (Nat.lt_of_lt_of_le hpow_i.1 hb'.length_le),
        hb'.evalWire_eq hpow_i.1, hpow_i.2.1, hsSum_ev]
    · have hsSum_deg : sSum.1.wireDeg sSum.2 ≤ D - i.val := by
        refine hsum.2.2.2.2 (D - i.val) fun w hw => ?_
        rcases List.mem_map.mp hw with ⟨k, _, rfl⟩
        let kD : Fin (D + 1) := ⟨k.val, by have hk := k.isLt; omega⟩
        have hlt0 : vG i_dg kD < b.gates.length := hvG.1 kD
        rw [hpre_all.wireDeg_eq (by rw [liftSuccBuilder_length]; exact hlt0),
          liftSuccBuilder_wireDeg]
        have hk_le : k.val ≤ D - i.val := Nat.lt_succ_iff.mp k.isLt
        exact le_trans (hvG.2.2 kD) hk_le
      rw [hmul.2.2.2.2, hsum.1.wireDeg_eq (Nat.lt_of_lt_of_le hpow_i.1 hb'.length_le),
        hb'.wireDeg_eq hpow_i.1]
      have hd1 := hpow_i.2.2
      have hi_le : i.val ≤ D := Nat.le_trans (Nat.le_of_lt i.isLt) hdle
      omega
  have hsTerms := emitWireLoop_spec d_g step (D + 2)
    (fun i => MvPolynomial.rename Fin.succ (G_Y.coeff i.val) * MvPolynomial.X 0 ^ i.val)
    (fun _ => D) sPows.1 (hsL.mono hpre_pows) hstep d_g (le_refl _)
  set sTerms := emitWireLoop d_g step d_g sPows.1
  let allWires := sPows.2 d_g :: (List.finRange d_g).map fun i => sTerms.2 i.val
  have hpow_dg := hsPows.2.2 d_g (le_refl d_g)
  have hall_lt : ∀ w ∈ allWires, w < sTerms.1.gates.length := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Nat.lt_of_lt_of_le hpow_dg.1 hsTerms.1.length_le
    · rcases List.mem_map.mp hw' with ⟨i, _, rfl⟩
      exact (hsTerms.2.2 i i.isLt).1
  have hsOut := AlgBuilder.emitSum_spec allWires ((hsL.mono hpre_pows).mono hsTerms.1) hall_lt
    MvPolynomial.C MvPolynomial.X
  set sOut := sTerms.1.emitSum allWires
  dsimp only [emitReconstructMonic]
  refine ⟨?_, ?_, ?_⟩
  · change MvPolynomial.finSuccEquiv F ℓ (sOut.1.evalWire MvPolynomial.C MvPolynomial.X sOut.2) = G_Y
    rw [hsOut.2.2.2.1]
    have hmap : (allWires.map (sTerms.1.evalWire MvPolynomial.C MvPolynomial.X)).sum =
        MvPolynomial.X 0 ^ d_g +
          ∑ i : Fin d_g,
            MvPolynomial.rename Fin.succ (G_Y.coeff i.val) * MvPolynomial.X 0 ^ i.val := by
      dsimp only [allWires]
      rw [List.map_cons, List.sum_cons, List.map_map, ← Fin.sum_univ_def]
      congr 1
      · rw [hsTerms.1.evalWire_eq hpow_dg.1]; exact hpow_dg.2.1
      · refine Finset.sum_congr rfl fun i _ => (hsTerms.2.2 i i.isLt).2.1
    rw [hmap, map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero, map_sum]
    have hsum_terms : (∑ i : Fin d_g, (MvPolynomial.finSuccEquiv F ℓ)
        (MvPolynomial.rename Fin.succ (G_Y.coeff i.val) * MvPolynomial.X 0 ^ i.val)) =
        ∑ i ∈ Finset.range d_g, Polynomial.C (G_Y.coeff i) * Polynomial.X ^ i := by
      rw [Fin.sum_univ_eq_sum_range
        (fun i => (MvPolynomial.finSuccEquiv F ℓ)
          (MvPolynomial.rename Fin.succ (G_Y.coeff i) * MvPolynomial.X 0 ^ i)) d_g]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_rename_succ]
    rw [hsum_terms, add_comm]
    have hlt_dg : G_Y.natDegree < d_g + 1 := by omega
    conv_rhs => rw [Polynomial.as_sum_range' G_Y (d_g + 1) hlt_dg, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Polynomial.C_mul_X_pow_eq_monomial
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, hG_top, Polynomial.C_1, one_mul]
  · change sOut.1.wireDeg sOut.2 ≤ D
    refine hsOut.2.2.2.2 D fun w hw => ?_
    rcases List.mem_cons.mp hw with rfl | hw'
    · rw [hsTerms.1.wireDeg_eq hpow_dg.1]
      exact le_trans hpow_dg.2.2 hdle
    · rcases List.mem_map.mp hw' with ⟨i, _, rfl⟩
      exact (hsTerms.2.2 i i.isLt).2.2
  · have hlen_bound : sOut.1.gates.length ≤ b.gates.length + d_g * (D + 4) + 2 := by
      calc sOut.1.gates.length
          = sTerms.1.gates.length + allWires.length := hsOut.2.1
        _ ≤ (sPows.1.gates.length + d_g * (D + 2)) + (d_g + 1) := by
              have h2 : sTerms.1.gates.length ≤ sPows.1.gates.length + d_g * (D + 2) := hsTerms.2.1
              have hall_len : allWires.length = d_g + 1 := by simp [allWires]
              omega
        _ ≤ ((sy.1.gates.length + d_g) + d_g * (D + 2)) + (d_g + 1) := by
              have h3 : sPows.1.gates.length ≤ sy.1.gates.length + d_g := hsPows.2.1
              omega
        _ = ((b.gates.length + 1 + d_g) + d_g * (D + 2)) + (d_g + 1) := by
              rw [hsy.2.1, liftSuccBuilder_length b]
        _ = b.gates.length + d_g * (D + 4) + 2 := by ring
    exact hlen_bound

/-- Emit the variable wires `z_0 .. z_{ℓ-1}` on `AlgBuilder.init F ℓ`. -/
private def emitZVars {F : Type} {ℓ : Nat} (b : AlgBuilder F ℓ) :
    AlgBuilder F ℓ × (Fin ℓ → Nat) :=
  let res := emitWireLoop ℓ (fun b' j => b'.emitVar j) ℓ b
  (res.1, fun j => res.2 j.val)

private theorem emitZVars_spec {F : Type} [CommRing F] {ℓ : Nat}
    {b : AlgBuilder F ℓ} (hs : b.Seeded) :
    let res := emitZVars b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + ℓ ∧
    (∀ j : Fin ℓ, res.2 j < res.1.gates.length) ∧
    (∀ j : Fin ℓ, res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 j) = MvPolynomial.X j) ∧
    (∀ j : Fin ℓ, res.1.wireDeg (res.2 j) ≤ 1) := by
  have hloop := emitWireLoop_spec ℓ (fun b' j => b'.emitVar j) 1
    (fun j => (MvPolynomial.X j : MvPolynomial (Fin ℓ) F)) (fun _ => 1) b hs
    (fun b' _ j => by
      have hv := b'.emitVar_spec j MvPolynomial.C MvPolynomial.X
      exact ⟨hv.1, by omega, hv.2.2.1, hv.2.2.2.1, by rw [hv.2.2.2.2]⟩)
    ℓ (le_refl _)
  dsimp only [emitZVars]
  refine ⟨hloop.1, by simpa using hloop.2.1, fun j => (hloop.2.2 j j.isLt).1,
    fun j => (hloop.2.2 j j.isLt).2.1, fun j => (hloop.2.2 j j.isLt).2.2⟩

/-- Closed-form polynomial gate bound for `hensel_monic_factor_circuit`. -/
def henselFactorGateBound (ℓ D d_g d_h n_red : Nat) : Nat :=
  let d_F := d_g + d_h
  3 + ℓ + (d_F + 1) * (1 + n_red * (2 * (D + 1) ^ 2)) + (d_F + 1) ^ 2 * (2 * D + 3) +
    (d_g + 1) + (d_h + 1) + D * henselStepGateCost D d_g d_h + d_g * (D + 4) + 2

/-- **Constructive Multivariate Hensel Factor Lifting (`hensel_monic_factor_circuit`):**
Given `f_t = g_t * h_t` with `g_t, h_t` monic in `Y = X_0` and coprime specializations at `z = 0`,
and a circuit `C_red` computing `f_t`, constructs an explicit circuit `C_gt : AlgCircuit F (ℓ + 1)`
computing `g_t` with `C_gt.formalDegree ≤ g_t.totalDegree` and
`C_gt.numGates ≤ henselFactorGateBound ℓ g_t.totalDegree d_g d_h C_red.numGates`. -/
theorem hensel_monic_factor_circuit {F : Type} [Field F] [CharZero F] [DecidableEq F] {ℓ : Nat}
    (C_red : AlgCircuit F (ℓ + 1)) {f_t g_t h_t : MvPolynomial (Fin (ℓ + 1)) F}
    (hCred : C_red.toMvPoly = f_t) (hft : f_t = g_t * h_t)
    (hg_mon : (MvPolynomial.finSuccEquiv F ℓ g_t).Monic)
    (hh_mon : (MvPolynomial.finSuccEquiv F ℓ h_t).Monic)
    (hcop : IsCoprime
      ((MvPolynomial.finSuccEquiv F ℓ g_t).map (MvPolynomial.eval 0 : _ →+* F))
      ((MvPolynomial.finSuccEquiv F ℓ h_t).map (MvPolynomial.eval 0 : _ →+* F))) :
    let d_g := (MvPolynomial.finSuccEquiv F ℓ g_t).natDegree
    let d_h := (MvPolynomial.finSuccEquiv F ℓ h_t).natDegree
    ∃ C_gt : AlgCircuit F (ℓ + 1),
      C_gt.toMvPoly = g_t ∧
      C_gt.formalDegree ≤ g_t.totalDegree ∧
      C_gt.numGates ≤ henselFactorGateBound ℓ g_t.totalDegree d_g d_h C_red.numGates := by
  intro d_g d_h
  by_cases hdg0 : d_g = 0
  · have hgY1 : MvPolynomial.finSuccEquiv F ℓ g_t = 1 :=
      hg_mon.natDegree_eq_zero.mp hdg0
    have hgt1 : g_t = 1 := (MvPolynomial.finSuccEquiv F ℓ).injective (by simpa using hgY1)
    let C1 : AlgCircuit F (ℓ + 1) := { gates := [.const 1], out := 0 }
    refine ⟨C1, ?_, ?_, ?_⟩
    · subst hgt1; rfl
    · change 0 ≤ g_t.totalDegree; exact Nat.zero_le _
    · change 1 ≤ henselFactorGateBound ℓ g_t.totalDegree d_g d_h C_red.numGates
      unfold henselFactorGateBound
      dsimp only
      omega
  · have hdg_pos : 1 ≤ d_g := by omega
    let D := g_t.totalDegree
    let d_F := d_g + d_h
    let G_Y := MvPolynomial.finSuccEquiv F ℓ g_t
    let H_Y := MvPolynomial.finSuccEquiv F ℓ h_t
    let F_Y := MvPolynomial.finSuccEquiv F ℓ f_t
    have hFY_eq : F_Y = G_Y * H_Y := by
      dsimp only [F_Y, G_Y, H_Y]
      rw [hft, map_mul]
    have hFY_deg : (MvPolynomial.finSuccEquiv F ℓ C_red.toMvPoly).natDegree ≤ d_F := by
      rw [hCred]
      change F_Y.natDegree ≤ d_g + d_h
      rw [hFY_eq, hg_mon.natDegree_mul hh_mon]
    let g₀ := G_Y.map (MvPolynomial.eval 0 : _ →+* F)
    let h₀ := H_Y.map (MvPolynomial.eval 0 : _ →+* F)
    rcases hcop with ⟨u₀, v₀, hbez⟩
    have hg0_deg : g₀.natDegree ≤ d_g := by
      dsimp only [g₀]; exact le_trans Polynomial.natDegree_map_le (le_refl _)
    have hh0_deg : h₀.natDegree ≤ d_h := by
      dsimp only [h₀]; exact le_trans Polynomial.natDegree_map_le (le_refl _)
    let b0 := AlgBuilder.init F ℓ
    have hinit := AlgBuilder.init_seeded F ℓ
    let sZ := emitZVars b0
    have hsZ := emitZVars_spec hinit.1
    let sFY := emitFYFromLagrange D d_F sZ.1 C_red sZ.2
    have hsFY := emitFYFromLagrange_spec D d_F (hinit.1.mono hsZ.1) C_red sZ.2
      hsZ.2.2.1 hsZ.2.2.2.1 hsZ.2.2.2.2 hFY_deg
    have hpre_FY : b0.IsPrefix sFY.1 := hsZ.1.trans hsFY.1
    let sG0 := emitPolyConst d_g D sFY.1 g₀
    have hsG0 := emitPolyConst_spec d_g D (hinit.1.mono hpre_FY) g₀ hg0_deg
    let sH0 := emitPolyConst d_h D sG0.1 h₀
    have hsH0 := emitPolyConst_spec d_h D (hinit.1.mono (hpre_FY.trans hsG0.1)) h₀ hh0_deg
    have hpre_GH : sFY.1.IsPrefix sH0.1 := hsG0.1.trans hsH0.1
    have hF_GH : PolyHomogRep sH0.1 sFY.2 (G_Y * H_Y) := by
      have h1 := hsFY.2.2.mono hpre_GH
      rwa [hCred, hft, map_mul] at h1
    have hG0_GH : PolyHomogRep sH0.1 sG0.2 (g₀.map MvPolynomial.C) := hsG0.2.2.mono hsH0.1
    have hH0_GH : PolyHomogRep sH0.1 sH0.2 (h₀.map MvPolynomial.C) := hsH0.2.2
    have hsIter := emitHenselIter_spec D d_g d_h hdg_pos G_Y H_Y hg_mon rfl hh_mon rfl
      g₀ h₀ u₀ v₀ rfl rfl hbez sFY.2 (hinit.1.mono (hpre_FY.trans hpre_GH))
      hF_GH sG0.2 sH0.2 hG0_GH hH0_GH D (le_refl D)
    set sIter := emitHenselIter D d_g d_h g₀ h₀ u₀ v₀ sFY.2 D sH0.1 sG0.2 sH0.2
    have hconv : (henselPolyIter D d_g d_h g₀ h₀ u₀ v₀ (G_Y * H_Y) D).1 = G_Y :=
      henselPolyIter_converges D d_g d_h hdg_pos G_Y H_Y hg_mon rfl hh_mon rfl
        (fun i => finSuccEquiv_coeff_totalDegree_le g_t i) g₀ h₀ u₀ v₀ rfl rfl hbez
    have hG_final : PolyHomogRep sIter.1 sIter.2.1 G_Y := by
      have hrep := hsIter.2.2.1
      rwa [hconv] at hrep
    have hd_le_D : d_g ≤ D := finSuccEquiv_natDegree_le_totalDegree g_t
    have hRec := emitReconstructMonic_spec D d_g hd_le_D
      (hinit.1.mono ((hpre_FY.trans hpre_GH).trans hsIter.1))
      hG_final rfl hg_mon.leadingCoeff (fun i => by
        have hsum := finSuccEquiv_coeff_totalDegree_add_le g_t i
        dsimp only [G_Y, D]
        omega)
    set C_gt := emitReconstructMonic D d_g sIter.1 sIter.2.1
    refine ⟨C_gt, (MvPolynomial.finSuccEquiv F ℓ).injective hRec.1, hRec.2.1, ?_⟩
    have ha : C_gt.gates.length ≤ sIter.1.gates.length + d_g * (D + 4) + 2 := hRec.2.2
    have hb : sIter.1.gates.length ≤ sH0.1.gates.length + D * henselStepGateCost D d_g d_h :=
      hsIter.2.1
    have hc : sH0.1.gates.length ≤ sG0.1.gates.length + (d_h + 1) := hsH0.2.1
    have hd : sG0.1.gates.length ≤ sFY.1.gates.length + (d_g + 1) := hsG0.2.1
    have he : sFY.1.gates.length ≤ sZ.1.gates.length +
        (d_F + 1) * (1 + C_red.numGates * (2 * (D + 1) ^ 2)) + (d_F + 1) ^ 2 * (2 * D + 3) :=
      hsFY.2.1
    have hf : sZ.1.gates.length ≤ b0.gates.length + ℓ := hsZ.2.1
    have hg : b0.gates.length = 3 := hinit.2
    change C_gt.gates.length ≤ henselFactorGateBound ℓ D d_g d_h C_red.numGates
    unfold henselFactorGateBound
    dsimp only [d_F, C_gt, sIter, sH0, sG0, sFY, sZ, b0] at ha hb hc hd he hf hg ⊢
    omega

end FactorCircuitLift

end PNP.MultivariateHenselFactorLifting
