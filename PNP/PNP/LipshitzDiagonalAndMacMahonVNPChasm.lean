/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Order.PiLex
import Mathlib.Algebra.Order.Group.Int
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Derivation.Basic
import PNP.AnalyticDFiniteAndAlgebraicSeriesCore
import PNP.IdealProofSystemAndValiant
import PNP.MacMahonMasterVNPChasmCore

/-!
# Lipshitz Multivariate Diagonal Theorem and MacMahon Master `VP → VNP` Chasm

This module formalizes two central structural theorems bridging multivariate rational generating
functions (`VP` / `#L`), multivariate `D`-finite series, univariate `P`-recursive extraction, and
the `VP → VNP` hardness jump via coefficient extraction:

1. **Multivariate Rationality → Multivariate `D`-Finiteness & Concrete Binary Diagonal:**
   Every multivariate rational formal power series `Q · F = P` (`Q ≠ 0`) is multivariate
   `D`-finite (`mvRational_implies_mvDFinite`) in all variables via Leibniz differentiation and
   Euler operator (`x_i ∂_i`) conversion (`isMvDFinite_implies_mvThetaDFinite`). For the binary
   generating function `geom2Series K = 1 / (1 - x - y)` (`Choose(a + b, a)`), its diagonal is
   `∑ C(2n, n) t^n` satisfying the exact linear ODE `(1 - 4 t) F'(t) - 2 F(t) = 0`.
2. **Lipshitz (`J. Algebra` '88) Multivariate Diagonal Theorem (`lipshitz_diagonal_dfinite`):**
   Over any `[Field K] [CharZero K]` and any constant `k : ℕ`, the full diagonal
   `∑_{n ≥ 0} F_{n,…,n} t^n` of any `(k + 1)`-variable `D`-finite series `F` is univariate
   `D`-finite (`IsDFinitePowerSeries`) and hence `P`-recursive (`[O(√N)]` arithmetic in unary
   versus exponential binary growth). The proof reduces one variable pair at a time inside
   lexicographically ordered multivariate Hahn series `HahnSeries (Lex (Fin m → ℤ)) K`, clearing
   denominators over `Frac(K[x])` and closing by an exact binomial dimension pigeonhole.
3. **MacMahon Master Theorem `VP → VNP` Chasm (`Malod–Portier '08`):**
   The polynomial family `macMahonFamily R` computing `∏_i ∑_j A_{ij} x_j` lies unconditionally in
   `InVP R`, yet extracting the multilinear diagonal monomial `[x_0 ⋯ x_{n-1}]` from either
   `∏_i ∑_j A_{ij} x_j` (`macMahon_coeff_prod_eq_perm`) or
   `det(I - diag(x) A)^{-1}` (`macMahon_det_inv_diag_coeff_eq_perm`) produces `Matrix.permanent A`
   (`VNP` / `#P`-hard), verified both algebraically for arbitrary `[CommRing R]` and by choice-free
   `decide` on concrete `2×2` and `3×3` integer witnesses.

## References
- L. Lipshitz, *The diagonal of a D-finite power series is D-finite*, J. Algebra 113 (1988),
  373–378, `doi:10.1016/0021-8693(88)90166-4`.
- P. A. MacMahon, *Combinatory Analysis*, Vol. 1, Cambridge University Press (1915).
- G. Malod and N. Portier, *Characterizing Valiant's algebraic complexity classes*, J. Complexity
  24 (2008), 16–38, `doi:10.1016/j.jco.2006.09.006`.
-/

namespace PNP.LipshitzDiagonalAndMacMahonVNPChasm

open scoped BigOperators Matrix Polynomial PowerSeries
open PNP.AnalyticDFiniteAndAlgebraicSeriesCore
open PNP.IdealProofSystem

/-! ## Section 1: Multivariate Rationality, `D`-Finiteness, and Euler Operators -/

/-- A multivariate formal power series `F : MvPowerSeries σ K` is `D`-finite in variable `i : σ`
if some nonzero linear partial differential operator with polynomial coefficients in `MvPolynomial σ K`
annihilates `F`. -/
def MvDFiniteInVar {σ K : Type*} [CommRing K] (F : MvPowerSeries σ K) (i : σ) : Prop :=
  ∃ (m : ℕ) (p : Fin (m + 1) → MvPolynomial σ K),
    p ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧
      ∑ j : Fin (m + 1), (p j : MvPowerSeries σ K) * ((MvPowerSeries.pderiv i)^[j.val] F) = 0

/-- `F : MvPowerSeries σ K` is multivariate `D`-finite if it satisfies a nonzero linear PDE in
every variable `i : σ`. -/
def IsMvDFinite {σ K : Type*} [CommRing K] (F : MvPowerSeries σ K) : Prop :=
  ∀ i : σ, MvDFiniteInVar F i

/-- `F : MvPowerSeries σ K` is multivariate rational if `Q · F = P` for polynomials
`P, Q : MvPolynomial σ K` with `Q ≠ 0`. -/
def IsMvRational {σ K : Type*} [CommRing K] (F : MvPowerSeries σ K) : Prop :=
  ∃ (P Q : MvPolynomial σ K), Q ≠ 0 ∧ (Q : MvPowerSeries σ K) * F = (P : MvPowerSeries σ K)

/-- Multivariate Euler differential operator `mvTheta i F := X i * pderiv i F`. -/
noncomputable def mvTheta {σ K : Type*} [CommRing K] [DecidableEq σ] (i : σ)
    (F : MvPowerSeries σ K) : MvPowerSeries σ K :=
  MvPowerSeries.X i * MvPowerSeries.pderiv i F

/-- `F` is Euler-`D`-finite in variable `i` if a nonzero polynomial combination of `(mvTheta i)^[j] F`
vanishes. -/
def MvThetaDFiniteInVar {σ K : Type*} [CommRing K] [DecidableEq σ]
    (F : MvPowerSeries σ K) (i : σ) : Prop :=
  ∃ (m : ℕ) (q : Fin (m + 1) → MvPolynomial σ K),
    q ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧
      ∑ j : Fin (m + 1), (q j : MvPowerSeries σ K) * ((mvTheta i)^[j.val] F) = 0

/-- `F` is multivariate Euler-`D`-finite across all coordinates `i : σ`. -/
def IsMvThetaDFinite {σ K : Type*} [CommRing K] [DecidableEq σ]
    (F : MvPowerSeries σ K) : Prop :=
  ∀ i : σ, MvThetaDFiniteInVar F i

@[simp]
private theorem coeToMvPS_algHom_self {σ K : Type*} [CommRing K] (p : MvPolynomial σ K) :
    MvPolynomial.coeToMvPowerSeries.algHom K p = (p : MvPowerSeries σ K) := by
  rw [MvPolynomial.coeToMvPowerSeries.algHom_apply]; simp

private theorem mvPoly_coe_sum {σ K ι : Type*} [CommRing K] (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    ((∑ i ∈ s, f i : MvPolynomial σ K) : MvPowerSeries σ K) =
      ∑ i ∈ s, (f i : MvPowerSeries σ K) := by
  rw [← coeToMvPS_algHom_self, map_sum]
  exact Finset.sum_congr rfl fun i _ => coeToMvPS_algHom_self (f i)

private theorem mvPoly_coe_natCast {σ K : Type*} [CommRing K] (n : ℕ) :
    ((n : MvPolynomial σ K) : MvPowerSeries σ K) = (n : MvPowerSeries σ K) := by
  rw [← coeToMvPS_algHom_self, map_natCast]

private theorem mvPoly_coe_sub {σ K : Type*} [CommRing K] (p q : MvPolynomial σ K) :
    ((p - q : MvPolynomial σ K) : MvPowerSeries σ K) =
      (p : MvPowerSeries σ K) - (q : MvPowerSeries σ K) := by
  rw [← coeToMvPS_algHom_self, map_sub, coeToMvPS_algHom_self, coeToMvPS_algHom_self]

private theorem mvPoly_coe_injective {σ K : Type*} [CommRing K] :
    Function.Injective (fun p : MvPolynomial σ K => (p : MvPowerSeries σ K)) := by
  intro a b h; dsimp only at h; ext α; rw [← MvPolynomial.coeff_coe, h, MvPolynomial.coeff_coe]

private theorem mvps_coeff_X_mul {σ K : Type*} [CommRing K] [DecidableEq σ] (i : σ)
    (G : MvPowerSeries σ K) (α : σ →₀ ℕ) :
    (MvPowerSeries.X i * G).coeff α =
      if α i = 0 then 0 else G.coeff (α - Finsupp.single i 1) := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hi : α i = 0
  · rw [ite_eq_left hi]; refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hx : p.1 = Finsupp.single i 1
    · exfalso; have h0 := congrArg (fun f : σ →₀ ℕ => f i) (hx ▸ hp); simp [hi] at h0
    · simp [MvPowerSeries.coeff_X, hx]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_single (Finsupp.single i 1, α - Finsupp.single i 1) ?_ ?_ |>.trans ?_
    · intro p hp hne; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hx : p.1 = Finsupp.single i 1
      · exfalso; apply hne; ext1; · exact hx
        · rw [hx] at hp; ext j; have hj := congrArg (fun f : σ →₀ ℕ => f j) hp
          by_cases hji : j = i
          · subst hji; simp at hj ⊢; omega
          · simp [hji] at hj ⊢; exact hj
      · simp [MvPowerSeries.coeff_X, hx]
    · intro hnot; exfalso; apply hnot; rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext j; by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    · simp [MvPowerSeries.coeff_X]

private theorem coeff_coe_poly_mul {K : Type*} [CommRing K] (Q : K[X]) (f : PowerSeries K)
    (n : ℕ) :
    PowerSeries.coeff n ((Q : PowerSeries K) * f) =
      ∑ k ∈ Finset.range (n + 1), Q.coeff k * PowerSeries.coeff (n - k) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (Q : PowerSeries K) * PowerSeries.coeff j f) n]
  exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_coe]

private theorem pderiv_iterate_leibniz {σ K : Type*} [CommRing K] [DecidableEq σ] (i : σ) :
    ∀ (m : ℕ) (A B : MvPowerSeries σ K),
      (MvPowerSeries.pderiv i)^[m] (A * B) =
        ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : MvPowerSeries σ K) *
            ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j] B)
  | 0, A, B => by simp
  | m + 1, A, B => by
      rw [Function.iterate_succ_apply', pderiv_iterate_leibniz i m A B, map_sum]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          MvPowerSeries.pderiv i
            ((Nat.choose m j : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j] B)) =
            (Nat.choose m j : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m + 1 - j] A * (MvPowerSeries.pderiv i)^[j] B) +
            (Nat.choose m j : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B) := by
        intro j hj
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hnat : (Nat.choose m j : MvPowerSeries σ K) =
            MvPowerSeries.C (Nat.choose m j : K) := by simp
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hnat, MvPowerSeries.pderiv_C, mul_zero,
          add_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have h1 : MvPowerSeries.pderiv i ((MvPowerSeries.pderiv i)^[j] B) =
            (MvPowerSeries.pderiv i)^[j + 1] B := (Function.iterate_succ_apply' _ _ _).symm
        have h2 : MvPowerSeries.pderiv i ((MvPowerSeries.pderiv i)^[m - j] A) =
            (MvPowerSeries.pderiv i)^[m + 1 - j] A := by
          rw [show m + 1 - j = (m - j) + 1 by omega, Function.iterate_succ_apply']
        rw [← hnat, h1, h2]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hleft :
          (∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m + 1 - j] A * (MvPowerSeries.pderiv i)^[j] B)) =
          (Nat.choose m 0 : MvPowerSeries σ K) * ((MvPowerSeries.pderiv i)^[m + 1] A * B) +
            ∑ j ∈ Finset.range m,
              (Nat.choose m (j + 1) : MvPowerSeries σ K) *
                ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Function.iterate_zero, id_eq, Nat.succ_sub_succ_eq_sub]
        ring
      have hright :
          (∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B)) =
          (∑ j ∈ Finset.range m,
            (Nat.choose m j : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B)) +
            (Nat.choose m m : MvPowerSeries σ K) * (A * (MvPowerSeries.pderiv i)^[m + 1] B) := by
        rw [Finset.sum_range_succ, Nat.sub_self, Function.iterate_zero, id_eq]
      rw [hleft, hright]
      have hmid :
          (∑ j ∈ Finset.range m,
            (Nat.choose m (j + 1) : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B)) +
          (∑ j ∈ Finset.range m,
            (Nat.choose m j : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B)) =
          ∑ j ∈ Finset.range m,
            (Nat.choose (m + 1) (j + 1) : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, add_comm (Nat.choose m j) (Nat.choose m (j + 1))]
        push_cast
        ring
      symm
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub, Function.iterate_zero,
        id_eq]
      calc _ = (Nat.choose (m + 1) 0 : MvPowerSeries σ K) *
              ((MvPowerSeries.pderiv i)^[m + 1] A * B) +
            ((∑ j ∈ Finset.range m,
              (Nat.choose (m + 1) (j + 1) : MvPowerSeries σ K) *
                ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B)) +
              (Nat.choose (m + 1) (m + 1) : MvPowerSeries σ K) *
                (A * (MvPowerSeries.pderiv i)^[m + 1] B)) := by ring
        _ = (Nat.choose m 0 : MvPowerSeries σ K) * ((MvPowerSeries.pderiv i)^[m + 1] A * B) +
            (((∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : MvPowerSeries σ K) *
                ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B)) +
              ∑ j ∈ Finset.range m, (Nat.choose m j : MvPowerSeries σ K) *
                ((MvPowerSeries.pderiv i)^[m - j] A * (MvPowerSeries.pderiv i)^[j + 1] B)) +
              (Nat.choose m m : MvPowerSeries σ K) * (A * (MvPowerSeries.pderiv i)^[m + 1] B)) := by
            rw [hmid]; simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
        _ = _ := by ring

private theorem mvPolynomial_pderiv_iterate_coe {σ K : Type*} [CommRing K] [DecidableEq σ]
    (i : σ) (P : MvPolynomial σ K) :
    ∀ r : ℕ, (MvPowerSeries.pderiv i)^[r] (P : MvPowerSeries σ K) =
      (((MvPolynomial.pderiv i)^[r] P : MvPolynomial σ K) : MvPowerSeries σ K)
  | 0 => rfl
  | r + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        mvPolynomial_pderiv_iterate_coe i P r, MvPowerSeries.pderiv_coe]

private theorem mvPolynomial_pderiv_iterate_coeff_eq_zero {σ K : Type*} [CommRing K] [DecidableEq σ]
    (i : σ) (P : MvPolynomial σ K) :
    ∀ (r : ℕ) (α : σ →₀ ℕ), P.degreeOf i < α i + r →
      ((MvPolynomial.pderiv i)^[r] P).coeff α = 0
  | 0, α, hlt => by
      by_contra hne
      have hle : α i ≤ P.degreeOf i := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : σ →₀ ℕ => m i) (MvPolynomial.mem_support_iff.mpr hne)
      omega
  | r + 1, α, hlt => by
      rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv,
        mvPolynomial_pderiv_iterate_coeff_eq_zero i P r (α + Finsupp.single i 1) (by simp; omega),
        zero_mul]

/-- **Multivariate Rationality Implies Multivariate `D`-Finiteness (`mvRational_implies_mvDFinite`):**
Over any `[CommRing K]`, if `Q · F = P` with `P, Q : MvPolynomial σ K` and `Q ≠ 0`, then `F` is
multivariate `D`-finite in every coordinate `i : σ`. -/
theorem mvRational_implies_mvDFinite {σ K : Type*} [CommRing K] (F : MvPowerSeries σ K)
    (hrat : IsMvRational F) : IsMvDFinite F := by
  classical
  obtain ⟨P, Q, hQ, hQF⟩ := hrat
  intro i
  let m := P.degreeOf i + 1
  let p : Fin (m + 1) → MvPolynomial σ K := fun j =>
    (Nat.choose m j.val : MvPolynomial σ K) * ((MvPolynomial.pderiv i)^[m - j.val] Q)
  refine ⟨m, p, ?_, ?_⟩
  · have hm : p ⟨m, Nat.lt_succ_self m⟩ = Q := by
      dsimp only [p]; simp [Nat.choose_self]
    exact hm ▸ hQ
  · have hRHS : (MvPowerSeries.pderiv i)^[m] (P : MvPowerSeries σ K) = 0 := by
      rw [mvPolynomial_pderiv_iterate_coe]
      norm_cast
      ext α
      simp [mvPolynomial_pderiv_iterate_coeff_eq_zero i P m α (by dsimp only [m]; omega)]
    have hLHS : (MvPowerSeries.pderiv i)^[m] ((Q : MvPowerSeries σ K) * F) = 0 := by
      rw [hQF, hRHS]
    rw [pderiv_iterate_leibniz] at hLHS
    have hsum :
        (∑ j : Fin (m + 1), (p j : MvPowerSeries σ K) * ((MvPowerSeries.pderiv i)^[j.val] F)) =
        ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : MvPowerSeries σ K) *
            ((MvPowerSeries.pderiv i)^[m - j] (Q : MvPowerSeries σ K) *
              (MvPowerSeries.pderiv i)^[j] F) := by
      rw [← Fin.sum_univ_eq_sum_range (n := m + 1)
        (fun j => (Nat.choose m j : MvPowerSeries σ K) *
          ((MvPowerSeries.pderiv i)^[m - j] (Q : MvPowerSeries σ K) *
            (MvPowerSeries.pderiv i)^[j] F))]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [p]
      rw [MvPolynomial.coe_mul, mvPoly_coe_natCast, mvPolynomial_pderiv_iterate_coe]
      ring
    exact hsum.trans hLHS

private def stirling1Signed : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => -(j : ℤ) * stirling1Signed j 0
  | j + 1, r + 1 => stirling1Signed j r - (j : ℤ) * stirling1Signed j (r + 1)

private theorem stirling1Signed_of_lt : ∀ n r : ℕ, n < r → stirling1Signed n r = 0
  | 0, 0, hr => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, hr => by omega
  | n + 1, r' + 1, hr => by
      rw [stirling1Signed, stirling1Signed_of_lt n r' (by omega),
        stirling1Signed_of_lt n (r' + 1) (by omega)]
      ring

private theorem stirling1Signed_self : ∀ j : ℕ, stirling1Signed j j = 1
  | 0 => rfl
  | j + 1 => by
      rw [stirling1Signed, stirling1Signed_self j, stirling1Signed_of_lt j (j + 1) (Nat.lt_succ_self j)]
      ring

private theorem X_pow_mul_pderiv_iterate_eq_theta {σ K : Type*} [CommRing K] [DecidableEq σ]
    (i : σ) (F : MvPowerSeries σ K) :
    ∀ j : ℕ,
      (MvPowerSeries.X i) ^ j * ((MvPowerSeries.pderiv i)^[j] F) =
        ∑ r ∈ Finset.range (j + 1),
          (stirling1Signed j r : MvPowerSeries σ K) * ((mvTheta i)^[r] F)
  | 0 => by simp [stirling1Signed]
  | j + 1 => by
      have ih := X_pow_mul_pderiv_iterate_eq_theta i F j
      have hθ : mvTheta i ((MvPowerSeries.X i) ^ j * ((MvPowerSeries.pderiv i)^[j] F)) =
          (j : MvPowerSeries σ K) *
              ((MvPowerSeries.X i) ^ j * ((MvPowerSeries.pderiv i)^[j] F)) +
            (MvPowerSeries.X i) ^ (j + 1) * ((MvPowerSeries.pderiv i)^[j + 1] F) := by
        dsimp only [mvTheta]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_pow,
          MvPowerSeries.pderiv_X, Pi.single_eq_same, mul_one,
          show MvPowerSeries.pderiv i ((MvPowerSeries.pderiv i)^[j] F) =
            (MvPowerSeries.pderiv i)^[j + 1] F from (Function.iterate_succ_apply' _ _ _).symm]
        cases j with
        | zero => simp
        | succ j' =>
            simp only [Nat.add_sub_cancel]
            rw [pow_succ (MvPowerSeries.X i) (j' + 1), pow_succ' (MvPowerSeries.X i) j']
            ring
      have hLHS : (MvPowerSeries.X i) ^ (j + 1) * ((MvPowerSeries.pderiv i)^[j + 1] F) =
          mvTheta i ((MvPowerSeries.X i) ^ j * ((MvPowerSeries.pderiv i)^[j] F)) -
            (j : MvPowerSeries σ K) *
              ((MvPowerSeries.X i) ^ j * ((MvPowerSeries.pderiv i)^[j] F)) :=
        eq_sub_iff_add_eq'.mpr hθ.symm
      rw [hLHS, ih]
      have hlin : mvTheta i
            (∑ r ∈ Finset.range (j + 1),
              (stirling1Signed j r : MvPowerSeries σ K) * ((mvTheta i)^[r] F)) =
          ∑ r ∈ Finset.range (j + 1),
            (stirling1Signed j r : MvPowerSeries σ K) * ((mvTheta i)^[r + 1] F) := by
        dsimp only [mvTheta]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hck : (stirling1Signed j r : MvPowerSeries σ K) =
            MvPowerSeries.C (stirling1Signed j r : K) :=
          (map_intCast (MvPowerSeries.C : K →+* MvPowerSeries σ K) (stirling1Signed j r)).symm
        have hp : MvPowerSeries.pderiv i
              ((stirling1Signed j r : MvPowerSeries σ K) * (mvTheta i)^[r] F) =
            (stirling1Signed j r : MvPowerSeries σ K) *
              MvPowerSeries.pderiv i ((mvTheta i)^[r] F) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hck, MvPowerSeries.pderiv_C,
            mul_zero, add_zero]
        have hf : MvPowerSeries.X i * MvPowerSeries.pderiv i ((mvTheta i)^[r] F) =
            (mvTheta i)^[r + 1] F := by
          change mvTheta i ((mvTheta i)^[r] F) = (mvTheta i)^[r + 1] F
          exact (Function.iterate_succ_apply' (mvTheta i) r F).symm
        rw [hp, ← mul_assoc, mul_comm (MvPowerSeries.X i) _, mul_assoc, hf]
      rw [hlin, Finset.mul_sum, Finset.sum_range_succ' (f := fun r =>
        (stirling1Signed (j + 1) r : MvPowerSeries σ K) * ((mvTheta i)^[r] F))]
      have hzero : (stirling1Signed (j + 1) 0 : MvPowerSeries σ K) * ((mvTheta i)^[0] F) =
          -(j : MvPowerSeries σ K) *
            ((stirling1Signed j 0 : MvPowerSeries σ K) * ((mvTheta i)^[0] F)) := by
        rw [stirling1Signed]; push_cast; ring
      have hdrop :
          (∑ r ∈ Finset.range (j + 1),
            (j : MvPowerSeries σ K) *
              ((stirling1Signed j (r + 1) : MvPowerSeries σ K) * ((mvTheta i)^[r + 1] F))) =
          ∑ r ∈ Finset.range j,
            (j : MvPowerSeries σ K) *
              ((stirling1Signed j (r + 1) : MvPowerSeries σ K) * ((mvTheta i)^[r + 1] F)) := by
        rw [Finset.sum_range_succ, stirling1Signed_of_lt j (j + 1) (Nat.lt_succ_self j)]
        simp
      have hrest :
          (∑ k ∈ Finset.range (j + 1),
            (stirling1Signed (j + 1) (k + 1) : MvPowerSeries σ K) *
              ((mvTheta i)^[k + 1] F)) =
          (∑ r ∈ Finset.range (j + 1),
            (stirling1Signed j r : MvPowerSeries σ K) * ((mvTheta i)^[r + 1] F)) -
          (∑ r ∈ Finset.range j,
            (j : MvPowerSeries σ K) *
              ((stirling1Signed j (r + 1) : MvPowerSeries σ K) * ((mvTheta i)^[r + 1] F))) := by
        rw [← hdrop, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [stirling1Signed]; push_cast; ring
      have hsplit2 :
          (∑ r ∈ Finset.range (j + 1),
            (j : MvPowerSeries σ K) *
              ((stirling1Signed j r : MvPowerSeries σ K) * ((mvTheta i)^[r] F))) =
          (j : MvPowerSeries σ K) *
              ((stirling1Signed j 0 : MvPowerSeries σ K) * ((mvTheta i)^[0] F)) +
            ∑ r ∈ Finset.range j,
              (j : MvPowerSeries σ K) *
                ((stirling1Signed j (r + 1) : MvPowerSeries σ K) * ((mvTheta i)^[r + 1] F)) := by
        rw [Finset.sum_range_succ', add_comm]
      rw [hsplit2, hzero, hrest]
      ring

/-- **Euler Conversion (`isMvDFinite_implies_mvThetaDFinite`):**
Every multivariate `D`-finite series `F` satisfies a nonzero polynomial relation in each
commuting Euler operator `mvTheta i = X i * pderiv i`. -/
theorem isMvDFinite_implies_mvThetaDFinite {σ K : Type*} [CommRing K] [DecidableEq σ]
    (F : MvPowerSeries σ K) (hdf : IsMvDFinite F) : IsMvThetaDFinite F := by
  intro i
  obtain ⟨m, p, hpm, hrec⟩ := hdf i
  let q : Fin (m + 1) → MvPolynomial σ K := fun r =>
    ∑ j : Fin (m + 1),
      if r.val ≤ j.val then
        MvPolynomial.C (stirling1Signed j.val r.val : K) * p j *
          (MvPolynomial.X i) ^ (m - j.val)
      else 0
  refine ⟨m, q, ?_, ?_⟩
  · have hqm : q ⟨m, Nat.lt_succ_self m⟩ = p ⟨m, Nat.lt_succ_self m⟩ := by
      dsimp only [q]
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
      · simp [stirling1Signed_self]
      · intro j _ hjne
        have hjlt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          (fun h => hjne (Fin.ext h))
        simp [show ¬ m ≤ j.val by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hqm ▸ hpm
  · have hrearrange :
        (∑ r : Fin (m + 1), (q r : MvPowerSeries σ K) * ((mvTheta i)^[r.val] F)) =
        (MvPowerSeries.X i) ^ m *
          ∑ j : Fin (m + 1), (p j : MvPowerSeries σ K) * ((MvPowerSeries.pderiv i)^[j.val] F) := by
      have hexp :
          (∑ r : Fin (m + 1), (q r : MvPowerSeries σ K) * ((mvTheta i)^[r.val] F)) =
          ∑ r : Fin (m + 1), ∑ j : Fin (m + 1),
            if r.val ≤ j.val then
              (stirling1Signed j.val r.val : MvPowerSeries σ K) * (p j : MvPowerSeries σ K) *
                (MvPowerSeries.X i) ^ (m - j.val) * ((mvTheta i)^[r.val] F)
            else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [q]
        rw [mvPoly_coe_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · simp only [MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_C,
            MvPolynomial.coe_X]
          have hc : MvPowerSeries.C (stirling1Signed j.val r.val : K) =
              (stirling1Signed j.val r.val : MvPowerSeries σ K) :=
            map_intCast (MvPowerSeries.C : K →+* MvPowerSeries σ K) _
          rw [hc]
        · simp
      rw [hexp, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinner :
          (∑ r : Fin (m + 1),
            if r.val ≤ j.val then
              (stirling1Signed j.val r.val : MvPowerSeries σ K) * (p j : MvPowerSeries σ K) *
                (MvPowerSeries.X i) ^ (m - j.val) * ((mvTheta i)^[r.val] F)
            else 0) =
          (p j : MvPowerSeries σ K) * (MvPowerSeries.X i) ^ (m - j.val) *
            ∑ r ∈ Finset.range (j.val + 1),
              (stirling1Signed j.val r : MvPowerSeries σ K) * ((mvTheta i)^[r] F) := by
        have hsum_range :
            (∑ r ∈ Finset.range (j.val + 1),
              (stirling1Signed j.val r : MvPowerSeries σ K) * ((mvTheta i)^[r] F)) =
            ∑ r : Fin (m + 1),
              if r.val ≤ j.val then
                (stirling1Signed j.val r.val : MvPowerSeries σ K) * ((mvTheta i)^[r.val] F)
              else 0 := by
          rw [Fin.sum_univ_eq_sum_range (n := m + 1) (fun r =>
            if r ≤ j.val then
              (stirling1Signed j.val r : MvPowerSeries σ K) * ((mvTheta i)^[r] F)
            else 0)]
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt))]
          · refine Finset.sum_congr rfl fun r hr => ?_
            exact (ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).symm
          · intro r _ hnot
            rw [Finset.mem_range] at hnot
            exact ite_eq_right (by omega)
        rw [hsum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      rw [hinner, ← X_pow_mul_pderiv_iterate_eq_theta]
      have hpow : (MvPowerSeries.X i : MvPowerSeries σ K) ^ (m - j.val) *
          (MvPowerSeries.X i) ^ j.val = (MvPowerSeries.X i) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]
      calc (p j : MvPowerSeries σ K) * (MvPowerSeries.X i) ^ (m - j.val) *
            ((MvPowerSeries.X i) ^ j.val * ((MvPowerSeries.pderiv i)^[j.val] F))
          = (p j : MvPowerSeries σ K) *
              ((MvPowerSeries.X i) ^ (m - j.val) * (MvPowerSeries.X i) ^ j.val) *
              ((MvPowerSeries.pderiv i)^[j.val] F) := by ring
        _ = _ := by rw [hpow]; ring
    rw [hrearrange, hrec, mul_zero]

/-! ## Section 1B: Concrete Binary Diagonal `1 / (1 - x - y)` & Closed-Form ODE -/

/-- Bivariate exponent vector `(a, b) : Fin 2 →₀ ℕ`. -/
noncomputable def fun2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  a • Finsupp.single 0 1 + b • Finsupp.single 1 1

@[simp] private theorem fun2_zero_zero : fun2 0 0 = 0 := by simp [fun2]
@[simp] private theorem fun2_apply_zero (a b : ℕ) : fun2 a b 0 = a := by simp [fun2]
@[simp] private theorem fun2_apply_one (a b : ℕ) : fun2 a b 1 = b := by simp [fun2]

/-- Extracts the diagonal power series `∑_{n ≥ 0} F_{n, n} t^n` from a bivariate formal power
series `F : MvPowerSeries (Fin 2) K`. -/
noncomputable def diag2Series {K : Type*} [CommRing K] (F : MvPowerSeries (Fin 2) K) :
    PowerSeries K :=
  PowerSeries.mk fun n => F.coeff (fun2 n n)

/-- Concrete bivariate rational series `1 / (1 - x_0 - x_1) = ∑ C(a + b, a) x_0^a x_1^b`. -/
noncomputable def geom2Series (K : Type*) [CommRing K] : MvPowerSeries (Fin 2) K :=
  MvPowerSeries.invOfUnit (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1) 1

/-- `geom2Series K` is multivariate rational (`(1 - x_0 - x_1) * geom2Series = 1`), hence
multivariate `D`-finite by `mvRational_implies_mvDFinite`. -/
theorem geom2Series_isMvRational (K : Type*) [CommRing K] [Nontrivial K] :
    IsMvRational (geom2Series K) := by
  let Q : MvPolynomial (Fin 2) K := 1 - MvPolynomial.X 0 - MvPolynomial.X 1
  refine ⟨1, Q, ?_, ?_⟩
  · intro hQ0
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff 0) hQ0
    simp [Q] at h0
  · have hc : MvPowerSeries.constantCoeff
        (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) = ((1 : Kˣ) : K) := by
      simp
    have hQcoe : (Q : MvPowerSeries (Fin 2) K) = 1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 := by
      simp [Q, mvPoly_coe_sub]
    rw [hQcoe, MvPolynomial.coe_one]
    exact MvPowerSeries.mul_invOfUnit
      (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) 1 hc

/-- Exact binomial coefficient formula `[x_0^a x_1^b] (1 - x_0 - x_1)^{-1} = Nat.choose (a + b) a`. -/
theorem geom2Series_coeff (K : Type*) [CommRing K] :
    ∀ a b : ℕ, (geom2Series K).coeff (fun2 a b) = (Nat.choose (a + b) a : K) := by
  have hmul : (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) *
      geom2Series K = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by simp)
  have haux : ∀ s a b : ℕ, a + b = s →
      (geom2Series K).coeff (fun2 a b) = (Nat.choose (a + b) a : K) := by
    intro s
    induction s with
    | zero =>
        intro a b hab
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
        rw [fun2_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff]
        simp [geom2Series, MvPowerSeries.constantCoeff_invOfUnit]
    | succ s ih =>
        intro a b hab
        have hrel := congrArg (MvPowerSeries.coeff (fun2 a b)) hmul
        have h1 : (1 : MvPowerSeries (Fin 2) K).coeff (fun2 a b) = 0 := by
          have hne0 : fun2 a b ≠ 0 := fun heq => by
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0 + f 1) heq
            simp at h0; omega
          rw [MvPowerSeries.coeff_one, ite_eq_right hne0]
        have hx0 : fun2 a b - Finsupp.single 0 1 = fun2 (a - 1) b := by
          ext i; fin_cases i <;> simp
        have hx1 : fun2 a b - Finsupp.single 1 1 = fun2 a (b - 1) := by
          ext i; fin_cases i <;> simp
        rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, mvps_coeff_X_mul, mvps_coeff_X_mul,
          h1, fun2_apply_zero, fun2_apply_one, hx0, hx1] at hrel
        have hstep : (geom2Series K).coeff (fun2 a b) =
            (if a = 0 then 0 else (geom2Series K).coeff (fun2 (a - 1) b)) +
              if b = 0 then 0 else (geom2Series K).coeff (fun2 a (b - 1)) :=
          eq_of_sub_eq_zero (by simpa [sub_sub] using hrel)
        rw [hstep]
        cases a with
        | zero =>
            cases b with
            | zero => omega
            | succ b' => simp [ih 0 b' (by omega)]
        | succ a' =>
            cases b with
            | zero => simp [ih a' 0 (by omega)]
            | succ b' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, ih a' (b' + 1) (by omega),
                  ih (a' + 1) b' (by omega)]
                have hch : Nat.choose (a' + 1 + (b' + 1)) (a' + 1) =
                    Nat.choose (a' + (b' + 1)) a' + Nat.choose ((a' + 1) + b') (a' + 1) := by
                  rw [show a' + (b' + 1) = a' + b' + 1 by omega,
                    show a' + 1 + b' = a' + b' + 1 by omega,
                    show a' + 1 + (b' + 1) = a' + b' + 1 + 1 by omega,
                    Nat.choose_succ_succ, add_comm]
                rw [hch]; push_cast; rfl
  exact fun a b => haux (a + b) a b rfl

/-- Exact central binomial identity `diag2Series (geom2Series K) = ∑ C(2n, n) t^n`. -/
theorem diag2Series_geom2Series_eq_centralBinom (K : Type*) [CommRing K] :
    diag2Series (geom2Series K) = PowerSeries.mk fun n => (Nat.centralBinom n : K) := by
  ext n
  rw [diag2Series, PowerSeries.coeff_mk, PowerSeries.coeff_mk, geom2Series_coeff,
    ← two_mul, Nat.centralBinom_eq_two_mul_choose]

/-- **Concrete Lipshitz Binary Diagonal ODE (`diag2Series_geom2Series_ode`):**
The diagonal `D(t) = ∑_{n ≥ 0} C(2n, n) t^n` of `1 / (1 - x_0 - x_1)` satisfies the exact linear
first-order ODE `(1 - 4 t) D'(t) - 2 D(t) = 0`. -/
theorem diag2Series_geom2Series_ode (K : Type*) [CommRing K] :
    (1 - 4 * PowerSeries.X) * d⁄dX (diag2Series (geom2Series K)) -
      2 * diag2Series (geom2Series K) = 0 := by
  rw [diag2Series_geom2Series_eq_centralBinom]
  ext n
  rw [map_zero, map_sub, sub_mul, one_mul, map_sub]
  have h4x : ∀ g : PowerSeries K, (4 * PowerSeries.X * g).coeff n =
      if n = 0 then 0 else 4 * g.coeff (n - 1) := by
    intro g
    cases n with
    | zero => simp [mul_assoc, PowerSeries.coeff_zero_X_mul]
    | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, mul_assoc]
        have h4c : (4 : PowerSeries K) = PowerSeries.C 4 := rfl
        rw [h4c, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have h2 : (2 * PowerSeries.mk (fun k => (Nat.centralBinom k : K))).coeff n =
      2 * (Nat.centralBinom n : K) := by
    have : (2 : PowerSeries K) = PowerSeries.C 2 := rfl
    rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rw [h4x, PowerSeries.coeff_derivative, PowerSeries.coeff_mk, h2]
  cases n with
  | zero =>
      simp [Nat.centralBinom_eq_two_mul_choose]
  | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one,
        PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
      have hcb := Nat.succ_mul_centralBinom_succ (m + 1)
      have hc := congrArg (Nat.cast : ℕ → K) hcb
      push_cast at hc ⊢
      linear_combination hc

/-- `diag2Series (geom2Series K)` is univariate `D`-finite over every `[CommRing K]` (`m = 1`). -/
theorem diag2Series_geom2Series_dfinite (K : Type*) [CommRing K] [Nontrivial K] :
    IsDFinitePowerSeries (diag2Series (geom2Series K)) := by
  let q0 : Polynomial K := -2
  let q1 : Polynomial K := 1 - 4 * Polynomial.X
  refine ⟨1, ![q0, q1], ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun p : Polynomial K => p.coeff 0) h0
    simp [q1] at hc
  · rw [Fin.sum_univ_two]
    have h2p : ((2 : K[X]) : PowerSeries K) = 2 := by
      change ((Polynomial.C 2 : K[X]) : PowerSeries K) = PowerSeries.C 2
      rw [Polynomial.coe_C]
    have h4p : ((4 : K[X]) : PowerSeries K) = 4 := by
      change ((Polynomial.C 4 : K[X]) : PowerSeries K) = PowerSeries.C 4
      rw [Polynomial.coe_C]
    have h0' : (q0 : PowerSeries K) = -2 := by simp [q0, Polynomial.coe_neg, h2p]
    have h1' : (q1 : PowerSeries K) = 1 - 4 * PowerSeries.X := by
      simp [q1, Polynomial.coe_sub, Polynomial.coe_mul, h4p]
    simp only [Fin.val_zero, Fin.val_one, Function.iterate_zero, Function.iterate_one, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h0', h1']
    calc (-2 : PowerSeries K) * diag2Series (geom2Series K) +
          (1 - 4 * PowerSeries.X) * d⁄dX (diag2Series (geom2Series K))
        = (1 - 4 * PowerSeries.X) * d⁄dX (diag2Series (geom2Series K)) -
            2 * diag2Series (geom2Series K) := by ring
      _ = 0 := diag2Series_geom2Series_ode K

/-! ## Section 2: Lipshitz (`J. Algebra` '88) Constant-`k` Multivariate Diagonal Theorem -/

/-- Univariate Euler differential operator `psTheta f := X * d⁄dX f`. -/
noncomputable def psTheta {K : Type*} [CommRing K] (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.X * d⁄dX f

private theorem psTheta_coeff {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ) :
    (psTheta f).coeff n = (n : K) * f.coeff n := by
  dsimp only [psTheta]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring

private theorem psTheta_iterate_coeff {K : Type*} [CommRing K] (f : PowerSeries K) :
    ∀ j n : ℕ, ((psTheta^[j] f).coeff n) = (n : K) ^ j * f.coeff n
  | 0, n => by simp
  | j + 1, n => by
      rw [Function.iterate_succ_apply', psTheta_coeff, psTheta_iterate_coeff f j n, pow_succ']
      ring

/-- Any nonzero univariate `(t, psTheta)` differential relation annihilating `f : PowerSeries K`
over `[Field K] [CharZero K]` yields a `P`-recursive sequence and hence `IsDFinitePowerSeries f`. -/
theorem psThetaDFinite_implies_isDFinitePowerSeries {K : Type*} [Field K] [CharZero K]
    (f : PowerSeries K) (m : ℕ) (r : Fin (m + 1) → Polynomial K)
    (hr_ne : ∃ j₀ : Fin (m + 1), r j₀ ≠ 0)
    (hrec : ∑ j : Fin (m + 1), (r j : PowerSeries K) * (psTheta^[j.val] f) = 0) :
    IsDFinitePowerSeries f := by
  classical
  rw [dfinite_iff_precursive]
  let M : ℕ := Finset.univ.sup fun j : Fin (m + 1) => (r j).natDegree
  obtain ⟨j₀, hj₀⟩ := hr_ne
  have hex_k : ∃ k : ℕ, k ≤ M ∧ ∃ j : Fin (m + 1), (r j).coeff k ≠ 0 :=
    ⟨(r j₀).natDegree, Finset.le_sup (f := fun j : Fin (m + 1) => (r j).natDegree) (Finset.mem_univ j₀),
      j₀, Polynomial.leadingCoeff_ne_zero.mpr hj₀⟩
  let S_k : Finset ℕ := (Finset.range (M + 1)).filter fun k => ∃ j : Fin (m + 1), (r j).coeff k ≠ 0
  have hS_ne : S_k.Nonempty := by
    obtain ⟨k, hkM, hj⟩ := hex_k
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkM), hj⟩⟩
  let k₀ : ℕ := S_k.min' hS_ne
  have hk₀_mem : k₀ ∈ S_k := Finset.min'_mem S_k hS_ne
  have hk₀_le : k₀ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
  have hk₀_ex : ∃ j : Fin (m + 1), (r j).coeff k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hk_lt_zero : ∀ k < k₀, ∀ j : Fin (m + 1), (r j).coeff k = 0 := by
    intro k hklt j
    by_contra hc
    have hmem : k ∈ S_k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_of_lt hklt) hk₀_le)), ⟨j, hc⟩⟩
    exact absurd (Finset.min'_le S_k k hmem) (by omega)
  let s_rec : ℕ := M - k₀
  let q : Fin (s_rec + 1) → Polynomial K := fun i =>
    ∑ j : Fin (m + 1),
      Polynomial.C ((r j).coeff (M - i.val)) * (Polynomial.X + Polynomial.C (i.val : K)) ^ j.val
  refine ⟨s_rec, q, ?_, ?_⟩
  · let Q₀ : Polynomial K := ∑ j : Fin (m + 1), Polynomial.C ((r j).coeff k₀) * Polynomial.X ^ j.val
    obtain ⟨j_w, hj_w⟩ := hk₀_ex
    have hQ₀_ne : Q₀ ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial K => p.coeff j_w.val) h0
      simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single j_w] at hc
      · simp [hj_w] at hc
      · intro j _ hne
        simp [show j_w.val ≠ j.val from fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq_comp : q ⟨s_rec, Nat.lt_succ_self s_rec⟩ =
        Q₀.comp (Polynomial.X + Polynomial.C (s_rec : K)) := by
      dsimp only [q, Q₀]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : M - s_rec = k₀ := by dsimp only [s_rec]; omega
      simp [hsub]
    intro htop0
    apply hQ₀_ne
    have hback := congrArg
      (fun p : Polynomial K => p.comp (Polynomial.X - Polynomial.C (s_rec : K))) htop0
    rw [hq_comp, Polynomial.comp_assoc, Polynomial.zero_comp] at hback
    have harg : (Polynomial.X + Polynomial.C (s_rec : K)).comp
        (Polynomial.X - Polynomial.C (s_rec : K)) = Polynomial.X := by simp
    rwa [harg, Polynomial.comp_X] at hback
  · intro n
    have hcoeff := congrArg (PowerSeries.coeff (n + M)) hrec
    rw [map_sum, map_zero] at hcoeff
    have hsingle : ∀ j : Fin (m + 1),
        ((r j : PowerSeries K) * (psTheta^[j.val] f)).coeff (n + M) =
        ∑ k ∈ Finset.range (M + 1),
          (r j).coeff k * ((n + M - k : ℕ) : K) ^ j.val * f.coeff (n + M - k) := by
      intro j
      rw [coeff_coe_poly_mul]
      have hdeg_le : (r j).natDegree ≤ M :=
        Finset.le_sup (f := fun j' : Fin (m + 1) => (r j').natDegree) (Finset.mem_univ j)
      rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ n + M + 1))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [psTheta_iterate_coeff, mul_assoc]
      · intro k hk hnot
        simp only [Finset.mem_range] at hk hnot
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp_rw [hsingle] at hcoeff
    rw [Finset.sum_comm] at hcoeff
    have hsplit_k :
        (∑ k ∈ Finset.range (M + 1), ∑ j : Fin (m + 1),
          (r j).coeff k * ((n + M - k : ℕ) : K) ^ j.val * f.coeff (n + M - k)) =
        ∑ k ∈ Finset.Icc k₀ M, ∑ j : Fin (m + 1),
          (r j).coeff k * ((n + M - k : ℕ) : K) ^ j.val * f.coeff (n + M - k) := by
      rw [← Finset.sum_subset (fun k hk => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))]
      intro k hk hnot
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hnot
      exact Finset.sum_eq_zero fun j _ => by rw [hk_lt_zero k (by omega) j, zero_mul, zero_mul]
    rw [hsplit_k] at hcoeff
    have hbij :
        (∑ k ∈ Finset.Icc k₀ M, ∑ j : Fin (m + 1),
          (r j).coeff k * ((n + M - k : ℕ) : K) ^ j.val * f.coeff (n + M - k)) =
        ∑ i : Fin (s_rec + 1), (q i).eval (n : K) * f.coeff (n + i.val) := by
      refine Finset.sum_bij (fun k hk => ⟨M - k, Nat.lt_succ_of_le
          (Nat.sub_le_sub_left (Finset.mem_Icc.mp hk).1 M)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have h1 := (Finset.mem_Icc.mp ha₁).2
          have h2 := (Finset.mem_Icc.mp ha₂).2
          have hv := congrArg Fin.val heq
          dsimp only at hv
          omega)
        (fun i _ => ⟨M - i.val, Finset.mem_Icc.mpr ⟨by
            have hi := Nat.lt_succ_iff.mp i.isLt
            dsimp only [s_rec] at hi
            omega,
          Nat.sub_le _ _⟩, Fin.ext (by
            have hi := Nat.lt_succ_iff.mp i.isLt
            dsimp only [s_rec] at hi
            dsimp only
            omega)⟩)
        (fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk2 := (Finset.mem_Icc.mp hk).2
          have hk_le : M - k ≤ M - k₀ := Nat.sub_le_sub_left hk1 M
          dsimp only [q]
          rw [Polynomial.eval_finsetSum, Finset.sum_mul,
            show M - (M - k) = k by omega]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_X]
          rw [show n + M - k = n + (M - k) by omega, Nat.cast_add])
    exact hbij.symm.trans hcoeff

@[simp]
private theorem eqFunSymm_apply {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    Finsupp.equivFunOnFinite.symm f i = f i := rfl

/-- Coordinate-lifting map sending `(t, y_1, …, y_k)` exponents to `(t, t, y_1, …, y_k)`. -/
noncomputable def pairLift {k : ℕ} (β : Fin (k + 1) →₀ ℕ) : Fin (k + 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (β 0) (Fin.cons (β 0) fun j : Fin k => β j.succ))

@[simp] private theorem pairLift_apply_zero {k : ℕ} (β : Fin (k + 1) →₀ ℕ) :
    pairLift β 0 = β 0 := rfl

@[simp] private theorem pairLift_apply_one {k : ℕ} (β : Fin (k + 1) →₀ ℕ) :
    pairLift β 1 = β 0 := rfl

@[simp] private theorem pairLift_apply_succ_succ {k : ℕ} (β : Fin (k + 1) →₀ ℕ) (j : Fin k) :
    pairLift β j.succ.succ = β j.succ := rfl

private theorem pairLift_zero {k : ℕ} : pairLift (0 : Fin (k + 1) →₀ ℕ) = 0 := by
  ext i
  refine Fin.cases rfl (fun i1 => Fin.cases rfl (fun j => rfl) i1) i

private theorem pairLift_injective {k : ℕ} : Function.Injective (pairLift (k := k)) := by
  intro α β h
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrFun (congrArg DFunLike.coe h) 0
  · exact congrFun (congrArg DFunLike.coe h) j.succ.succ

/-- Single-step pair-diagonal projection `diagPair : MvPowerSeries (Fin (k + 2)) K →
MvPowerSeries (Fin (k + 1)) K` extracting `[x_0^n x_1^n y^γ] F`. -/
noncomputable def diagPair {k : ℕ} {K : Type*} [CommRing K]
    (F : MvPowerSeries (Fin (k + 2)) K) : MvPowerSeries (Fin (k + 1)) K :=
  fun β => F.coeff (pairLift β)

@[simp]
private theorem coeff_diagPair {k : ℕ} {K : Type*} [CommRing K]
    (F : MvPowerSeries (Fin (k + 2)) K) (β : Fin (k + 1) →₀ ℕ) :
    (diagPair F).coeff β = F.coeff (pairLift β) := rfl

private theorem diagPair_add {k : ℕ} {K : Type*} [CommRing K]
    (F G : MvPowerSeries (Fin (k + 2)) K) :
    diagPair (F + G) = diagPair F + diagPair G := rfl

private theorem diagPair_sum {k : ℕ} {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin (k + 2)) K) :
    diagPair (∑ i ∈ s, F i) = ∑ i ∈ s, diagPair (F i) := by
  ext β; simp

/-- Maps `(t, y_1, …, y_k)` polynomials to `(x_0 x_1, y_1, …, y_k)` polynomials. -/
noncomputable def diagSubst {k : ℕ} (K : Type*) [CommRing K] :
    MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin (k + 2)) K :=
  MvPolynomial.aeval
    (Fin.cases (MvPolynomial.X 0 * MvPolynomial.X 1) fun j : Fin k => MvPolynomial.X j.succ.succ)

private theorem diagPair_diagSubst_mul_eq {k : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin (k + 1)) K) (G : MvPowerSeries (Fin (k + 2)) K) :
    diagPair ((diagSubst K p : MvPowerSeries (Fin (k + 2)) K) * G) =
      (p : MvPowerSeries (Fin (k + 1)) K) * diagPair G := by
  induction p using MvPolynomial.induction_on generalizing G with
  | C a =>
      ext β; simp [diagSubst]
  | add p q ihp ihq =>
      rw [map_add, MvPolynomial.coe_add, add_mul, diagPair_add, ihp, ihq,
        MvPolynomial.coe_add, add_mul]
  | mul_X p i ih =>
      rw [map_mul, MvPolynomial.coe_mul, mul_assoc, ih]
      refine Fin.cases ?_ (fun j => ?_) i
      · have hx : (diagSubst (k := k) K (MvPolynomial.X 0) : MvPowerSeries (Fin (k + 2)) K) =
            MvPowerSeries.X 0 * MvPowerSeries.X 1 := by simp [diagSubst]
        rw [hx, MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_assoc (p : MvPowerSeries (Fin (k + 1)) K)]
        refine congrArg ((p : MvPowerSeries (Fin (k + 1)) K) * ·) ?_
        ext β
        rw [coeff_diagPair, mul_assoc, mvps_coeff_X_mul, mvps_coeff_X_mul, mvps_coeff_X_mul,
          pairLift_apply_zero]
        by_cases h0 : β 0 = 0
        · simp [h0]
        · have h10 : (1 : Fin (k + 2)) ≠ (0 : Fin (k + 2)) := fun h =>
            Fin.succ_ne_zero (0 : Fin (k + 1)) h
          have h01 : (0 : Fin (k + 2)) ≠ (1 : Fin (k + 2)) := h10.symm
          have hsub2 : pairLift β - Finsupp.single 0 1 - Finsupp.single 1 1 =
              pairLift (β - Finsupp.single 0 1) := by
            ext l
            refine Fin.cases ?_ (fun l1 => Fin.cases ?_ (fun l2 => ?_) l1) l
            · rw [Finsupp.tsub_apply, Finsupp.tsub_apply, pairLift_apply_zero,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, Nat.sub_zero,
                pairLift_apply_zero, Finsupp.tsub_apply, Finsupp.single_eq_same]
            · rw [show Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 2)) from rfl,
                Finsupp.tsub_apply, Finsupp.tsub_apply, pairLift_apply_one,
                Finsupp.single_eq_of_ne h10, Finsupp.single_eq_same, Nat.sub_zero,
                pairLift_apply_one, Finsupp.tsub_apply, Finsupp.single_eq_same]
            · have hne_l1 : l2.succ.succ ≠ (1 : Fin (k + 2)) := fun h =>
                Fin.succ_ne_zero l2 (Fin.succ_inj.mp h)
              rw [show Fin.succ (Fin.succ l2) = l2.succ.succ from rfl,
                Finsupp.tsub_apply, Finsupp.tsub_apply, pairLift_apply_succ_succ,
                Finsupp.single_eq_of_ne (Fin.succ_ne_zero l2.succ),
                Finsupp.single_eq_of_ne hne_l1,
                Nat.sub_zero, Nat.sub_zero, pairLift_apply_succ_succ, Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne (Fin.succ_ne_zero l2), Nat.sub_zero]
          simp [h0, hsub2]
      · have hx : (diagSubst (k := k) K (MvPolynomial.X j.succ) : MvPowerSeries (Fin (k + 2)) K) =
            MvPowerSeries.X j.succ.succ := by simp [diagSubst]
        rw [hx, MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_assoc (p : MvPowerSeries (Fin (k + 1)) K)]
        refine congrArg ((p : MvPowerSeries (Fin (k + 1)) K) * ·) ?_
        ext β
        rw [coeff_diagPair, mvps_coeff_X_mul, mvps_coeff_X_mul, pairLift_apply_succ_succ]
        by_cases hj : β j.succ = 0
        · simp [hj]
        · have hsub : pairLift β - Finsupp.single j.succ.succ 1 =
              pairLift (β - Finsupp.single j.succ 1) := by
            ext l
            refine Fin.cases ?_ (fun l1 => Fin.cases ?_ (fun l2 => ?_) l1) l
            · simp [Fin.succ_ne_zero]
            · have hne1 : (1 : Fin (k + 2)) ≠ j.succ.succ := fun h =>
                Fin.succ_ne_zero j (Fin.succ_inj.mp h.symm)
              rw [show Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 2)) from rfl,
                Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne1, Nat.sub_zero,
                pairLift_apply_one, pairLift_apply_one, Finsupp.tsub_apply,
                Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm, Nat.sub_zero]
            · rw [show Fin.succ (Fin.succ l2) = l2.succ.succ from rfl]
              by_cases hlj : l2 = j
              · subst hlj; simp
              · have hnes : l2.succ.succ ≠ j.succ.succ := fun h =>
                  hlj (Fin.succ_inj.mp (Fin.succ_inj.mp h))
                rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hnes, Nat.sub_zero,
                  pairLift_apply_succ_succ, pairLift_apply_succ_succ, Finsupp.tsub_apply,
                  Finsupp.single_eq_of_ne (Fin.succ_inj.ne.mpr hlj), Nat.sub_zero]
          simp [hj, hsub]

private theorem diagPair_one {k : ℕ} {K : Type*} [CommRing K] :
    diagPair (1 : MvPowerSeries (Fin (k + 2)) K) = 1 := by
  ext β
  rw [coeff_diagPair, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases h0 : β = 0
  · subst h0; simp [pairLift_zero]
  · rw [ite_eq_right h0,
      ite_eq_right (fun hp => h0 (pairLift_injective (hp.trans pairLift_zero.symm)))]

private theorem diagSubst_injective {k : ℕ} (K : Type*) [CommRing K] :
    Function.Injective (diagSubst (k := k) K) := by
  intro p₁ p₂ hp
  have h1 := congrArg (fun q : MvPolynomial (Fin (k + 2)) K =>
    diagPair ((q : MvPowerSeries (Fin (k + 2)) K) * 1)) hp
  rw [diagPair_diagSubst_mul_eq, diagPair_diagSubst_mul_eq, diagPair_one, mul_one, mul_one] at h1
  exact mvPoly_coe_injective h1

/-- Embedding index `0 ↦ 0` and `j + 1 ↦ j + 2` from `Fin (k + 1)` into `Fin (k + 2)`. -/
def diagThetaIdx {k : ℕ} : Fin (k + 1) → Fin (k + 2) :=
  Fin.cases 0 fun j : Fin k => j.succ.succ

private theorem mvTheta_coeff {σ K : Type*} [CommRing K] [DecidableEq σ] (i : σ)
    (F : MvPowerSeries σ K) (α : σ →₀ ℕ) :
    (mvTheta i F).coeff α = (α i : K) * F.coeff α := by
  dsimp only [mvTheta]
  rw [mvps_coeff_X_mul]
  by_cases hi : α i = 0
  · simp [hi]
  · rw [ite_eq_right hi, MvPowerSeries.coeff_pderiv]
    have hadd : α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
      ext l
      by_cases hl : l = i
      · subst hl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [hl]
    have hsi : ((α - Finsupp.single i 1 : σ →₀ ℕ) i) + 1 = α i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [hadd, ← Nat.cast_add_one, hsi, mul_comm]

private theorem diagPair_mvTheta {k : ℕ} {K : Type*} [CommRing K] (op : Fin (k + 1))
    (F : MvPowerSeries (Fin (k + 2)) K) :
    diagPair (mvTheta (diagThetaIdx op) F) = mvTheta op (diagPair F) := by
  ext β
  rw [coeff_diagPair, mvTheta_coeff, mvTheta_coeff, coeff_diagPair]
  refine Fin.cases (by simp [diagThetaIdx]) (fun j => by simp [diagThetaIdx]) op

private theorem diagPair_mvTheta_iterate {k : ℕ} {K : Type*} [CommRing K] (op : Fin (k + 1))
    (F : MvPowerSeries (Fin (k + 2)) K) :
    ∀ n : ℕ, diagPair ((mvTheta (diagThetaIdx op))^[n] F) = (mvTheta op)^[n] (diagPair F)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        diagPair_mvTheta, diagPair_mvTheta_iterate op F n]

private theorem diagSubst_totalDegree_le {k : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin (k + 1)) K) :
    (diagSubst K p).totalDegree ≤ 2 * p.totalDegree := by
  have hmono : ∀ α : Fin (k + 1) →₀ ℕ, ∀ c : K,
      (diagSubst K (MvPolynomial.monomial α c)).totalDegree ≤ 2 * (α.sum fun _ e => e) := by
    intro α c
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hC : (diagSubst (k := k) K (MvPolynomial.C c)).totalDegree = 0 := by
      simp [diagSubst]
    rw [hC, zero_add]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    have hterm : ∀ i : Fin (k + 1),
        (diagSubst K (MvPolynomial.X i ^ α i)).totalDegree ≤ 2 * α i := by
      intro i
      rw [map_pow]
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      have hxX : ∀ s : Fin (k + 2), (MvPolynomial.X s : MvPolynomial (Fin (k + 2)) K).totalDegree ≤ 1 :=
        fun s => le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single s 1) (1 : K))
          (by simp)
      have hx : (diagSubst K (MvPolynomial.X i)).totalDegree ≤ 2 := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [diagSubst, Fin.cases_zero, MvPolynomial.aeval_X]
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hxX 0) (hxX 1))
        · simp only [diagSubst, Fin.cases_succ, MvPolynomial.aeval_X]
          exact le_trans (hxX j.succ.succ) (by omega)
      nlinarith
    calc ∑ i ∈ α.support, (diagSubst K (MvPolynomial.X i ^ α i)).totalDegree
        ≤ ∑ i ∈ α.support, 2 * α i := Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * α.sum (fun _ e => e) := by rw [← Finset.mul_sum]; rfl
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  exact MvPolynomial.totalDegree_finsetSum_le fun α hα =>
    le_trans (hmono α (p.coeff α)) (Nat.mul_le_mul_left 2 (MvPolynomial.le_totalDegree hα))

section HahnLipshitz

local instance instLexOrdered {m : ℕ} : IsOrderedAddMonoid (Lex (Fin m → ℤ)) where
  add_le_add_left _ _ hab c := by
    rcases eq_or_lt_of_le hab with rfl | ⟨i, hi_eq, hi_lt⟩
    · exact le_rfl
    · exact le_of_lt ⟨i, fun j hj => congrArg (· + ofLex c j) (hi_eq j hj),
        Int.add_lt_add_right hi_lt (ofLex c i)⟩

private def natPiToLexInt {m : ℕ} (α : Fin m → ℕ) : Lex (Fin m → ℤ) :=
  toLex fun i => (α i : ℤ)

private theorem natPiToLexInt_injective {m : ℕ} : Function.Injective (natPiToLexInt (m := m)) := by
  intro a b hab
  funext i
  exact Int.ofNat.inj (congrFun (congrArg ofLex hab) i)

private theorem natPiToLexInt_add {m : ℕ} (a b : Fin m → ℕ) :
    natPiToLexInt (fun i => a i + b i) = natPiToLexInt a + natPiToLexInt b := by
  apply ofLex.injective
  funext i
  exact Int.natCast_add (a i) (b i)

private theorem natPiToLexInt_monotone {m : ℕ} : Monotone (natPiToLexInt (m := m)) := by
  intro a b hab
  by_cases heq : a = b
  · subst heq; exact le_rfl
  · refine le_of_lt ?_
    let S := Finset.univ.filter fun i : Fin m => a i ≠ b i
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀_mem := Finset.min'_mem S hSne
    refine ⟨i₀, fun j hj => ?_, Int.ofNat_lt.mpr (lt_of_le_of_ne (hab i₀)
      (Finset.mem_filter.mp hi₀_mem).2)⟩
    have hnot : j ∉ S := fun hm => not_le_of_gt hj (Finset.min'_le S j hm)
    exact congrArg (Nat.cast : ℕ → ℤ) (not_not.mp (by simpa [S] using hnot))

private theorem isPWO_natImage {m : ℕ} : (Set.range (natPiToLexInt (m := m))).IsPWO := by
  rw [← Set.image_univ]
  exact (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone natPiToLexInt_monotone

private noncomputable def mvpsToHahnFun {m : ℕ} {K : Type*} [CommRing K]
    (F : MvPowerSeries (Fin m) K) : HahnSeries (Lex (Fin m → ℤ)) K where
  coeff g :=
    if ∀ i : Fin m, 0 ≤ ofLex g i then
      F.coeff (Finsupp.equivFunOnFinite.symm fun i => (ofLex g i).toNat)
    else 0
  isPWO_support' := by
    refine isPWO_natImage.mono fun g hg => ?_
    rw [Function.mem_support] at hg
    have hnn : ∀ i : Fin m, 0 ≤ ofLex g i := by
      by_contra h
      exact hg (ite_eq_right h)
    exact ⟨fun i => (ofLex g i).toNat, ofLex.injective (funext fun i => Int.toNat_of_nonneg (hnn i))⟩

private theorem mvpsToHahnFun_apply_pos {m : ℕ} {K : Type*} [CommRing K]
    (F : MvPowerSeries (Fin m) K) {g : Lex (Fin m → ℤ)} (hnn : ∀ i : Fin m, 0 ≤ ofLex g i) :
    (mvpsToHahnFun F).coeff g = F.coeff (Finsupp.equivFunOnFinite.symm fun i => (ofLex g i).toNat) :=
  ite_eq_left hnn

private theorem mvpsToHahnFun_apply_neg {m : ℕ} {K : Type*} [CommRing K]
    (F : MvPowerSeries (Fin m) K) {g : Lex (Fin m → ℤ)} (hnn : ¬ ∀ i : Fin m, 0 ≤ ofLex g i) :
    (mvpsToHahnFun F).coeff g = 0 :=
  ite_eq_right hnn

private noncomputable def mvpsToHahn {m : ℕ} {K : Type*} [CommRing K] :
    MvPowerSeries (Fin m) K →ₐ[K] HahnSeries (Lex (Fin m → ℤ)) K where
  toFun := mvpsToHahnFun
  map_one' := by
    ext g
    rw [HahnSeries.coeff_one]
    by_cases h0 : g = 0
    · subst h0
      have h0nn : ∀ i : Fin m, 0 ≤ ofLex (0 : Lex (Fin m → ℤ)) i := fun _ => le_refl 0
      rw [mvpsToHahnFun_apply_pos 1 h0nn, ite_eq_left rfl]
      have hz : (Finsupp.equivFunOnFinite.symm fun i : Fin m =>
          (ofLex (0 : Lex (Fin m → ℤ)) i).toNat) = 0 := by ext i; rfl
      rw [hz, MvPowerSeries.coeff_one, ite_eq_left rfl]
    · by_cases hnn : ∀ i : Fin m, 0 ≤ ofLex g i
      · rw [mvpsToHahnFun_apply_pos 1 hnn, ite_eq_right h0]
        have hne0 : (Finsupp.equivFunOnFinite.symm fun i : Fin m => (ofLex g i).toNat) ≠ 0 := by
          intro hz; apply h0; apply ofLex.injective; funext i
          change ofLex g i = 0
          have := congrArg (fun f : Fin m →₀ ℕ => f i) hz
          rw [eqFunSymm_apply, Finsupp.coe_zero, Pi.zero_apply] at this
          have hgi := hnn i; change (ofLex g i).toNat = 0 at this; omega
        rw [MvPowerSeries.coeff_one, ite_eq_right hne0]
      · rw [mvpsToHahnFun_apply_neg 1 hnn, ite_eq_right h0]
  map_mul' A B := by
    ext g
    by_cases hnn : ∀ i : Fin m, 0 ≤ ofLex g i
    · have hg_eq : g = natPiToLexInt fun i => (ofLex g i).toNat :=
        ofLex.injective (funext fun i => (Int.toNat_of_nonneg (hnn i)).symm)
      rw [hg_eq]
      let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (ofLex g i).toNat
      have hsupp : ∀ i : Fin m, 0 ≤ ofLex (natPiToLexInt fun j => (ofLex g j).toNat) i :=
        fun _ => Int.natCast_nonneg _
      have hA_eq : (Finsupp.equivFunOnFinite.symm fun i =>
          (ofLex (natPiToLexInt fun j => (ofLex g j).toNat) i).toNat) = α := by
        ext i; simp only [natPiToLexInt, eqFunSymm_apply, ofLex_toLex, Int.toNat_natCast]; rfl
      rw [mvpsToHahnFun_apply_pos (A * B) hsupp, hA_eq, MvPowerSeries.coeff_mul, HahnSeries.coeff_mul]
      classical
      let embedLex : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) ↪ Lex (Fin m → ℤ) × Lex (Fin m → ℤ) :=
        ⟨fun p => (natPiToLexInt p.1, natPiToLexInt p.2), fun p q hpq => by
          have h1 := natPiToLexInt_injective (Prod.ext_iff.mp hpq).1
          have h2 := natPiToLexInt_injective (Prod.ext_iff.mp hpq).2
          ext i <;> [exact congrFun h1 i; exact congrFun h2 i]⟩
      have hembed_apply : ∀ p, embedLex p = (natPiToLexInt p.1, natPiToLexInt p.2) := fun _ => rfl
      let S := (Finset.HasAntidiagonal.antidiagonal α).map embedLex
      have htot :
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, A.coeff p.1 * B.coeff p.2) =
          ∑ q ∈ S, (mvpsToHahnFun A).coeff q.1 * (mvpsToHahnFun B).coeff q.2 := by
        simp only [S, Finset.sum_map, hembed_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1 : ∀ i, 0 ≤ ofLex (natPiToLexInt (⇑p.1)) i := fun _ => Int.natCast_nonneg _
        have h2 : ∀ i, 0 ≤ ofLex (natPiToLexInt (⇑p.2)) i := fun _ => Int.natCast_nonneg _
        rw [mvpsToHahnFun_apply_pos A h1, mvpsToHahnFun_apply_pos B h2]
        have hp1 : (Finsupp.equivFunOnFinite.symm fun i =>
            (ofLex (natPiToLexInt (⇑p.1)) i).toNat) = p.1 := by
          ext i; simp only [natPiToLexInt, eqFunSymm_apply, ofLex_toLex, Int.toNat_natCast]
        have hp2 : (Finsupp.equivFunOnFinite.symm fun i =>
            (ofLex (natPiToLexInt (⇑p.2)) i).toNat) = p.2 := by
          ext i; simp only [natPiToLexInt, eqFunSymm_apply, ofLex_toLex, Int.toNat_natCast]
        rw [hp1, hp2]
      rw [htot]
      have hsub : Finset.antidiagonal (mvpsToHahnFun A).isPWO_support
          (mvpsToHahnFun B).isPWO_support (natPiToLexInt fun i => (ofLex g i).toNat) ⊆ S := by
        intro q hq
        rw [Finset.mem_antidiagonal] at hq
        rcases hq with ⟨hq1, hq2, hqsum⟩
        have h1nn : ∀ i : Fin m, 0 ≤ ofLex q.1 i := by
          by_contra hc; exact hq1 (mvpsToHahnFun_apply_neg A hc)
        have h2nn : ∀ i : Fin m, 0 ≤ ofLex q.2 i := by
          by_contra hc; exact hq2 (mvpsToHahnFun_apply_neg B hc)
        let p1 : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (ofLex q.1 i).toNat
        let p2 : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (ofLex q.2 i).toNat
        have hsum_α : p1 + p2 = α := by
          ext i
          have hi := congrFun (congrArg ofLex hqsum) i
          have h1i := h1nn i; have h2i := h2nn i; have hgi := hnn i
          have hci : ofLex (q.1 + q.2) i = ofLex q.1 i + ofLex q.2 i := rfl
          have hni : ofLex (natPiToLexInt fun j => (ofLex g j).toNat) i = ofLex g i := by
            dsimp only [natPiToLexInt]; exact Int.toNat_of_nonneg hgi
          change ((ofLex q.1 i).toNat + (ofLex q.2 i).toNat) = (ofLex g i).toNat
          rw [hci, hni] at hi; omega
        refine Finset.mem_map.mpr ⟨(p1, p2), Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_α, ?_⟩
        rw [hembed_apply]
        exact Prod.ext
          (ofLex.injective (funext fun i => Int.toNat_of_nonneg (h1nn i)))
          (ofLex.injective (funext fun i => Int.toNat_of_nonneg (h2nn i)))
      symm
      refine Finset.sum_subset hsub fun q hqS hqnot => ?_
      rw [Finset.mem_antidiagonal] at hqnot
      rcases Finset.mem_map.mp hqS with ⟨p, hp, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hembed_apply]
      have h1 : ∀ i, 0 ≤ ofLex (natPiToLexInt (⇑p.1)) i := fun _ => Int.natCast_nonneg _
      have h2 : ∀ i, 0 ≤ ofLex (natPiToLexInt (⇑p.2)) i := fun _ => Int.natCast_nonneg _
      have hp1 : (Finsupp.equivFunOnFinite.symm fun i =>
          (ofLex (natPiToLexInt (⇑p.1)) i).toNat) = p.1 := by
        ext i; simp only [natPiToLexInt, eqFunSymm_apply, ofLex_toLex, Int.toNat_natCast]
      have hp2 : (Finsupp.equivFunOnFinite.symm fun i =>
          (ofLex (natPiToLexInt (⇑p.2)) i).toNat) = p.2 := by
        ext i; simp only [natPiToLexInt, eqFunSymm_apply, ofLex_toLex, Int.toNat_natCast]
      have hsum : natPiToLexInt (⇑p.1) + natPiToLexInt (⇑p.2) =
          natPiToLexInt fun i => (ofLex g i).toNat := by
        rw [← natPiToLexInt_add]
        congr 1; funext i
        simpa [α] using congrArg (fun f : Fin m →₀ ℕ => f i) hp
      rw [mvpsToHahnFun_apply_pos A h1, mvpsToHahnFun_apply_pos B h2, hp1, hp2]
      by_cases hA0 : A.coeff p.1 = 0
      · simp [hA0]
      · by_cases hB0 : B.coeff p.2 = 0
        · simp [hB0]
        · exact absurd ⟨by
              rw [hembed_apply]
              change (mvpsToHahnFun A).coeff _ ≠ 0
              rwa [mvpsToHahnFun_apply_pos A h1, hp1],
            by
              rw [hembed_apply]
              change (mvpsToHahnFun B).coeff _ ≠ 0
              rwa [mvpsToHahnFun_apply_pos B h2, hp2],
            hsum⟩ hqnot
    · rw [mvpsToHahnFun_apply_neg (A * B) hnn, HahnSeries.coeff_mul]
      symm
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.mem_antidiagonal] at hq
      exfalso; apply hnn; intro i
      have h1nn : ∀ j : Fin m, 0 ≤ ofLex q.1 j := by
        by_contra hc; exact hq.1 (mvpsToHahnFun_apply_neg A hc)
      have h2nn : ∀ j : Fin m, 0 ≤ ofLex q.2 j := by
        by_contra hc; exact hq.2.1 (mvpsToHahnFun_apply_neg B hc)
      have hi : ofLex q.1 i + ofLex q.2 i = ofLex g i := congrFun (congrArg ofLex hq.2.2) i
      have h1i := h1nn i; have h2i := h2nn i; omega
  map_zero' := by ext g; dsimp only [mvpsToHahnFun, HahnSeries.coeff_zero]; split_ifs <;> rfl
  map_add' A B := by
    ext g; dsimp only [mvpsToHahnFun, HahnSeries.coeff_add]; split_ifs <;> simp
  commutes' r := by
    ext g
    have halg : algebraMap K (MvPowerSeries (Fin m) K) r = MvPowerSeries.C r := rfl
    have hid : algebraMap K K r = r := rfl
    rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply, halg, hid]
    by_cases h0 : g = 0
    · subst h0
      have h0nn : ∀ i : Fin m, 0 ≤ ofLex (0 : Lex (Fin m → ℤ)) i := fun _ => le_refl 0
      have hz : (Finsupp.equivFunOnFinite.symm fun i : Fin m =>
          (ofLex (0 : Lex (Fin m → ℤ)) i).toNat) = 0 := by ext i; rfl
      rw [mvpsToHahnFun_apply_pos _ h0nn, hz, HahnSeries.coeff_single, ite_eq_left rfl,
        MvPowerSeries.coeff_C, ite_eq_left rfl]
    · by_cases hnn : ∀ i : Fin m, 0 ≤ ofLex g i
      · have hne0 : (Finsupp.equivFunOnFinite.symm fun i : Fin m => (ofLex g i).toNat) ≠ 0 := by
          intro hz; apply h0; apply ofLex.injective; funext i
          change ofLex g i = 0
          have := congrArg (fun f : Fin m →₀ ℕ => f i) hz
          rw [eqFunSymm_apply, Finsupp.coe_zero, Pi.zero_apply] at this
          have hgi := hnn i; change (ofLex g i).toNat = 0 at this; omega
        rw [mvpsToHahnFun_apply_pos _ hnn, MvPowerSeries.coeff_C,
          ite_eq_right hne0, HahnSeries.coeff_single, ite_eq_right h0]
      · rw [mvpsToHahnFun_apply_neg _ hnn, HahnSeries.coeff_single, ite_eq_right h0]

private theorem mvpsToHahn_injective {m : ℕ} {K : Type*} [CommRing K] :
    Function.Injective (mvpsToHahn (m := m) (K := K)) := by
  intro A B hab
  ext α
  have hc := congrArg (fun h : HahnSeries (Lex (Fin m → ℤ)) K => h.coeff (natPiToLexInt α)) hab
  have hnn : ∀ i : Fin m, 0 ≤ ofLex (natPiToLexInt (⇑α)) i := fun _ => Int.natCast_nonneg _
  change (mvpsToHahnFun A).coeff _ = (mvpsToHahnFun B).coeff _ at hc
  rw [mvpsToHahnFun_apply_pos A hnn, mvpsToHahnFun_apply_pos B hnn] at hc
  have hα : (Finsupp.equivFunOnFinite.symm fun i => (ofLex (natPiToLexInt (⇑α)) i).toNat) = α := by
    ext i; simp only [natPiToLexInt, eqFunSymm_apply, ofLex_toLex, Int.toNat_natCast]
  rwa [hα] at hc

private noncomputable def mvPolyToHahn {m : ℕ} {K : Type*} [CommRing K] :
    MvPolynomial (Fin m) K →ₐ[K] HahnSeries (Lex (Fin m → ℤ)) K :=
  (mvpsToHahn (m := m) (K := K)).comp (MvPolynomial.coeToMvPowerSeries.algHom K)

private theorem mvPolyToHahn_injective {m : ℕ} {K : Type*} [CommRing K] :
    Function.Injective (mvPolyToHahn (m := m) (K := K)) :=
  mvpsToHahn_injective.comp fun _ _ h => mvPoly_coe_injective h

private noncomputable def hahnThetaFun {m : ℕ} {K : Type*} [CommRing K] (i : Fin m)
    (h : HahnSeries (Lex (Fin m → ℤ)) K) : HahnSeries (Lex (Fin m → ℤ)) K where
  coeff g := (ofLex g i : K) * h.coeff g
  isPWO_support' := h.isPWO_support.mono fun g hg => by
    rw [Function.mem_support] at hg
    exact Function.mem_support.mpr fun h0 => hg (by rw [h0, mul_zero])

private noncomputable def hahnTheta {m : ℕ} {K : Type*} [CommRing K] (i : Fin m) :
    HahnSeries (Lex (Fin m → ℤ)) K →ₗ[K] HahnSeries (Lex (Fin m → ℤ)) K where
  toFun := hahnThetaFun i
  map_add' f g := by ext x; dsimp only [hahnThetaFun, HahnSeries.coeff_add]; ring
  map_smul' c f := by
    ext x
    change (ofLex x i : K) * (c • f).coeff x = (c • hahnThetaFun i f).coeff x
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    change (ofLex x i : K) * (c * f.coeff x) = c * ((ofLex x i : K) * f.coeff x)
    ring

@[simp]
private theorem coeff_hahnTheta {m : ℕ} {K : Type*} [CommRing K] (i : Fin m)
    (h : HahnSeries (Lex (Fin m → ℤ)) K) (g : Lex (Fin m → ℤ)) :
    (hahnTheta i h).coeff g = (ofLex g i : K) * h.coeff g := rfl

private theorem hahnAntidiag_sum_subset {m : ℕ} {K : Type*} [CommRing K]
    (f g : HahnSeries (Lex (Fin m → ℤ)) K) (c : Lex (Fin m → ℤ))
    (S : Finset (Lex (Fin m → ℤ) × Lex (Fin m → ℤ)))
    (hsub : Finset.antidiagonal f.isPWO_support g.isPWO_support c ⊆ S)
    (hadd : ∀ p ∈ S, p.1 + p.2 = c) :
    (∑ p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support c, f.coeff p.1 * g.coeff p.2) =
      ∑ p ∈ S, f.coeff p.1 * g.coeff p.2 := by
  refine Finset.sum_subset hsub fun p hp hnot => ?_
  rw [Finset.mem_antidiagonal] at hnot
  by_cases hf0 : f.coeff p.1 = 0
  · simp [hf0]
  · by_cases hg0 : g.coeff p.2 = 0
    · simp [hg0]
    · exact absurd ⟨hf0, hg0, hadd p hp⟩ hnot

private theorem hahnTheta_mul {m : ℕ} {K : Type*} [CommRing K] (i : Fin m)
    (f g : HahnSeries (Lex (Fin m → ℤ)) K) :
    hahnTheta i (f * g) = f * hahnTheta i g + hahnTheta i f * g := by
  ext c
  rw [HahnSeries.coeff_add, coeff_hahnTheta, HahnSeries.coeff_mul, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul]
  let A1 := Finset.antidiagonal f.isPWO_support g.isPWO_support c
  let A2 := Finset.antidiagonal f.isPWO_support (hahnTheta i g).isPWO_support c
  let A3 := Finset.antidiagonal (hahnTheta i f).isPWO_support g.isPWO_support c
  let S := A1 ∪ (A2 ∪ A3)
  have hSadd : ∀ p ∈ S, p.1 + p.2 = c := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp23
    · exact (Finset.mem_antidiagonal.mp hp1).2.2
    · rcases Finset.mem_union.mp hp23 with hp2 | hp3
      · exact (Finset.mem_antidiagonal.mp hp2).2.2
      · exact (Finset.mem_antidiagonal.mp hp3).2.2
  rw [hahnAntidiag_sum_subset f g c S Finset.subset_union_left hSadd,
    hahnAntidiag_sum_subset f (hahnTheta i g) c S
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right) hSadd,
    hahnAntidiag_sum_subset (hahnTheta i f) g c S
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right) hSadd,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hadd : ofLex c i = ofLex p.1 i + ofLex p.2 i :=
    (congrFun (congrArg ofLex (hSadd p hp)) i).symm
  simp only [coeff_hahnTheta, hadd, Int.cast_add]; ring

private theorem hahnTheta_mvpsToHahn {m : ℕ} {K : Type*} [CommRing K] (i : Fin m)
    (F : MvPowerSeries (Fin m) K) :
    hahnTheta i (mvpsToHahn F) = mvpsToHahn (mvTheta i F) := by
  ext g
  change (ofLex g i : K) * (mvpsToHahnFun F).coeff g = (mvpsToHahnFun (mvTheta i F)).coeff g
  by_cases hnn : ∀ j : Fin m, 0 ≤ ofLex g j
  · rw [mvpsToHahnFun_apply_pos F hnn, mvpsToHahnFun_apply_pos (mvTheta i F) hnn,
      mvTheta_coeff, eqFunSymm_apply]
    have hgi : ((ofLex g i).toNat : K) = (ofLex g i : K) := by
      have hnat : ((ofLex g i).toNat : ℤ) = ofLex g i := Int.toNat_of_nonneg (hnn i)
      rw [← Int.cast_natCast ((ofLex g i).toNat), hnat]
    rw [hgi]
  · rw [mvpsToHahnFun_apply_neg F hnn, mvpsToHahnFun_apply_neg (mvTheta i F) hnn, mul_zero]

private theorem hahnTheta_iterate_mvpsToHahn {m : ℕ} {K : Type*} [CommRing K] (i : Fin m)
    (F : MvPowerSeries (Fin m) K) :
    ∀ n : ℕ, (hahnTheta i)^[n] (mvpsToHahn F) = mvpsToHahn ((mvTheta i)^[n] F)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hahnTheta_iterate_mvpsToHahn i F n, hahnTheta_mvpsToHahn]

private noncomputable def hahnDiffOp {k : ℕ} {K : Type*} [CommRing K] :
    HahnSeries (Lex (Fin (k + 2) → ℤ)) K →ₗ[K] HahnSeries (Lex (Fin (k + 2) → ℤ)) K :=
  hahnTheta 1 - hahnTheta 0

private theorem hahnDiffOp_mul {k : ℕ} {K : Type*} [CommRing K]
    (f g : HahnSeries (Lex (Fin (k + 2) → ℤ)) K) :
    hahnDiffOp (f * g) = f * hahnDiffOp g + hahnDiffOp f * g := by
  dsimp only [hahnDiffOp, LinearMap.sub_apply]
  rw [hahnTheta_mul, hahnTheta_mul]; ring

private theorem hahnDiffOp_inv {k : ℕ} {K : Type*} [Field K]
    {q : HahnSeries (Lex (Fin (k + 2) → ℤ)) K} (hq : q ≠ 0) :
    hahnDiffOp q⁻¹ = -(hahnDiffOp q) * (q⁻¹ * q⁻¹) := by
  have h1 : hahnDiffOp (1 : HahnSeries (Lex (Fin (k + 2) → ℤ)) K) = 0 := by
    ext g; simp only [hahnDiffOp, LinearMap.sub_apply, HahnSeries.coeff_sub, coeff_hahnTheta,
      HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases hg : g = 0
    · subst hg
      have h0i : ∀ i : Fin (k + 2), ofLex (0 : Lex (Fin (k + 2) → ℤ)) i = 0 := fun _ => rfl
      simp [h0i]
    · simp [hg]
  have hmul := hahnDiffOp_mul q q⁻¹
  rw [mul_inv_cancel₀ hq, h1] at hmul
  have heq : q * hahnDiffOp q⁻¹ = -(hahnDiffOp q * q⁻¹) := eq_neg_of_add_eq_zero_left hmul.symm
  calc hahnDiffOp q⁻¹ = q⁻¹ * (q * hahnDiffOp q⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    _ = q⁻¹ * (-(hahnDiffOp q * q⁻¹)) := by rw [heq]
    _ = -(hahnDiffOp q) * (q⁻¹ * q⁻¹) := by ring

private theorem hahnDiffOp_pow {k : ℕ} {K : Type*} [CommRing K]
    (f : HahnSeries (Lex (Fin (k + 2) → ℤ)) K) :
    ∀ n : ℕ, hahnDiffOp (f ^ n) = (n : K) • (f ^ (n - 1) * hahnDiffOp f)
  | 0 => by
      ext g; simp only [pow_zero, hahnDiffOp, LinearMap.sub_apply, HahnSeries.coeff_sub,
        coeff_hahnTheta, HahnSeries.coeff_one, Nat.cast_zero, zero_smul, HahnSeries.coeff_zero]
      by_cases hg : g = 0
      · subst hg
        have h0i : ∀ i : Fin (k + 2), ofLex (0 : Lex (Fin (k + 2) → ℤ)) i = 0 := fun _ => rfl
        simp [h0i]
      · simp [hg]
  | n + 1 => by
      rw [pow_succ, hahnDiffOp_mul, hahnDiffOp_pow f n]
      cases n with
      | zero => simp
      | succ m =>
          change f ^ (m + 1) * hahnDiffOp f + ((m + 1 : ℕ) : K) • (f ^ m * hahnDiffOp f) * f =
            ((m + 1 + 1 : ℕ) : K) • (f ^ (m + 1) * hahnDiffOp f)
          rw [Algebra.smul_def, Algebra.smul_def]
          push_cast; ring

private noncomputable def hahnDiagPair {k : ℕ} {K : Type*} [CommRing K]
    (h : HahnSeries (Lex (Fin (k + 2) → ℤ)) K) : MvPowerSeries (Fin (k + 1)) K :=
  fun β => h.coeff (natPiToLexInt (pairLift β))

private theorem hahnDiagPair_mvpsToHahn {k : ℕ} {K : Type*} [CommRing K]
    (G : MvPowerSeries (Fin (k + 2)) K) :
    hahnDiagPair (mvpsToHahn G) = diagPair G := by
  ext β
  have hnn : ∀ i : Fin (k + 2), 0 ≤ ofLex (natPiToLexInt (pairLift β)) i :=
    fun _ => Int.natCast_nonneg _
  change (mvpsToHahnFun G).coeff (natPiToLexInt (pairLift β)) = G.coeff (pairLift β)
  rw [mvpsToHahnFun_apply_pos G hnn]
  congr 1

private theorem hahnDiagPair_hahnDiffOp_eq_zero {k : ℕ} {K : Type*} [CommRing K]
    (h : HahnSeries (Lex (Fin (k + 2) → ℤ)) K) :
    hahnDiagPair (hahnDiffOp h) = 0 := by
  ext β
  dsimp only [hahnDiagPair, MvPowerSeries.coeff_zero, Pi.zero_apply]
  change (hahnTheta 1 h - hahnTheta 0 h).coeff (natPiToLexInt (pairLift β)) = 0
  rw [HahnSeries.coeff_sub, coeff_hahnTheta, coeff_hahnTheta]
  simp [natPiToLexInt]

private def weakCompFinset : (m : ℕ) → ℕ → Finset (Fin m → ℕ)
  | 0, _ => Finset.univ
  | m + 1, M => (Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (M + 1)).filter fun f =>
      (∑ i : Fin (m + 1), f i) ≤ M

private theorem mem_weakCompFinset {m M : ℕ} {f : Fin m → ℕ} :
    f ∈ weakCompFinset m M ↔ (∑ i : Fin m, f i) ≤ M := by
  cases m with
  | zero => exact ⟨fun _ => by simp, fun _ => Finset.mem_univ _⟩
  | succ m' =>
      simp only [weakCompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      exact ⟨fun h => h.2, fun hsum => ⟨fun i =>
        lt_of_le_of_lt (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)) hsum) (Nat.lt_succ_self M), hsum⟩⟩

private theorem weakCompFinset_card :
    ∀ m M : ℕ, (weakCompFinset m M).card = Nat.choose (M + m) m
  | 0, _ => by simp [weakCompFinset]
  | m + 1, 0 => by
      have heq : weakCompFinset (m + 1) 0 = {fun _ : Fin (m + 1) => 0} := by
        ext f; rw [mem_weakCompFinset, Finset.mem_singleton]
        refine ⟨fun hsum => funext fun i => ?_, fun h => by subst h; simp⟩
        have hle : f i ≤ ∑ j : Fin (m + 1), f j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
        omega
      rw [heq, Finset.card_singleton, Nat.zero_add, Nat.choose_self]
  | m + 1, M + 1 => by
      have ihM := weakCompFinset_card (m + 1) M
      have ihm := weakCompFinset_card m (M + 1)
      let f0 : (Fin m → ℕ) ↪ (Fin (m + 1) → ℕ) :=
        ⟨fun g => Fin.cons (α := fun _ => ℕ) 0 g, fun a b h => funext fun i => by
          simpa [Fin.cons_succ] using congrFun h i.succ⟩
      let f1 : (Fin (m + 1) → ℕ) ↪ (Fin (m + 1) → ℕ) :=
        ⟨fun g => Fin.cons (α := fun _ => ℕ) (g 0 + 1) (fun j : Fin m => g j.succ),
          fun a b h => funext fun i => by
            refine Fin.cases ?_ (fun j => ?_) i
            · have h0 := congrFun h 0; simp at h0; omega
            · simpa [Fin.cons_succ] using congrFun h j.succ⟩
      have hf0_app : ∀ g i, f0 g i = Fin.cons (α := fun _ => ℕ) 0 g i := fun _ _ => rfl
      have hf1_app : ∀ g i, f1 g i =
          Fin.cons (α := fun _ => ℕ) (g 0 + 1) (fun j : Fin m => g j.succ) i := fun _ _ => rfl
      let s0 := (weakCompFinset m (M + 1)).map f0
      let s1 := (weakCompFinset (m + 1) M).map f1
      have hunion : weakCompFinset (m + 1) (M + 1) = s0 ∪ s1 := by
        ext f
        rw [mem_weakCompFinset, Finset.mem_union]
        by_cases hf0 : f 0 = 0
        · constructor
          · intro hsum; left
            refine Finset.mem_map.mpr ⟨fun j => f j.succ, mem_weakCompFinset.mpr ?_,
              funext (Fin.cases hf0.symm fun _ => rfl)⟩
            rw [Fin.sum_univ_succ, hf0, zero_add] at hsum; exact hsum
          · rintro (hm | hm)
            · rcases Finset.mem_map.mp hm with ⟨g, hg, rfl⟩
              have hsum' := mem_weakCompFinset.mp hg
              rw [Fin.sum_univ_succ]
              simp only [hf0_app, Fin.cons_zero, Fin.cons_succ, zero_add]
              exact hsum'
            · rcases Finset.mem_map.mp hm with ⟨g, _, heq⟩
              exfalso; have h0 := congrFun heq 0; simp only [hf1_app, Fin.cons_zero] at h0; omega
        · constructor
          · intro hsum; right
            refine Finset.mem_map.mpr ⟨Fin.cons (α := fun _ => ℕ) (f 0 - 1) (fun j => f j.succ),
              mem_weakCompFinset.mpr ?_, funext fun i => Fin.cases (by
                simp only [hf1_app, Fin.cons_zero]; omega) (fun j => rfl) i⟩
            rw [Fin.sum_univ_succ] at hsum ⊢; simp only [Fin.cons_zero, Fin.cons_succ]; omega
          · rintro (hm | hm)
            · rcases Finset.mem_map.mp hm with ⟨g, _, heq⟩
              exfalso; have h0 := congrFun heq 0; simp only [hf0_app, Fin.cons_zero] at h0; omega
            · rcases Finset.mem_map.mp hm with ⟨g, hg, rfl⟩
              have hsum' := mem_weakCompFinset.mp hg
              rw [Fin.sum_univ_succ] at hsum' ⊢
              simp only [hf1_app, Fin.cons_zero, Fin.cons_succ]; omega
      have hdisj : Disjoint s0 s1 := Finset.disjoint_left.mpr fun f hf0 hf1 => by
        rcases Finset.mem_map.mp hf0 with ⟨g0, _, rfl⟩
        rcases Finset.mem_map.mp hf1 with ⟨g1, _, heq⟩
        have h0 := congrFun heq 0
        simp only [hf0_app, hf1_app, Fin.cons_zero] at h0; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, ihm, ihM]
      rw [show M + 1 + m = M + m + 1 by omega, show M + (m + 1) = M + m + 1 by omega,
        show M + 1 + (m + 1) = M + m + 1 + 1 by omega, ← Nat.choose_succ_succ (M + m + 1) m]

private noncomputable def degLEExps (m M : ℕ) : Finset (Fin m →₀ ℕ) :=
  (weakCompFinset m M).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

private theorem degLEExps_card (m M : ℕ) : (degLEExps m M).card = Nat.choose (M + m) m := by
  rw [degLEExps, Finset.card_map, weakCompFinset_card]

private theorem mem_degLEExps {m M : ℕ} {α : Fin m →₀ ℕ} :
    α ∈ degLEExps m M ↔ (∑ i : Fin m, α i) ≤ M := by
  rw [degLEExps, Finset.mem_map]
  exact ⟨fun ⟨_, hf, h⟩ => by subst h; simpa using mem_weakCompFinset.mp hf,
    fun hsum => ⟨⇑α, mem_weakCompFinset.mpr hsum, by ext i; simp⟩⟩

private noncomputable def polyDegLE (m M : ℕ) (K : Type*) [Field K] :
    Submodule K (MvPolynomial (Fin m) K) where
  carrier := { P | P.totalDegree ≤ M }
  zero_mem' := by simp
  add_mem' ha hb := le_trans (MvPolynomial.totalDegree_add _ _) (max_le ha hb)
  smul_mem' c P hP := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa using hP)

private noncomputable def polyDegLEBasis (m M : ℕ) (K : Type*) [Field K] :
    Module.Basis (degLEExps m M) K (polyDegLE m M K) :=
  let vec : degLEExps m M → polyDegLE m M K := fun α =>
    ⟨MvPolynomial.monomial α.1 (1 : K),
      le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact mem_degLEExps.mp α.2)⟩
  have hli : LinearIndependent K vec := Fintype.linearIndependent_iff.mpr fun c hc α => by
    have hcoeff := congrArg (fun p : polyDegLE m M K => p.1.coeff α.1) hc
    have hz : (0 : MvPolynomial (Fin m) K).coeff α.1 = 0 := by simp
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero, hz, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single α] at hcoeff
    · simp only [Submodule.coe_smul, smul_eq_mul, vec, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, ↓reduceIte, mul_one] at hcoeff
      exact hcoeff
    · intro β _ hne
      simp only [Submodule.coe_smul, smul_eq_mul, vec, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, ite_eq_right (fun h => hne (Subtype.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsp : ⊤ ≤ Submodule.span K (Set.range vec) := by
    rintro ⟨P, hP⟩ _
    have hmem_deg : ∀ α ∈ P.support, α ∈ degLEExps m M := fun α hα => by
      rw [mem_degLEExps]
      have hle := le_trans (MvPolynomial.le_totalDegree hα) hP
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
    have heq : (⟨P, hP⟩ : polyDegLE m M K) =
        ∑ α ∈ (degLEExps m M).attach, P.coeff α.1 • vec α := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, vec]
      rw [Finset.sum_attach (degLEExps m M) fun α => P.coeff α • MvPolynomial.monomial α (1 : K)]
      simp_rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      conv_lhs => rw [MvPolynomial.as_sum P]
      exact Finset.sum_subset hmem_deg fun α _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.monomial_zero]
    rw [heq]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  Module.Basis.mk hli hsp

private theorem finrank_polyDegLE (m M : ℕ) (K : Type*) [Field K] :
    Module.finrank K (polyDegLE m M K) = Nat.choose (M + m) m := by
  rw [Module.finrank_eq_card_basis (polyDegLEBasis m M K), Fintype.card_coe, degLEExps_card]

private theorem diffSliceExps_card_le (k M : ℕ) (s₀ : ℤ) :
    ((degLEExps (k + 2) M).filter fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀).card ≤
      Nat.choose (M + (k + 1)) (k + 1) := by
  rw [← weakCompFinset_card (k + 1) M]
  refine Finset.card_le_card_of_injOn
    (fun α => Fin.cons (min (α 0) (α 1)) (fun j : Fin k => α j.succ.succ)) ?_ ?_
  · intro α hα
    rw [Finset.mem_coe, Finset.mem_filter] at hα
    have hsum := mem_degLEExps.mp hα.1
    rw [Finset.mem_coe, mem_weakCompFinset, Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro α₁ hα₁ α₂ hα₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hα₁ hα₂
    have hs1 : (α₁ 0 : ℤ) - (α₁ 1 : ℤ) = s₀ := hα₁.2
    have hs2 : (α₂ 0 : ℤ) - (α₂ 1 : ℤ) = s₀ := hα₂.2
    have h0 := congrFun heq 0; simp only [Fin.cons_zero] at h0
    ext i
    refine Fin.cases (by omega) (fun i1 => Fin.cases (by
        change α₁ 1 = α₂ 1; omega)
      (fun j => by simpa [Fin.cons_succ] using congrFun heq j.succ) i1) i

private noncomputable def diffSliceExps (k M : ℕ) (s₀ : ℤ) : Finset (Fin (k + 2) →₀ ℕ) :=
  (degLEExps (k + 2) M).filter fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀

private noncomputable def diffSliceSubmodule (k M : ℕ) (s₀ : ℤ) (K : Type*) [Field K] :
    Submodule K (MvPolynomial (Fin (k + 2)) K) :=
  Submodule.span K ((fun α => MvPolynomial.monomial α (1 : K)) '' (diffSliceExps k M s₀ : Set _))

private theorem diffSliceSubmodule_finrank (k M : ℕ) (s₀ : ℤ) (K : Type*) [Field K] :
    Module.Finite K (diffSliceSubmodule k M s₀ K) ∧
      Module.finrank K (diffSliceSubmodule k M s₀ K) ≤ Nat.choose (M + (k + 1)) (k + 1) := by
  have : Module.Finite K (diffSliceSubmodule k M s₀ K) :=
    Module.Finite.span_of_finite K ((diffSliceExps k M s₀).finite_toSet.image _)
  refine ⟨this, ?_⟩
  let vec : diffSliceExps k M s₀ → diffSliceSubmodule k M s₀ K := fun α =>
    ⟨MvPolynomial.monomial α.1 1, Submodule.subset_span ⟨α.1, α.2, rfl⟩⟩
  have htop : Submodule.span K (Set.range vec) = ⊤ := eq_top_iff.mpr fun ⟨p, hp⟩ _ => by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ hc => Submodule.smul_mem _ c hc) hp
    rintro _ ⟨α, hα, rfl⟩; exact Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  refine le_trans (finrank_le_of_span_eq_top htop) ?_
  rw [Fintype.card_coe]
  exact diffSliceExps_card_le k M s₀

private theorem choose_sub_choose_le :
    ∀ d n r : ℕ,
      Nat.choose (n + d + (r + 1)) (r + 1) - Nat.choose (n + (r + 1)) (r + 1) ≤
        d * Nat.choose (n + d + r) r
  | 0, _, _ => by simp
  | d + 1, n, r => by
      have ih := choose_sub_choose_le d n r
      have hpas : Nat.choose (n + (d + 1) + (r + 1)) (r + 1) =
          Nat.choose (n + d + (r + 1)) (r + 1) + Nat.choose (n + d + (r + 1)) r := by
        rw [show n + (d + 1) + (r + 1) = (n + d + (r + 1)) + 1 by omega, Nat.choose_succ_succ,
          Nat.succ_eq_add_one, add_comm (Nat.choose (n + d + (r + 1)) r) _]
      have hle1 : Nat.choose (n + d + (r + 1)) r ≤ Nat.choose (n + (d + 1) + r) r :=
        Nat.choose_le_choose r (by omega)
      have hle2 : Nat.choose (n + d + r) r ≤ Nat.choose (n + (d + 1) + r) r :=
        Nat.choose_le_choose r (by omega)
      have hmono : Nat.choose (n + (r + 1)) (r + 1) ≤ Nat.choose (n + d + (r + 1)) (r + 1) :=
        Nat.choose_le_choose (r + 1) (by omega)
      rw [hpas]
      calc Nat.choose (n + d + (r + 1)) (r + 1) + Nat.choose (n + d + (r + 1)) r -
            Nat.choose (n + (r + 1)) (r + 1)
          = (Nat.choose (n + d + (r + 1)) (r + 1) - Nat.choose (n + (r + 1)) (r + 1)) +
              Nat.choose (n + d + (r + 1)) r := by omega
        _ ≤ d * Nat.choose (n + (d + 1) + r) r + Nat.choose (n + (d + 1) + r) r := by
            nlinarith
        _ = (d + 1) * Nat.choose (n + (d + 1) + r) r := by ring

private theorem choose_two_mul_add_le (C M r : ℕ) (hCM : C ≤ M) :
    Nat.choose (2 * M + C + r) r ≤ 3 ^ r * Nat.choose (M + r) r := by
  have hdesc : ∀ k : ℕ, (2 * M + C + k).descFactorial k ≤ 3 ^ k * (M + k).descFactorial k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show 2 * M + C + (k + 1) = (2 * M + C + k) + 1 by omega,
          show M + (k + 1) = (M + k) + 1 by omega,
          Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, pow_succ']
        calc (2 * M + C + k + 1) * (2 * M + C + k).descFactorial k
            ≤ (3 * (M + k + 1)) * (3 ^ k * (M + k).descFactorial k) :=
              Nat.mul_le_mul (by omega) ih
          _ = 3 * 3 ^ k * ((M + k + 1) * (M + k).descFactorial k) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact hdesc r

private theorem finrank_range_add_finrank_ker_local {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← f.quotKerEquivRange.finrank_eq, (LinearMap.ker f).finrank_quotient_add_finrank]

private theorem exists_ne_zero_in_ker_of_finrank_lt {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (f : V →ₗ[K] W) (hlt : Module.finrank K W < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  have hr := Submodule.finrank_le (LinearMap.range f)
  have hsum := finrank_range_add_finrank_ker_local f
  have hker_pos : 0 < Module.finrank K (LinearMap.ker f) := by omega
  have hne : LinearMap.ker f ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

private noncomputable def hahnThetaMulti {m : ℕ} {K : Type*} [CommRing K]
    (a : Fin m → ℕ) (h : HahnSeries (Lex (Fin m → ℤ)) K) :
    HahnSeries (Lex (Fin m → ℤ)) K where
  coeff g := (∏ i : Fin m, (ofLex g i : K) ^ a i) * h.coeff g
  isPWO_support' := h.isPWO_support.mono fun g hg => by
    rw [Function.mem_support] at hg
    exact Function.mem_support.mpr fun h0 => hg (by rw [h0, mul_zero])

@[simp]
private theorem coeff_hahnThetaMulti {m : ℕ} {K : Type*} [CommRing K]
    (a : Fin m → ℕ) (h : HahnSeries (Lex (Fin m → ℤ)) K) (g : Lex (Fin m → ℤ)) :
    (hahnThetaMulti a h).coeff g = (∏ i : Fin m, (ofLex g i : K) ^ a i) * h.coeff g := rfl

private theorem hahnThetaMulti_zero {m : ℕ} {K : Type*} [CommRing K]
    (h : HahnSeries (Lex (Fin m → ℤ)) K) : hahnThetaMulti 0 h = h := by ext g; simp

private theorem hahnThetaMulti_add {m : ℕ} {K : Type*} [CommRing K]
    (a b : Fin m → ℕ) (h : HahnSeries (Lex (Fin m → ℤ)) K) :
    hahnThetaMulti (a + b) h = hahnThetaMulti a (hahnThetaMulti b h) := by
  ext g; simp only [coeff_hahnThetaMulti, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring

private theorem hahnThetaMulti_sum_add {m : ℕ} {K : Type*} [CommRing K]
    (a : Fin m → ℕ) (f g : HahnSeries (Lex (Fin m → ℤ)) K) :
    hahnThetaMulti a (f + g) = hahnThetaMulti a f + hahnThetaMulti a g := by
  ext x; simp [mul_add]

private theorem hahnThetaMulti_single {m : ℕ} {K : Type*} [CommRing K]
    (i : Fin m) (n : ℕ) (h : HahnSeries (Lex (Fin m → ℤ)) K) :
    hahnThetaMulti (fun j => if j = i then n else 0) h = (hahnTheta i)^[n] h := by
  induction n generalizing h with
  | zero => ext g; simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']; ext g
      have hprod : (∏ j : Fin m, (ofLex g j : K) ^ (if j = i then n + 1 else 0)) =
          (ofLex g i : K) * ∏ j : Fin m, (ofLex g j : K) ^ (if j = i then n else 0) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, pow_succ']
        have heq : (∏ x ∈ Finset.univ.erase i, (ofLex g x : K) ^ (if x = i then n else 0)) =
            ∏ x ∈ Finset.univ.erase i, (ofLex g x : K) ^ (if x = i then n + 1 else 0) :=
          Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        rw [heq]; ring
      have h2 := congrArg (fun u : HahnSeries (Lex (Fin m → ℤ)) K => u.coeff g) (ih h)
      rw [coeff_hahnThetaMulti] at h2
      rw [coeff_hahnThetaMulti, hprod, coeff_hahnTheta, ← h2, mul_assoc]

private theorem hahnTheta_mvPolyToHahn {m : ℕ} {K : Type*} [CommRing K] (i : Fin m)
    (P : MvPolynomial (Fin m) K) :
    hahnTheta i (mvPolyToHahn P) =
      mvPolyToHahn (MvPolynomial.X i * MvPolynomial.pderiv i P) := by
  dsimp only [mvPolyToHahn, AlgHom.comp_apply]
  rw [coeToMvPS_algHom_self, hahnTheta_mvpsToHahn, coeToMvPS_algHom_self]
  congr 1
  simp [mvTheta, MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPowerSeries.pderiv_coe]

private theorem mvPoly_x_mul_pderiv_totalDegree_le {m : ℕ} {K : Type*} [CommRing K]
    (i : Fin m) (P : MvPolynomial (Fin m) K) :
    (MvPolynomial.X i * MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree := by
  change (MvPolynomial.X i * MvPolynomial.pderiv i P).support.sup (fun α => α.sum fun _ e => e) ≤
    P.totalDegree
  refine Finset.sup_le fun α hα => ?_
  rw [MvPolynomial.mem_support_iff] at hα
  by_cases hi : α i = 0
  · exfalso; apply hα; rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun pr hpr => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpr
    by_cases hx : pr.1 = Finsupp.single i 1
    · rw [hx] at hpr; have hf := congrArg (fun f : Fin m →₀ ℕ => f i) hpr; simp [hi] at hf
    · rw [MvPolynomial.coeff_X, ite_eq_right (fun h => hx h.symm), zero_mul]
  · have hadd : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext l
      by_cases hl : l = i
      · subst hl; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]; omega
      · simp [hl]
    have hc : ((MvPolynomial.X i : MvPolynomial (Fin m) K) * MvPolynomial.pderiv i P).coeff α ≠ 0 :=
      hα
    rw [hadd, mul_comm, MvPolynomial.coeff_mul_X, MvPolynomial.coeff_pderiv, ← hadd] at hc
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr fun h0 => by simp [h0] at hc)

private noncomputable def fRatTheta {m : ℕ} {K : Type*} [Field K] (i : Fin m)
    (c : FractionRing (MvPolynomial (Fin m) K)) :
    FractionRing (MvPolynomial (Fin m) K) :=
  Localization.liftOn c
    (fun P Q =>
      (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
        ((MvPolynomial.X i * MvPolynomial.pderiv i P) * Q.1 -
          P * (MvPolynomial.X i * MvPolynomial.pderiv i Q.1))) /
      (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (Q.1 * Q.1)))
    (by
      intro P₁ P₂ Q₁ Q₂ hr
      have hr0 : Q₂.1 * P₁ = Q₁.1 * P₂ := by simpa [Localization.r_iff_exists] using hr
      have hr' : P₁ * Q₂.1 = P₂ * Q₁.1 := by linear_combination hr0
      have hQ1 : algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) Q₁.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors Q₁.2
      have hQ2 : algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) Q₂.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors Q₂.2
      rw [div_eq_div_iff (by simp [hQ1]) (by simp [hQ2]), ← map_mul, ← map_mul]
      refine congrArg (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))) ?_
      have hd := congrArg (fun R : MvPolynomial (Fin m) K =>
        MvPolynomial.X i * MvPolynomial.pderiv i R) hr'
      have hleib : ∀ A B : MvPolynomial (Fin m) K,
          MvPolynomial.X i * MvPolynomial.pderiv i (A * B) =
            (MvPolynomial.X i * MvPolynomial.pderiv i A) * B +
              A * (MvPolynomial.X i * MvPolynomial.pderiv i B) := fun A B => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      rw [hleib, hleib] at hd
      linear_combination (Q₁.1 * Q₂.1) * hd -
        ((MvPolynomial.X i * MvPolynomial.pderiv i Q₁.1) * Q₂.1 +
          Q₁.1 * (MvPolynomial.X i * MvPolynomial.pderiv i Q₂.1)) * hr')

private theorem hahnTheta_lift_eq {m : ℕ} {K : Type*} [Field K] (i : Fin m)
    (c : FractionRing (MvPolynomial (Fin m) K)) :
    hahnTheta i (IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) c) =
      IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) (fRatTheta i c) := by
  induction c using Localization.induction_on with
  | H x =>
      rcases x with ⟨P, ⟨Q, hQ⟩⟩
      have hQ0 : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ
      have hQ_ne : mvPolyToHahn Q ≠ 0 := fun h =>
        hQ0 (mvPolyToHahn_injective (h.trans (map_zero _).symm))
      have hmk : IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K))
          (Localization.mk P ⟨Q, hQ⟩) = mvPolyToHahn P / mvPolyToHahn Q := by
        rw [Localization.mk_eq_mk', IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']; rfl
      have hlift : ∀ R : MvPolynomial (Fin m) K,
          IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K))
            (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) R) =
          mvPolyToHahn R := fun R => by
        rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
      conv_lhs => rw [hmk, div_eq_mul_inv]
      conv_rhs => rw [fRatTheta, Localization.liftOn_mk, map_div₀, hlift, hlift, map_mul]
      have h1 : hahnTheta i (1 : HahnSeries (Lex (Fin m → ℤ)) K) = 0 := by
        ext g
        by_cases hg : g = 0
        · subst hg
          dsimp only [hahnTheta, LinearMap.coe_mk, AddHom.coe_mk, hahnThetaFun]
          rw [ofLex_zero, Pi.zero_apply, Int.cast_zero, zero_mul, HahnSeries.coeff_zero]
        · simp [coeff_hahnTheta, HahnSeries.coeff_one, hg]
      have hinv : hahnTheta i (mvPolyToHahn Q)⁻¹ =
          -(hahnTheta i (mvPolyToHahn Q)) * ((mvPolyToHahn Q)⁻¹ * (mvPolyToHahn Q)⁻¹) := by
        have hmul := hahnTheta_mul i (mvPolyToHahn Q) (mvPolyToHahn Q)⁻¹
        rw [mul_inv_cancel₀ hQ_ne, h1] at hmul
        have heq : mvPolyToHahn Q * hahnTheta i (mvPolyToHahn Q)⁻¹ =
            -(hahnTheta i (mvPolyToHahn Q) * (mvPolyToHahn Q)⁻¹) :=
          eq_neg_of_add_eq_zero_left hmul.symm
        calc hahnTheta i (mvPolyToHahn Q)⁻¹
            = (mvPolyToHahn Q)⁻¹ * (mvPolyToHahn Q * hahnTheta i (mvPolyToHahn Q)⁻¹) := by
              rw [← mul_assoc, inv_mul_cancel₀ hQ_ne, one_mul]
          _ = (mvPolyToHahn Q)⁻¹ * (-(hahnTheta i (mvPolyToHahn Q) * (mvPolyToHahn Q)⁻¹)) := by
              rw [heq]
          _ = -(hahnTheta i (mvPolyToHahn Q)) * ((mvPolyToHahn Q)⁻¹ * (mvPolyToHahn Q)⁻¹) := by
              ring
      rw [hahnTheta_mul, hinv, hahnTheta_mvPolyToHahn, hahnTheta_mvPolyToHahn]
      simp only [map_sub, map_mul]
      field_simp [hQ_ne]; ring

private theorem hahnDiffOp_lift_eq {k : ℕ} {K : Type*} [Field K]
    (c : FractionRing (MvPolynomial (Fin (k + 2)) K)) :
    hahnDiffOp (IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := k + 2) (K := K)) c) =
      IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := k + 2) (K := K))
        (fRatTheta 1 c - fRatTheta 0 c) := by
  rw [hahnDiffOp, LinearMap.sub_apply, hahnTheta_lift_eq, hahnTheta_lift_eq, map_sub]

private theorem hahnDiffOp_mvPolyToHahn {k : ℕ} {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin (k + 2)) K) :
    hahnDiffOp (mvPolyToHahn P) =
      mvPolyToHahn (MvPolynomial.X 1 * MvPolynomial.pderiv 1 P -
        MvPolynomial.X 0 * MvPolynomial.pderiv 0 P) := by
  rw [hahnDiffOp, LinearMap.sub_apply, hahnTheta_mvPolyToHahn, hahnTheta_mvPolyToHahn, map_sub]

private theorem hahnTheta_mvPoly_pow {m : ℕ} {K : Type*} [CommRing K]
    (i : Fin m) (Q : MvPolynomial (Fin m) K) :
    ∀ n : ℕ, hahnTheta i (mvPolyToHahn Q ^ (n + 1)) =
      ((n + 1 : ℕ) : K) • (mvPolyToHahn Q ^ n * hahnTheta i (mvPolyToHahn Q))
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, hahnTheta_mul, hahnTheta_mvPoly_pow i Q n]
      simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      rw [pow_succ']; ring

private theorem mvPoly_coeff_add_apply {σ K : Type*} [CommRing K]
    (P Q : MvPolynomial σ K) (α : σ →₀ ℕ) : (P + Q).coeff α = P.coeff α + Q.coeff α := by
  simp

private noncomputable def slicePoly {k : ℕ} {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin (k + 2)) K) (s₀ : ℤ) : MvPolynomial (Fin (k + 2)) K :=
  ∑ α ∈ P.support.filter (fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀),
    MvPolynomial.monomial α (P.coeff α)

private theorem coeff_slicePoly {k : ℕ} {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin (k + 2)) K) (s₀ : ℤ) (α : Fin (k + 2) →₀ ℕ) :
    (slicePoly P s₀).coeff α = if (α 0 : ℤ) - (α 1 : ℤ) = s₀ then P.coeff α else 0 := by
  rw [slicePoly, MvPolynomial.coeff_sum]
  by_cases hmem : α ∈ P.support.filter (fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀)
  · rw [Finset.sum_eq_single α]
    · rw [Finset.mem_filter] at hmem; simp [hmem.2]
    · intro β _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · by_cases hs : (α 0 : ℤ) - (α 1 : ℤ) = s₀
      · have hns : α ∉ P.support := fun h => hmem (Finset.mem_filter.mpr ⟨h, hs⟩)
        simp [hs, MvPolynomial.notMem_support_iff.mp hns]
      · simp [hs]
    · intro β hβ
      have hne : β ≠ α := fun h => by subst h; exact hmem hβ
      simp [MvPolynomial.coeff_monomial, hne]

private theorem slicePoly_mem_diffSliceSubmodule {k M : ℕ} {K : Type*} [Field K]
    (P : MvPolynomial (Fin (k + 2)) K) (s₀ : ℤ) (hdeg : P.totalDegree ≤ M) :
    slicePoly P s₀ ∈ diffSliceSubmodule k M s₀ K := by
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [Finset.mem_filter] at hα
  have hle := le_trans (MvPolynomial.le_totalDegree hα.1) hdeg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
  have hmem : α ∈ diffSliceExps k M s₀ := Finset.mem_filter.mpr ⟨mem_degLEExps.mpr hle, hα.2⟩
  rw [show MvPolynomial.monomial α (P.coeff α) = P.coeff α • MvPolynomial.monomial α (1 : K) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hmem, rfl⟩)

private theorem polySlice_mul_eq_of_diag_supp {k : ℕ} {K : Type*} [CommRing K]
    (D : MvPolynomial (Fin (k + 2)) K) (s₀ : ℤ)
    (c : HahnSeries (Lex (Fin (k + 2) → ℤ)) K)
    (hc_diag : ∀ g : Lex (Fin (k + 2) → ℤ), c.coeff g ≠ 0 → ofLex g 0 = ofLex g 1) :
    ∀ g : Lex (Fin (k + 2) → ℤ), ofLex g 0 - ofLex g 1 = s₀ →
      (mvPolyToHahn D * c).coeff g =
        (mvPolyToHahn (∑ α ∈ D.support.filter (fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀),
          MvPolynomial.monomial α (D.coeff α)) * c).coeff g := by
  intro g hg
  let D_s := ∑ α ∈ D.support.filter (fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀),
    MvPolynomial.monomial α (D.coeff α)
  let D_r := ∑ α ∈ D.support.filter (fun α => (α 0 : ℤ) - (α 1 : ℤ) ≠ s₀),
    MvPolynomial.monomial α (D.coeff α)
  have hD_split : D = D_s + D_r := by
    conv_lhs => rw [MvPolynomial.as_sum D]
    rw [← Finset.sum_filter_add_sum_filter_not D.support
      (fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀)]
  conv_lhs => rw [hD_split]
  rw [map_add, add_mul, HahnSeries.coeff_add]
  have hr0 : (mvPolyToHahn D_r * c).coeff g = 0 := by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    have hdiff : ofLex p.2 0 = ofLex p.2 1 := hc_diag p.2 hp.2.1
    have hsum0 : ofLex p.1 0 + ofLex p.2 0 = ofLex g 0 := congrFun (congrArg ofLex hp.2.2) 0
    have hsum1 : ofLex p.1 1 + ofLex p.2 1 = ofLex g 1 := congrFun (congrArg ofLex hp.2.2) 1
    have hp1_diff : ofLex p.1 0 - ofLex p.1 1 = s₀ := by omega
    by_cases hnn : ∀ i : Fin (k + 2), 0 ≤ ofLex p.1 i
    · have hDr_0 : (mvPolyToHahn D_r).coeff p.1 = 0 := by
        change (mvpsToHahnFun (D_r : MvPowerSeries (Fin (k + 2)) K)).coeff p.1 = 0
        rw [mvpsToHahnFun_apply_pos _ hnn, MvPolynomial.coeff_coe]
        dsimp only [D_r]
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [Finset.mem_filter] at hα
        rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso; apply hα.2
          have h0 : (α 0 : ℤ) = ofLex p.1 0 := by
            have := congrArg (fun f : Fin (k + 2) →₀ ℕ => f 0) heq
            simp only [eqFunSymm_apply] at this
            rw [this]; exact Int.toNat_of_nonneg (hnn 0)
          have h1 : (α 1 : ℤ) = ofLex p.1 1 := by
            have := congrArg (fun f : Fin (k + 2) →₀ ℕ => f 1) heq
            simp only [eqFunSymm_apply] at this
            rw [this]; exact Int.toNat_of_nonneg (hnn 1)
          rw [h0, h1, hp1_diff]
        · rfl
      rw [hDr_0, zero_mul]
    · have hDr_0 : (mvPolyToHahn D_r).coeff p.1 = 0 :=
        mvpsToHahnFun_apply_neg (D_r : MvPowerSeries (Fin (k + 2)) K) hnn
      rw [hDr_0, zero_mul]
  rw [hr0, add_zero]

private theorem mvPoly_slice_eq_zero_of_diag_mul {k : ℕ} {K : Type*} [Field K]
    (D : MvPolynomial (Fin (k + 2)) K) (s₀ : ℤ)
    (c : HahnSeries (Lex (Fin (k + 2) → ℤ)) K)
    (hc_diag : ∀ g : Lex (Fin (k + 2) → ℤ), c.coeff g ≠ 0 → ofLex g 0 = ofLex g 1)
    (hDs_ne : ∑ α ∈ D.support.filter (fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀),
      MvPolynomial.monomial α (D.coeff α) ≠ 0)
    (hslice0 : ∀ g : Lex (Fin (k + 2) → ℤ), ofLex g 0 - ofLex g 1 = s₀ →
      (mvPolyToHahn D * c).coeff g = 0) :
    c = 0 := by
  let D_s := ∑ α ∈ D.support.filter (fun α => (α 0 : ℤ) - (α 1 : ℤ) = s₀),
    MvPolynomial.monomial α (D.coeff α)
  have hmul0 : mvPolyToHahn D_s * c = 0 := by
    ext g
    by_cases hg : ofLex g 0 - ofLex g 1 = s₀
    · rw [← polySlice_mul_eq_of_diag_supp D s₀ c hc_diag g hg]
      exact hslice0 g hg
    · rw [HahnSeries.coeff_zero, HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      have hdiff : ofLex p.2 0 = ofLex p.2 1 := hc_diag p.2 hp.2.1
      have hsum0 : ofLex p.1 0 + ofLex p.2 0 = ofLex g 0 := congrFun (congrArg ofLex hp.2.2) 0
      have hsum1 : ofLex p.1 1 + ofLex p.2 1 = ofLex g 1 := congrFun (congrArg ofLex hp.2.2) 1
      exfalso; apply hg
      by_cases hnn : ∀ i : Fin (k + 2), 0 ≤ ofLex p.1 i
      · have hne : (mvPolyToHahn D_s).coeff p.1 ≠ 0 := hp.1
        change (mvpsToHahnFun (D_s : MvPowerSeries (Fin (k + 2)) K)).coeff p.1 ≠ 0 at hne
        rw [mvpsToHahnFun_apply_pos _ hnn, MvPolynomial.coeff_coe] at hne
        dsimp only [D_s] at hne
        rw [MvPolynomial.coeff_sum] at hne
        obtain ⟨α, hα, hαne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [MvPolynomial.coeff_monomial] at hαne
        split_ifs at hαne with heq
        · rw [Finset.mem_filter] at hα
          have h0 : (α 0 : ℤ) = ofLex p.1 0 := by
            have := congrArg (fun f : Fin (k + 2) →₀ ℕ => f 0) heq
            simp only [eqFunSymm_apply] at this; rw [this]; exact Int.toNat_of_nonneg (hnn 0)
          have h1 : (α 1 : ℤ) = ofLex p.1 1 := by
            have := congrArg (fun f : Fin (k + 2) →₀ ℕ => f 1) heq
            simp only [eqFunSymm_apply] at this; rw [this]; exact Int.toNat_of_nonneg (hnn 1)
          rw [← h0] at hsum0
          rw [← h1] at hsum1
          omega
        · exact absurd rfl hαne
      · have h0 : (mvPolyToHahn D_s).coeff p.1 = 0 :=
          mvpsToHahnFun_apply_neg (D_s : MvPowerSeries (Fin (k + 2)) K) hnn
        exact absurd h0 hp.1
  exact (mul_eq_zero.mp hmul0).resolve_left fun h =>
    hDs_ne (mvPolyToHahn_injective (h.trans (map_zero _).symm))

private theorem fRat_clear_denom {m : ℕ} {K : Type*} [Field K]
    (r : FractionRing (MvPolynomial (Fin m) K)) :
    ∃ (N D : MvPolynomial (Fin m) K), D ≠ 0 ∧
      IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r *
        mvPolyToHahn D = mvPolyToHahn N := by
  induction r using Localization.induction_on with
  | H x =>
      rcases x with ⟨P, ⟨Q, hQ⟩⟩
      have hQ0 : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ
      refine ⟨P, Q, hQ0, ?_⟩
      rw [Localization.mk_eq_mk', IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
      have hQ_ne : mvPolyToHahn Q ≠ 0 := fun h =>
        hQ0 (mvPolyToHahn_injective (h.trans (map_zero _).symm))
      simp [div_eq_mul_inv, hQ_ne]

private noncomputable def polySpanW {m R' : ℕ} {K : Type*} [Field K]
    (bVec : Fin R' → HahnSeries (Lex (Fin m → ℤ)) K) (M : ℕ) :
    Submodule K (HahnSeries (Lex (Fin m → ℤ)) K) :=
  Submodule.span K { x | ∃ (j : Fin R') (A : polyDegLE m M K), x = mvPolyToHahn A.1 * bVec j }

private noncomputable def polySpanIso {m R' : ℕ} {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin m) K)) (HahnSeries (Lex (Fin m → ℤ)) K)]
    (hsmul : ∀ (r : FractionRing (MvPolynomial (Fin m) K))
      (x : HahnSeries (Lex (Fin m → ℤ)) K),
      r • x = IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r * x)
    (bVec : Fin R' → HahnSeries (Lex (Fin m → ℤ)) K)
    (hb_li : LinearIndependent (FractionRing (MvPolynomial (Fin m) K)) bVec)
    (M : ℕ) :
    (Fin R' → polyDegLE m M K) ≃ₗ[K] polySpanW bVec M := by
  let f : (Fin R' → polyDegLE m M K) →ₗ[K] polySpanW bVec M :=
    { toFun := fun A =>
        ⟨∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j,
          Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, A j, rfl⟩⟩
      map_add' := fun A₁ A₂ => by
        apply Subtype.ext; simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        apply Subtype.ext
        simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc] }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro A hA
    have hsumH : (∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j) = 0 := congrArg Subtype.val hA
    have hsumV : ∑ j : Fin R',
        algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (A j).1 •
          bVec j = 0 := by
      rw [← hsumH]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsmul, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
    have hli := Fintype.linearIndependent_iff.mp hb_li _ hsumV
    funext j
    exact Subtype.ext (show (A j).1 = (0 : polyDegLE m M K).1 from
      IsFractionRing.injective (MvPolynomial (Fin m) K)
        (FractionRing (MvPolynomial (Fin m) K)) ((hli j).trans (map_zero _).symm))
  · rintro ⟨x, hx⟩
    change x ∈ polySpanW bVec M at hx
    refine Submodule.span_induction ?_ ⟨0, Subtype.ext (by simp [f])⟩
      (fun u v _ _ ⟨Au, hu⟩ ⟨Av, hv⟩ => ⟨Au + Av, (map_add f Au Av).trans (by
        apply Subtype.ext; simp [hu, hv])⟩)
      (fun c u _ ⟨Au, hu⟩ => ⟨c • Au, (map_smul f c Au).trans (by
        apply Subtype.ext; simp [hu])⟩) hx
    rintro _ ⟨j, A, rfl⟩
    refine ⟨fun j' => if j' = j then A else 0, Subtype.ext ?_⟩
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h

private theorem polySpan_finrank {m R' : ℕ} {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin m) K)) (HahnSeries (Lex (Fin m → ℤ)) K)]
    (hsmul : ∀ (r : FractionRing (MvPolynomial (Fin m) K))
      (x : HahnSeries (Lex (Fin m → ℤ)) K),
      r • x = IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r * x)
    (bVec : Fin R' → HahnSeries (Lex (Fin m → ℤ)) K)
    (hb_li : LinearIndependent (FractionRing (MvPolynomial (Fin m) K)) bVec) (M : ℕ) :
    Module.Finite K (polySpanW bVec M) ∧
      Module.finrank K (polySpanW bVec M) = R' * Nat.choose (M + m) m := by
  have iso := polySpanIso hsmul bVec hb_li M
  have : Module.Finite K (polyDegLE m M K) := Module.Finite.of_basis (polyDegLEBasis m M K)
  refine ⟨Module.Finite.equiv iso, ?_⟩
  rw [← iso.finrank_eq, Module.finrank_pi_fintype, finrank_polyDegLE, Finset.sum_const,
    Finset.card_fin, smul_eq_mul]

private theorem polySpan_mono {m R' : ℕ} {K : Type*} [Field K]
    (bVec : Fin R' → HahnSeries (Lex (Fin m → ℤ)) K) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    polySpanW bVec M₁ ≤ polySpanW bVec M₂ := by
  intro x hx
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ => Submodule.add_mem _)
    (fun c _ _ hc => Submodule.smul_mem (polySpanW bVec M₂) c hc) hx
  rintro _ ⟨j, A, rfl⟩
  exact Submodule.subset_span ⟨j, ⟨A.1, le_trans A.2 hM⟩, rfl⟩

private theorem polySpan_mul_poly {m R' : ℕ} {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin m) K)) (HahnSeries (Lex (Fin m → ℤ)) K)]
    (hsmul : ∀ (r : FractionRing (MvPolynomial (Fin m) K))
      (x : HahnSeries (Lex (Fin m → ℤ)) K),
      r • x = IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r * x)
    (bVec : Fin R' → HahnSeries (Lex (Fin m → ℤ)) K)
    (hb_li : LinearIndependent (FractionRing (MvPolynomial (Fin m) K)) bVec)
    (M D : ℕ) (P : polyDegLE m D K) (w : polySpanW bVec M) :
    mvPolyToHahn P.1 * w.1 ∈ polySpanW bVec (M + D) := by
  obtain ⟨A, hA⟩ := (polySpanIso hsmul bVec hb_li M).surjective w
  have hw_eq : w.1 = ∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j := by
    have h := congrArg (fun x : polySpanW bVec M => x.1) hA.symm
    change w.1 = ∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j at h
    exact h
  rw [hw_eq, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hdeg : (P.1 * (A j).1).totalDegree ≤ M + D :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by
      have hP := P.2; have hAj := (A j).2; change P.1.totalDegree ≤ D at hP
      change (A j).1.totalDegree ≤ M at hAj; omega)
  rw [← mul_assoc, ← map_mul]
  exact Submodule.subset_span ⟨j, ⟨P.1 * (A j).1, hdeg⟩, rfl⟩

private theorem dvd_finProd2 {α β R : Type*} [CommMonoid R] [Fintype α] [Fintype β]
    (f : α → β → R) (a : α) (b : β) : f a b ∣ ∏ x : α, ∏ y : β, f x y :=
  dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))

private theorem dvd_finProd3 {α β γ R : Type*} [CommMonoid R] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → R) (a : α) (b : β) (c : γ) :
    f a b c ∣ ∏ x : α, ∏ y : β, ∏ z : γ, f x y z :=
  dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))
    (dvd_finProd2 (fun x y => ∏ z : γ, f x y z) a b)

private theorem mul_eq_poly_of_dvd {m : ℕ} {K : Type*} [Field K]
    {N D Q : MvPolynomial (Fin m) K} {r : FractionRing (MvPolynomial (Fin m) K)}
    (hdvd : D ∣ Q)
    (heq : IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r *
      mvPolyToHahn D = mvPolyToHahn N) :
    ∃ C : MvPolynomial (Fin m) K,
      mvPolyToHahn Q * IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r =
        mvPolyToHahn C := by
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨N * R, ?_⟩
  rw [hR, map_mul, mul_assoc, mul_comm (mvPolyToHahn R), ← mul_assoc,
    mul_comm (mvPolyToHahn D), heq, ← map_mul]

private theorem polySpan_hahnTheta_mul {m R' : ℕ} {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin m) K)) (HahnSeries (Lex (Fin m → ℤ)) K)]
    (hsmul : ∀ (r : FractionRing (MvPolynomial (Fin m) K))
      (x : HahnSeries (Lex (Fin m → ℤ)) K),
      r • x = IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r * x)
    (bVec : Fin R' → HahnSeries (Lex (Fin m → ℤ)) K)
    (hb_li : LinearIndependent (FractionRing (MvPolynomial (Fin m) K)) bVec)
    (Q_all : MvPolynomial (Fin m) K) (d : ℕ) (hd_Q : Q_all.totalDegree ≤ d)
    (i : Fin m) (CS_i : Fin R' → Fin R' → MvPolynomial (Fin m) K)
    (hd_CS : ∀ j l : Fin R', (CS_i j l).totalDegree ≤ d)
    (hQS_eq : ∀ j : Fin R', mvPolyToHahn Q_all * hahnTheta i (bVec j) =
      ∑ l : Fin R', mvPolyToHahn (CS_i j l) * bVec l)
    (M : ℕ) (w : polySpanW bVec M) :
    mvPolyToHahn Q_all * hahnTheta i w.1 ∈ polySpanW bVec (M + d) := by
  obtain ⟨A, hA⟩ := (polySpanIso hsmul bVec hb_li M).surjective w
  have hw_eq : w.1 = ∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j := by
    have h := congrArg (fun x : polySpanW bVec M => x.1) hA.symm
    change w.1 = ∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j at h
    exact h
  rw [hw_eq, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [hahnTheta_mul, mul_add]
  refine Submodule.add_mem _ ?_ ?_
  · rw [mul_comm (mvPolyToHahn (A j).1), ← mul_assoc, hQS_eq j, Finset.sum_mul]
    refine Submodule.sum_mem _ fun l _ => ?_
    have hdeg : (CS_i j l * (A j).1).totalDegree ≤ M + d :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by
        have h1 := (A j).2; change (A j).1.totalDegree ≤ M at h1
        have h2 := hd_CS j l; omega)
    rw [mul_comm _ (mvPolyToHahn (A j).1), ← mul_assoc, mul_comm (mvPolyToHahn (A j).1), ← map_mul]
    exact Submodule.subset_span ⟨l, ⟨_, hdeg⟩, rfl⟩
  · rw [hahnTheta_mvPolyToHahn, ← mul_assoc, ← map_mul]
    have hdeg : (Q_all * (MvPolynomial.X i * MvPolynomial.pderiv i (A j).1)).totalDegree ≤ M + d :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by
        have h1 := le_trans (mvPoly_x_mul_pderiv_totalDegree_le i (A j).1) (A j).2
        omega)
    exact Submodule.subset_span ⟨j, ⟨_, hdeg⟩, rfl⟩

private theorem diagPair_diffKer_finrank_le {k R' : ℕ} {K : Type*} [Field K] [CharZero K]
    [Algebra (FractionRing (MvPolynomial (Fin (k + 2)) K))
      (HahnSeries (Lex (Fin (k + 2) → ℤ)) K)]
    (hsmul : ∀ (r : FractionRing (MvPolynomial (Fin (k + 2)) K))
      (x : HahnSeries (Lex (Fin (k + 2) → ℤ)) K),
      r • x = IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := k + 2) (K := K)) r * x)
    (bVec : Fin R' → HahnSeries (Lex (Fin (k + 2) → ℤ)) K)
    (hb_li : LinearIndependent (FractionRing (MvPolynomial (Fin (k + 2)) K)) bVec)
    (Q_all : MvPolynomial (Fin (k + 2)) K) (hQ_ne : Q_all ≠ 0)
    (d : ℕ) (hd_Q : Q_all.totalDegree ≤ d)
    (CS : Fin (k + 2) → Fin R' → Fin R' → MvPolynomial (Fin (k + 2)) K)
    (hd_CS : ∀ i j l, (CS i j l).totalDegree ≤ d)
    (hQS_eq : ∀ i j, mvPolyToHahn Q_all * hahnTheta i (bVec j) =
      ∑ l : Fin R', mvPolyToHahn (CS i j l) * bVec l)
    (V : Submodule (FractionRing (MvPolynomial (Fin (k + 2)) K))
      (HahnSeries (Lex (Fin (k + 2) → ℤ)) K))
    (hb_mem : ∀ j : Fin R', bVec j ∈ V)
    (r : ℕ) (u_basis : Module.Basis (Fin R') (FractionRing (MvPolynomial (Fin (k + 2)) K)) V)
    (hr_le : r ≤ R')
    (hu_diff : ∀ l : Fin R', l.val < r → hahnDiffOp (u_basis l).1 = 0)
    (hu_span : ∀ v : V, hahnDiffOp v.1 = 0 →
      ∃ c : Fin R' → FractionRing (MvPolynomial (Fin (k + 2)) K),
        (∀ l, r ≤ l.val → c l = 0) ∧ v = ∑ l, c l • u_basis l)
    (D₀ : MvPolynomial (Fin (k + 2)) K) (hD₀_ne : D₀ ≠ 0)
    (N_mat : Fin R' → Fin R' → MvPolynomial (Fin (k + 2)) K) (d₀ : ℕ)
    (hd₀_le : ∀ j l, (N_mat j l).totalDegree ≤ d₀)
    (hD₀b_eq : ∀ j : Fin R', mvPolyToHahn D₀ * bVec j =
      ∑ l : Fin R', mvPolyToHahn (N_mat j l) * (u_basis l).1)
    (B M₁ M₂ : ℕ) (hB_pos : 0 < B) (hM_eq : M₂ = M₁ + d) :
    ∃ L_U : polySpanW bVec M₁ →ₗ[K] polySpanW bVec M₂,
      (∀ w : polySpanW bVec M₁, (L_U w).1 =
        mvPolyToHahn Q_all ^ (B + 1) * hahnDiffOp (w.1 * (mvPolyToHahn Q_all ^ B)⁻¹)) ∧
      Module.finrank K (LinearMap.ker L_U) ≤
        R' * Nat.choose (M₁ + d₀ + (k + 1)) (k + 1) := by
  classical
  let m := k + 2
  let H := HahnSeries (Lex (Fin m → ℤ)) K
  let F_rat := FractionRing (MvPolynomial (Fin m) K)
  let φ : F_rat →ₐ[K] H := IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K))
  have hφ_map : ∀ P : MvPolynomial (Fin m) K,
      φ (algebraMap (MvPolynomial (Fin m) K) F_rat P) = mvPolyToHahn P := fun P => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  have hQ_hahn_ne : mvPolyToHahn Q_all ≠ 0 := fun h =>
    hQ_ne (mvPolyToHahn_injective (h.trans (map_zero _).symm))
  have hstep : ∀ i : Fin m, ∀ w : polySpanW bVec M₁,
      mvPolyToHahn Q_all * hahnTheta i w.1 ∈ polySpanW bVec M₂ := fun i w => by
    rw [hM_eq]
    exact polySpan_hahnTheta_mul hsmul bVec hb_li Q_all d hd_Q i (CS i) (hd_CS i) (hQS_eq i) M₁ w
  let L_U : polySpanW bVec M₁ →ₗ[K] polySpanW bVec M₂ :=
    { toFun := fun w =>
        ⟨mvPolyToHahn Q_all * hahnDiffOp w.1 -
            (B : K) • (hahnDiffOp (mvPolyToHahn Q_all) * w.1), by
          refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
          · rw [hahnDiffOp, LinearMap.sub_apply, mul_sub]
            exact Submodule.sub_mem _ (hstep 1 w) (hstep 0 w)
          · rw [hahnDiffOp_mvPolyToHahn]
            have hdegDQ : (MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q_all -
                MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q_all).totalDegree ≤ d :=
              le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
                (le_trans (mvPoly_x_mul_pderiv_totalDegree_le 1 Q_all) hd_Q)
                (le_trans (mvPoly_x_mul_pderiv_totalDegree_le 0 Q_all) hd_Q))
            rw [hM_eq]
            exact polySpan_mul_poly hsmul bVec hb_li M₁ d ⟨_, hdegDQ⟩ w⟩
      map_add' := fun w₁ w₂ => by apply Subtype.ext; simp [mul_add, smul_add]; ring
      map_smul' := fun c w => by
        apply Subtype.ext
        change mvPolyToHahn Q_all * hahnDiffOp (c • w.1) -
            (B : K) • (hahnDiffOp (mvPolyToHahn Q_all) * (c • w.1)) =
          c • (mvPolyToHahn Q_all * hahnDiffOp w.1 -
            (B : K) • (hahnDiffOp (mvPolyToHahn Q_all) * w.1))
        rw [LinearMap.map_smul]
        simp only [Algebra.smul_def, map_natCast]
        ring }
  have hLU_id : ∀ w : polySpanW bVec M₁,
      (L_U w).1 = mvPolyToHahn Q_all ^ (B + 1) *
        hahnDiffOp (w.1 * (mvPolyToHahn Q_all ^ B)⁻¹) := by
    intro w
    change mvPolyToHahn Q_all * hahnDiffOp w.1 -
        (B : K) • (hahnDiffOp (mvPolyToHahn Q_all) * w.1) = _
    have hQB_ne : mvPolyToHahn Q_all ^ B ≠ 0 := pow_ne_zero B hQ_hahn_ne
    have hBm : B = (B - 1) + 1 := by omega
    have hpow2 : mvPolyToHahn Q_all * mvPolyToHahn Q_all ^ (B - 1) =
        mvPolyToHahn Q_all ^ B := by conv_rhs => rw [hBm, pow_succ']
    rw [hahnDiffOp_mul, hahnDiffOp_inv hQB_ne, hahnDiffOp_pow, mul_add, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm]
    have ht1 : mvPolyToHahn Q_all ^ (B + 1) * (hahnDiffOp w.1 * (mvPolyToHahn Q_all ^ B)⁻¹) =
        mvPolyToHahn Q_all * hahnDiffOp w.1 := by
      calc _ = (mvPolyToHahn Q_all ^ B * (mvPolyToHahn Q_all ^ B)⁻¹) *
            (mvPolyToHahn Q_all * hahnDiffOp w.1) := by rw [pow_succ _ B]; ring
        _ = mvPolyToHahn Q_all * hahnDiffOp w.1 := by rw [mul_inv_cancel₀ hQB_ne, one_mul]
    have ht2 : mvPolyToHahn Q_all ^ (B + 1) *
        ((w.1 * ((mvPolyToHahn Q_all ^ (B - 1) * hahnDiffOp (mvPolyToHahn Q_all)) *
          ((mvPolyToHahn Q_all ^ B)⁻¹ * (mvPolyToHahn Q_all ^ B)⁻¹)))) =
        hahnDiffOp (mvPolyToHahn Q_all) * w.1 := by
      calc _ = (mvPolyToHahn Q_all ^ B * (mvPolyToHahn Q_all ^ B)⁻¹) *
            ((mvPolyToHahn Q_all * mvPolyToHahn Q_all ^ (B - 1)) * (mvPolyToHahn Q_all ^ B)⁻¹) *
            (hahnDiffOp (mvPolyToHahn Q_all) * w.1) := by rw [pow_succ _ B]; ring
        _ = _ := by rw [hpow2, mul_inv_cancel₀ hQB_ne, one_mul, one_mul]
    rw [ht1, mul_neg, mul_smul_comm, ht2]; ring
  refine ⟨L_U, hLU_id, ?_⟩
  let detStar : MvPolynomial (Fin m) K := D₀ * Q_all ^ B
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hD₀_ne (pow_ne_zero B hQ_ne))
  let s₀ : ℤ := (α₀ 0 : ℤ) - (α₀ 1 : ℤ)
  have hDs_ne : slicePoly detStar s₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin m) K => p.coeff α₀) h0
    have hz : (0 : MvPolynomial (Fin m) K).coeff α₀ = 0 := by simp
    rw [coeff_slicePoly, hz] at hc
    split_ifs at hc with hcond
    · exact MvPolynomial.mem_support_iff.mp hα₀ hc
    · exact absurd rfl hcond
  have : Module.Finite K (diffSliceSubmodule k (M₁ + d₀) s₀ K) :=
    (diffSliceSubmodule_finrank k (M₁ + d₀) s₀ K).1
  have hS_finrank : Module.finrank K (diffSliceSubmodule k (M₁ + d₀) s₀ K) ≤
      Nat.choose (M₁ + d₀ + (k + 1)) (k + 1) :=
    (diffSliceSubmodule_finrank k (M₁ + d₀) s₀ K).2
  let projKer : LinearMap.ker L_U →ₗ[K] (Fin r → diffSliceSubmodule k (M₁ + d₀) s₀ K) :=
    { toFun := fun w l =>
        let A := (polySpanIso hsmul bVec hb_li M₁).symm w.1
        let l' : Fin R' := ⟨l.1, lt_of_lt_of_le l.isLt hr_le⟩
        let P_l := ∑ j : Fin R', (A j).1 * N_mat j l'
        ⟨slicePoly P_l s₀, slicePoly_mem_diffSliceSubmodule P_l s₀ (MvPolynomial.totalDegree_finsetSum_le
          fun j _ => le_trans (MvPolynomial.totalDegree_mul _ _) (by
            have h1 := (A j).2; change (A j).1.totalDegree ≤ M₁ at h1
            have h2 := hd₀_le j l'; omega))⟩
      map_add' := fun w₁ w₂ => by
        ext l α
        simp only [LinearEquiv.map_add, Pi.add_apply, Submodule.coe_add, coeff_slicePoly,
          mvPoly_coeff_add_apply]
        split_ifs with hs
        · simp [add_mul, Finset.sum_add_distrib]
        · simp
      map_smul' := fun c w => by
        ext l α
        simp only [LinearEquiv.map_smul, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply,
          coeff_slicePoly, MvPolynomial.coeff_smul, smul_eq_mul]
        split_ifs with hs
        · simp [Finset.mul_sum]
        · simp }
  have hproj_inj : Function.Injective projKer := by
    rw [injective_iff_map_eq_zero]
    intro w hw_zero
    let A := (polySpanIso hsmul bVec hb_li M₁).symm w.1
    have hw_sum : w.1.1 = ∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j := by
      have h := congrArg (fun x : polySpanW bVec M₁ => x.1)
        ((polySpanIso hsmul bVec hb_li M₁).apply_symm_apply w.1)
      change (∑ j : Fin R', mvPolyToHahn (A j).1 * bVec j) = w.1.1 at h
      exact h.symm
    let u_H : H := w.1.1 * (mvPolyToHahn Q_all ^ B)⁻¹
    have hu_mem : u_H ∈ V := by
      dsimp only [u_H]; rw [hw_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      have heq : mvPolyToHahn (A j).1 * bVec j * (mvPolyToHahn Q_all ^ B)⁻¹ =
          (algebraMap (MvPolynomial (Fin m) K) F_rat (A j).1 /
            algebraMap (MvPolynomial (Fin m) K) F_rat (Q_all ^ B)) • bVec j := by
        rw [hsmul, IsFractionRing.liftAlgHom_apply, map_div₀, IsFractionRing.lift_algebraMap,
          IsFractionRing.lift_algebraMap, map_pow, div_eq_mul_inv]
        change mvPolyToHahn (A j).1 * bVec j * (mvPolyToHahn Q_all ^ B)⁻¹ =
          mvPolyToHahn (A j).1 * (mvPolyToHahn Q_all ^ B)⁻¹ * bVec j
        exact mul_right_comm _ _ _
      rw [heq]; exact Submodule.smul_mem V _ (hb_mem j)
    have hu_diff0 : hahnDiffOp u_H = 0 := by
      have hL0 : (L_U w.1).1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp w.2)
      rw [hLU_id w.1] at hL0
      exact (mul_eq_zero.mp hL0).resolve_left (pow_ne_zero (B + 1) hQ_hahn_ne)
    obtain ⟨c_l, hc_l_supp, hc_l⟩ := hu_span ⟨u_H, hu_mem⟩ hu_diff0
    have hc_diag : ∀ l : Fin R', ∀ g : Lex (Fin m → ℤ),
        (φ (c_l l)).coeff g ≠ 0 → ofLex g 0 = ofLex g 1 := by
      intro l g hg
      have huc : u_H = ∑ l' : Fin R', φ (c_l l') * (u_basis l').1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, hsmul] using congrArg Subtype.val hc_l
      have hsum_d : hahnDiffOp (∑ l' : Fin R', φ (c_l l') * (u_basis l').1) = 0 := by
        rw [← huc]; exact hu_diff0
      have hexpand : hahnDiffOp (∑ l' : Fin R', φ (c_l l') * (u_basis l').1) =
          ∑ l' : Fin R', hahnDiffOp (φ (c_l l')) * (u_basis l').1 := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        by_cases hl' : l'.val < r
        · rw [hahnDiffOp_mul, hu_diff l' hl', mul_zero, zero_add]
        · rw [hc_l_supp l' (by omega), map_zero, zero_mul, map_zero, zero_mul]
      rw [hexpand] at hsum_d
      have hsum_d' : ∑ l' : Fin R',
          IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := k + 2) (K := K))
            (fRatTheta 1 (c_l l') - fRatTheta 0 (c_l l')) * (u_basis l').1 = 0 := by
        rw [← hsum_d]
        exact Finset.sum_congr rfl fun l' _ =>
          congrArg (· * (u_basis l').1) (hahnDiffOp_lift_eq (c_l l')).symm
      have hsumV : ∑ l' : Fin R', (fRatTheta 1 (c_l l') - fRatTheta 0 (c_l l')) • u_basis l' = 0 := by
        apply Subtype.ext
        simpa only [Submodule.coe_sum, Submodule.coe_smul, hsmul, ZeroMemClass.coe_zero] using hsum_d'
      have hli := Fintype.linearIndependent_iff.mp u_basis.linearIndependent
        (fun l' => fRatTheta 1 (c_l l') - fRatTheta 0 (c_l l')) hsumV
      have h0 : hahnDiffOp (φ (c_l l)) = 0 := by rw [hahnDiffOp_lift_eq, hli l, map_zero]
      have hg0 := congrArg (fun u : H => u.coeff g) h0
      simp only [hahnDiffOp, LinearMap.sub_apply, HahnSeries.coeff_sub, coeff_hahnTheta,
        HahnSeries.coeff_zero, sub_eq_zero] at hg0
      have h10 : ((ofLex g 1 - ofLex g 0 : ℤ) : K) * (φ (c_l l)).coeff g = 0 := by
        push_cast; rw [sub_mul]; exact sub_eq_zero.mpr hg0
      have hz0 : ofLex g 1 - ofLex g 0 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right hg)
      omega
    have hc_all_zero : ∀ l : Fin R', c_l l = 0 := by
      intro l
      by_cases hl : l.val < r
      · have hcomp : mvPolyToHahn detStar * φ (c_l l) =
            mvPolyToHahn (∑ j : Fin R', (A j).1 * N_mat j l) := by
          have hu1 : (mvPolyToHahn D₀ * mvPolyToHahn Q_all ^ B) * u_H =
              ∑ j : Fin R', mvPolyToHahn (A j).1 * (mvPolyToHahn D₀ * bVec j) := by
            dsimp only [u_H]; rw [hw_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            calc (mvPolyToHahn D₀ * mvPolyToHahn Q_all ^ B) *
                    ((mvPolyToHahn (A j).1 * bVec j) * (mvPolyToHahn Q_all ^ B)⁻¹)
                = (mvPolyToHahn Q_all ^ B * (mvPolyToHahn Q_all ^ B)⁻¹) *
                    (mvPolyToHahn (A j).1 * (mvPolyToHahn D₀ * bVec j)) := by ring
              _ = mvPolyToHahn (A j).1 * (mvPolyToHahn D₀ * bVec j) := by
                  rw [mul_inv_cancel₀ (pow_ne_zero B hQ_hahn_ne), one_mul]
          have hu2 : (mvPolyToHahn D₀ * mvPolyToHahn Q_all ^ B) * u_H =
              ∑ j : Fin R', ∑ t : Fin R', mvPolyToHahn ((A j).1 * N_mat j t) * (u_basis t).1 := by
            rw [hu1]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [hD₀b_eq j, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by rw [map_mul, mul_assoc]
          have hu3 : (mvPolyToHahn D₀ * mvPolyToHahn Q_all ^ B) * u_H =
              ∑ t : Fin R', (mvPolyToHahn (D₀ * Q_all ^ B) * φ (c_l t)) * (u_basis t).1 := by
            have huc : u_H = ∑ t : Fin R', φ (c_l t) * (u_basis t).1 := by
              simpa only [Submodule.coe_sum, Submodule.coe_smul, hsmul] using
                congrArg Subtype.val hc_l
            rw [huc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by rw [map_mul, map_pow]; ring
          have heqV : ∑ t : Fin R',
              (algebraMap (MvPolynomial (Fin m) K) F_rat (D₀ * Q_all ^ B) * c_l t -
                algebraMap (MvPolynomial (Fin m) K) F_rat
                  (∑ j : Fin R', (A j).1 * N_mat j t)) • u_basis t = 0 := by
            apply Subtype.ext
            simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, hsmul,
              map_sub]
            have hleft : (∑ t : Fin R', φ (algebraMap (MvPolynomial (Fin m) K) F_rat
                  (D₀ * Q_all ^ B) * c_l t) * (u_basis t).1) =
                (mvPolyToHahn D₀ * mvPolyToHahn Q_all ^ B) * u_H := by
              rw [hu3]; refine Finset.sum_congr rfl fun t _ => ?_
              rw [map_mul, hφ_map]
            have hright : (∑ t : Fin R', φ (algebraMap (MvPolynomial (Fin m) K) F_rat
                  (∑ j : Fin R', (A j).1 * N_mat j t)) * (u_basis t).1) =
                (mvPolyToHahn D₀ * mvPolyToHahn Q_all ^ B) * u_H := by
              rw [hu2, Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [hφ_map, map_sum]
              exact Finset.sum_mul _ _ _
            dsimp only [φ, m] at hleft hright ⊢
            calc ∑ t : Fin R',
                  (IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := k + 2) (K := K))
                      (algebraMap (MvPolynomial (Fin (k + 2)) K) F_rat (D₀ * Q_all ^ B) * c_l t) -
                    IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := k + 2) (K := K))
                      (algebraMap (MvPolynomial (Fin (k + 2)) K) F_rat
                        (∑ j : Fin R', (A j).1 * N_mat j t))) * (u_basis t).1
                = (∑ t : Fin R', IsFractionRing.liftAlgHom
                      (mvPolyToHahn_injective (m := k + 2) (K := K))
                      (algebraMap _ F_rat (D₀ * Q_all ^ B) * c_l t) * (u_basis t).1) -
                    ∑ t : Fin R', IsFractionRing.liftAlgHom
                      (mvPolyToHahn_injective (m := k + 2) (K := K))
                      (algebraMap _ F_rat (∑ j : Fin R', (A j).1 * N_mat j t)) *
                        (u_basis t).1 := by
                  simp_rw [sub_mul, Finset.sum_sub_distrib]
              _ = 0 := by rw [hleft, hright, sub_self]
          have hcoeff0 := Fintype.linearIndependent_iff.mp u_basis.linearIndependent _ heqV l
          have hc' := congrArg φ (sub_eq_zero.mp hcoeff0)
          rw [map_mul, hφ_map, hφ_map] at hc'
          exact hc'
        have hslice0 : ∀ g : Lex (Fin m → ℤ), ofLex g 0 - ofLex g 1 = s₀ →
            (mvPolyToHahn detStar * φ (c_l l)).coeff g = 0 := by
          intro g hg; rw [hcomp]
          have hpoly0 : (projKer w ⟨l.val, hl⟩).1 = 0 :=
            congrArg Subtype.val (congrArg (fun p => p ⟨l.val, hl⟩) hw_zero)
          by_cases hnn : ∀ i : Fin m, 0 ≤ ofLex g i
          · change (mvpsToHahnFun ((∑ j : Fin R', (A j).1 * N_mat j l :
              MvPolynomial (Fin m) K) : MvPowerSeries (Fin m) K)).coeff g = 0
            rw [mvpsToHahnFun_apply_pos _ hnn, MvPolynomial.coeff_coe]
            let α := Finsupp.equivFunOnFinite.symm fun i => (ofLex g i).toNat
            have hcα := congrArg (fun p : MvPolynomial (Fin m) K => p.coeff α) hpoly0
            have hsα : (α 0 : ℤ) - (α 1 : ℤ) = s₀ := by
              simp only [α, eqFunSymm_apply, Int.toNat_of_nonneg (hnn 0),
                Int.toNat_of_nonneg (hnn 1), hg]
            have hz : (0 : MvPolynomial (Fin m) K).coeff α = 0 := by simp
            dsimp only [projKer] at hcα
            have hl_eq : (⟨(⟨l.val, hl⟩ : Fin r).val, lt_of_lt_of_le hl hr_le⟩ : Fin R') = l :=
              Fin.ext rfl
            rw [LinearMap.coe_mk, AddHom.coe_mk, coeff_slicePoly, hz, hl_eq] at hcα
            split_ifs at hcα with hcond
            · exact hcα
            · exact absurd hsα hcond
          · exact mvpsToHahnFun_apply_neg _ hnn
        exact φ.injective ((mvPoly_slice_eq_zero_of_diag_mul detStar s₀ (φ (c_l l)) (hc_diag l)
          hDs_ne hslice0).trans (map_zero _).symm)
      · exact hc_l_supp l (by omega)
    have hu_zero : u_H = 0 := by
      have huc : u_H = ∑ l' : Fin R', φ (c_l l') * (u_basis l').1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, hsmul] using
          congrArg Subtype.val hc_l
      rw [huc]; exact Finset.sum_eq_zero fun l' _ => by rw [hc_all_zero l', map_zero, zero_mul]
    have hw1_zero : w.1.1 = 0 := by
      calc w.1.1 = u_H * mvPolyToHahn Q_all ^ B := by
            dsimp only [u_H]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero B hQ_hahn_ne), mul_one]
        _ = 0 := by rw [hu_zero, zero_mul]
    exact Subtype.ext (Subtype.ext hw1_zero)
  have hfin_ker := LinearMap.finrank_le_finrank_of_injective hproj_inj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hfin_ker
  exact le_trans hfin_ker (Nat.mul_le_mul hr_le hS_finrank)

private theorem maxDiffKerBasis {k : ℕ} {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin (k + 2)) K)) (HahnSeries (Lex (Fin (k + 2) → ℤ)) K)]
    (V : Submodule (FractionRing (MvPolynomial (Fin (k + 2)) K))
      (HahnSeries (Lex (Fin (k + 2) → ℤ)) K))
    [Module.Finite (FractionRing (MvPolynomial (Fin (k + 2)) K)) V] :
    ∃ (r : ℕ) (u_fin : Fin (Module.finrank (FractionRing (MvPolynomial (Fin (k + 2)) K)) V) → V),
      r ≤ Module.finrank (FractionRing (MvPolynomial (Fin (k + 2)) K)) V ∧
      LinearIndependent (FractionRing (MvPolynomial (Fin (k + 2)) K)) u_fin ∧
      (∀ l : Fin (Module.finrank (FractionRing (MvPolynomial (Fin (k + 2)) K)) V),
        l.val < r → hahnDiffOp (u_fin l).1 = 0) ∧
      ∀ v : V, hahnDiffOp v.1 = 0 →
        ∃ c : Fin (Module.finrank (FractionRing (MvPolynomial (Fin (k + 2)) K)) V) →
            FractionRing (MvPolynomial (Fin (k + 2)) K),
          (∀ l, r ≤ l.val → c l = 0) ∧
          v = ∑ l : Fin (Module.finrank (FractionRing (MvPolynomial (Fin (k + 2)) K)) V),
            c l • u_fin l := by
  classical
  let F_rat := FractionRing (MvPolynomial (Fin (k + 2)) K)
  let R' := Module.finrank F_rat V
  let P_ex : ℕ → Prop := fun s =>
    ∃ u : Fin (R' - s) → V, (∀ l, hahnDiffOp (u l).1 = 0) ∧ LinearIndependent F_rat u
  have hPR : P_ex R' := by
    dsimp only [P_ex]; rw [Nat.sub_self]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  have hexP : ∃ s : ℕ, P_ex s := ⟨R', hPR⟩
  let s_min := Nat.find hexP
  obtain ⟨u₀, hu_diff, hu_li⟩ := Nat.find_spec hexP
  have hr_le : R' - s_min ≤ R' := Nat.sub_le _ _
  have hu_top : ∀ u : Fin R' → V, LinearIndependent F_rat u →
      Submodule.span F_rat (Set.range u) = ⊤ := by
    intro u hu
    by_contra hne
    have hlt : Submodule.span F_rat (Set.range u) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt hlt
    have hle := (linearIndependent_finCons.mpr ⟨hu, hx⟩).fintype_card_le_finrank
    simp [R'] at hle
  have hu_span : ∀ v : V, hahnDiffOp v.1 = 0 →
      ∃ c : Fin (R' - s_min) → F_rat, v = ∑ l, c l • u₀ l := by
    intro v hv
    by_contra hnot
    have hs_pos : 0 < s_min := by
      by_contra hs0
      have hs_eq : s_min = 0 := by omega
      have hlen : R' - s_min = R' := by omega
      have htop' := hu_top (u₀ ∘ Fin.cast hlen.symm) (hu_li.comp _ (Fin.cast_injective _))
      have hsub : Submodule.span F_rat (Set.range (u₀ ∘ Fin.cast hlen.symm)) ≤
          Submodule.span F_rat (Set.range u₀) :=
        Submodule.span_mono (Set.range_comp_subset_range _ _)
      have htop : Submodule.span F_rat (Set.range u₀) = ⊤ := eq_top_iff.mpr (htop' ▸ hsub)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F_rat).mp
        (htop ▸ Submodule.mem_top)
      exact hnot ⟨c, hc.symm⟩
    have hdep : ¬ LinearIndependent F_rat (Fin.cons v u₀) := by
      intro hli
      have hs_le : s_min ≤ R' := Nat.find_min' hexP hPR
      have hlen : R' - (s_min - 1) = (R' - s_min) + 1 := by omega
      let u' : Fin (R' - (s_min - 1)) → V := Fin.cons v u₀ ∘ Fin.cast hlen
      exact Nat.find_min hexP (by omega) ⟨u', fun l => by
        dsimp only [u', Function.comp_apply]
        exact Fin.cases hv hu_diff (Fin.cast hlen l), hli.comp _ (Fin.cast_injective hlen)⟩
    rw [linearIndependent_finCons] at hdep
    have hmem : v ∈ Submodule.span F_rat (Set.range u₀) := by
      by_contra hn; exact hdep ⟨hu_li, hn⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F_rat).mp hmem
    exact hnot ⟨c, hc.symm⟩
  have hu_ext : ∀ (t : ℕ), t ≤ R' - (R' - s_min) →
      ∃ w : Fin ((R' - s_min) + t) → V, LinearIndependent F_rat w ∧
        ∀ j : Fin (R' - s_min), w ⟨j.val, by omega⟩ = u₀ j := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨u₀, hu_li, fun _ => rfl⟩
    | succ t ih =>
        intro ht
        obtain ⟨w, hw_li, hw_pref⟩ := ih (by omega)
        obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hw_li
          (by dsimp only [R'] at *; omega)
        refine ⟨Fin.snoc w x, hx, fun j => ?_⟩
        have hj_lt : j.val < (R' - s_min) + t := by omega
        simpa [Fin.snoc, hj_lt] using hw_pref j
  obtain ⟨u_all, hu_all_li, hu_all_pref⟩ := hu_ext (R' - (R' - s_min)) le_rfl
  have hcard_eq : (R' - s_min) + (R' - (R' - s_min)) = R' := Nat.add_sub_cancel' hr_le
  let u_fin : Fin R' → V := u_all ∘ Fin.cast hcard_eq.symm
  refine ⟨R' - s_min, u_fin, hr_le, hu_all_li.comp _ (Fin.cast_injective _),
    fun l hl => ?_, fun v hv => ?_⟩
  · have hpref : u_fin l = u₀ ⟨l.val, hl⟩ := by
      dsimp only [u_fin, Function.comp_apply]
      change u_all ⟨l.val, by omega⟩ = u₀ ⟨l.val, hl⟩
      exact hu_all_pref ⟨l.val, hl⟩
    rw [hpref]; exact hu_diff _
  · obtain ⟨c, hc⟩ := hu_span v hv
    refine ⟨fun l => if hl : l.val < R' - s_min then c ⟨l.val, hl⟩ else 0,
      fun l hl => by simp [show ¬ l.val < R' - s_min by omega], hc.trans ?_⟩
    let embFun : Fin (R' - s_min) → Fin R' := fun j => ⟨j.val, by omega⟩
    have hemb_inj : Function.Injective embFun := fun _ _ hab =>
      Fin.ext (by simpa [embFun] using congrArg Fin.val hab)
    let emb : Fin (R' - s_min) ↪ Fin R' := ⟨embFun, hemb_inj⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hemb_app : ∀ x, emb x = embFun x := fun _ => rfl
      simp only [hemb_app]
      dsimp only [embFun]
      have hl : (⟨l.val, by omega⟩ : Fin R').val < R' - s_min := l.isLt
      have hpref : u_fin ⟨l.val, by omega⟩ = u₀ l := by
        dsimp only [u_fin, Function.comp_apply]
        change u_all ⟨l.val, by omega⟩ = u₀ l
        exact hu_all_pref l
      split_ifs with hlt
      · rw [hpref]
      · exact absurd hl hlt
    · intro l _ hnot
      have hge : ¬ l.val < R' - s_min := fun hl =>
        hnot (Finset.mem_map.mpr ⟨⟨l.val, hl⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hge]

private theorem mvThetaSpan_finite_closed {m : ℕ} {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin m) K)) (HahnSeries (Lex (Fin m → ℤ)) K)]
    (hsmul : ∀ (r : FractionRing (MvPolynomial (Fin m) K))
      (x : HahnSeries (Lex (Fin m → ℤ)) K),
      r • x = IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K)) r * x)
    (F_H : HahnSeries (Lex (Fin m → ℤ)) K)
    (ord : Fin m → ℕ) (p : (i : Fin m) → Fin (ord i + 1) → MvPolynomial (Fin m) K)
    (hord_pos : ∀ i : Fin m, 0 < ord i)
    (hp_top : ∀ i : Fin m, p i ⟨ord i, Nat.lt_succ_self (ord i)⟩ ≠ 0)
    (hp_rel : ∀ i : Fin m, ∑ j : Fin (ord i + 1),
      mvPolyToHahn (p i j) * (hahnTheta i)^[j.val] F_H = 0) :
    ∃ V : Submodule (FractionRing (MvPolynomial (Fin m) K))
        (HahnSeries (Lex (Fin m → ℤ)) K),
      Module.Finite (FractionRing (MvPolynomial (Fin m) K)) V ∧
      F_H ∈ V ∧ ∀ i : Fin m, ∀ x ∈ V, hahnTheta i x ∈ V := by
  classical
  let H := HahnSeries (Lex (Fin m → ℤ)) K
  let F_rat := FractionRing (MvPolynomial (Fin m) K)
  let φ : F_rat →ₐ[K] H := IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K))
  have hφ_map : ∀ P : MvPolynomial (Fin m) K,
      φ (algebraMap (MvPolynomial (Fin m) K) F_rat P) = mvPolyToHahn P := fun P => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  let B_box : Finset (Fin m → ℕ) := Fintype.piFinset fun i : Fin m => Finset.range (ord i)
  let gen : B_box → H := fun e => hahnThetaMulti e.1 F_H
  let V : Submodule F_rat H := Submodule.span F_rat (Set.range gen)
  have hfin : Module.Finite F_rat V := Module.Finite.span_of_finite F_rat (Set.finite_range gen)
  have hV_multi : ∀ (N : ℕ) (a : Fin m → ℕ), (∑ i : Fin m, a i) ≤ N →
      hahnThetaMulti a F_H ∈ V := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
        intro a ha_sum
        by_cases hbox : a ∈ B_box
        · exact Submodule.subset_span ⟨⟨a, hbox⟩, rfl⟩
        · rw [Fintype.mem_piFinset] at hbox; push Not at hbox
          obtain ⟨i, hi⟩ := hbox; rw [Finset.mem_range] at hi
          have hle : ord i ≤ a i := by omega
          let b : Fin m → ℕ := fun j => if j = i then a j - ord i else a j
          have ha_eq : a = b + fun j => if j = i then ord i else 0 := funext fun j => by
            by_cases hj : j = i <;> simp [hj, b]; omega
          have hrel_div : (hahnTheta i)^[ord i] F_H =
              ∑ j : Fin (ord i),
                (φ (-(algebraMap (MvPolynomial (Fin m) K) F_rat (p i j.castSucc) /
                  algebraMap (MvPolynomial (Fin m) K) F_rat
                    (p i ⟨ord i, Nat.lt_succ_self (ord i)⟩)))) *
                  ((hahnTheta i)^[j.val] F_H) := by
            have hsum := hp_rel i; rw [Fin.sum_univ_castSucc] at hsum
            have hqt : mvPolyToHahn (p i ⟨ord i, Nat.lt_succ_self (ord i)⟩) ≠ 0 := fun h =>
              hp_top i (mvPolyToHahn_injective (h.trans (map_zero _).symm))
            have htop_eq : mvPolyToHahn (p i ⟨ord i, Nat.lt_succ_self (ord i)⟩) *
                (hahnTheta i)^[ord i] F_H =
                -∑ j : Fin (ord i),
                  mvPolyToHahn (p i j.castSucc) * (hahnTheta i)^[j.val] F_H := by
              have hlast : (⟨ord i, Nat.lt_succ_self (ord i)⟩ : Fin (ord i + 1)) =
                  Fin.last (ord i) := rfl
              rw [hlast]; exact eq_neg_of_add_eq_zero_right hsum
            calc (hahnTheta i)^[ord i] F_H
                = (mvPolyToHahn (p i ⟨ord i, Nat.lt_succ_self (ord i)⟩))⁻¹ *
                    (mvPolyToHahn (p i ⟨ord i, Nat.lt_succ_self (ord i)⟩) *
                      (hahnTheta i)^[ord i] F_H) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hqt, one_mul]
              _ = (mvPolyToHahn (p i ⟨ord i, Nat.lt_succ_self (ord i)⟩))⁻¹ *
                    (-∑ j : Fin (ord i),
                      mvPolyToHahn (p i j.castSucc) * (hahnTheta i)^[j.val] F_H) := by rw [htop_eq]
              _ = _ := by
                  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [map_neg φ, map_div₀ φ, hφ_map, hφ_map, div_eq_mul_inv]; ring
          have hstep_mem : ∀ (M : ℕ) (b' : Fin m → ℕ), (∑ l : Fin m, b' l) = M →
              ∀ (a₀ : Fin m → ℕ) (c : F_rat), (M + ∑ l : Fin m, a₀ l < N) →
                hahnThetaMulti b' (φ c * hahnThetaMulti a₀ F_H) ∈ V := by
            intro M; induction M with
            | zero =>
                intro b' hb' a₀ c hlt
                have hb0 : b' = 0 := funext fun l => by
                  have hle1 : b' l ≤ ∑ t : Fin m, b' t :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
                  change b' l = 0; omega
                subst hb0; rw [hahnThetaMulti_zero, ← hsmul]
                exact Submodule.smul_mem V c (ih (∑ t, a₀ t) (by omega) a₀ le_rfl)
            | succ M ihM =>
                intro b' hb' a₀ c hlt
                have hex_l : ∃ l : Fin m, 0 < b' l := by
                  by_contra hc; push Not at hc
                  have hs0 : ∑ t : Fin m, b' t = 0 :=
                    Finset.sum_eq_zero fun t _ => Nat.eq_zero_of_le_zero (hc t)
                  omega
                obtain ⟨l, hbl⟩ := hex_l
                let b'' : Fin m → ℕ := fun t => if t = l then b' t - 1 else b' t
                have hb'_eq : b' = b'' + fun t => if t = l then 1 else 0 := funext fun t => by
                  by_cases ht : t = l
                  · subst ht; simp only [Pi.add_apply, b'', ↓reduceIte]; omega
                  · simp [ht, b'']
                have hb''_sum : ∑ t : Fin m, b'' t = M := by
                  have hsum : ∑ t : Fin m, b' t = (∑ t : Fin m, b'' t) + 1 := by
                    conv_lhs => rw [hb'_eq]
                    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
                      Finset.mem_univ, ↓reduceIte]
                  omega
                have hderiv : hahnTheta l (φ c * hahnThetaMulti a₀ F_H) =
                    φ (fRatTheta l c) * hahnThetaMulti a₀ F_H +
                      φ c * hahnThetaMulti (a₀ + fun t => if t = l then 1 else 0) F_H := by
                  rw [hahnTheta_mul, hahnTheta_lift_eq, add_comm]
                  congr 1
                  rw [← Function.iterate_one (hahnTheta l), ← hahnThetaMulti_single l 1,
                    ← hahnThetaMulti_add, add_comm _ a₀]
                rw [hb'_eq, hahnThetaMulti_add, hahnThetaMulti_single l 1, Function.iterate_one,
                  hderiv, hahnThetaMulti_sum_add]
                refine Submodule.add_mem V (ihM b'' hb''_sum a₀ (fRatTheta l c) (by omega)) ?_
                have ha1 : (∑ t : Fin m, (a₀ t + if t = l then 1 else 0)) =
                    (∑ t : Fin m, a₀ t) + 1 := by
                  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
                exact ihM b'' hb''_sum (fun t => a₀ t + if t = l then 1 else 0) c (by omega)
          have hsum_split : (∑ t : Fin m, b t) + ord i = ∑ t : Fin m, a t := by
            rw [ha_eq]
            simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          have hmul_b : hahnThetaMulti a F_H =
              ∑ j : Fin (ord i), hahnThetaMulti b
                (φ (-(algebraMap _ F_rat (p i j.castSucc) /
                  algebraMap _ F_rat (p i ⟨ord i, Nat.lt_succ_self (ord i)⟩))) *
                  hahnThetaMulti (fun t => if t = i then j.val else 0) F_H) := by
            rw [ha_eq, hahnThetaMulti_add, hahnThetaMulti_single i (ord i), hrel_div]
            have hlin_sum : ∀ s : Finset (Fin (ord i)), ∀ g : Fin (ord i) → H,
                hahnThetaMulti b (∑ j ∈ s, g j) = ∑ j ∈ s, hahnThetaMulti b (g j) := by
              intro s g; induction s using Finset.induction_on with
              | empty => ext x; simp
              | insert y ys hy ihs =>
                  rw [Finset.sum_insert hy, Finset.sum_insert hy, hahnThetaMulti_sum_add, ihs]
            simp_rw [fun j : Fin (ord i) => (hahnThetaMulti_single i j.val F_H).symm]
            exact hlin_sum Finset.univ _
          rw [hmul_b]
          refine Submodule.sum_mem V fun j _ => ?_
          have hja : (∑ t : Fin m, if t = i then j.val else 0) = j.val := by simp
          exact hstep_mem (∑ t, b t) b rfl _ _ (by rw [hja]; have hj := j.isLt; have := hord_pos i; omega)
  have hb_FH : F_H ∈ V := by simpa [hahnThetaMulti_zero] using hV_multi 0 0 (by simp)
  refine ⟨V, hfin, hb_FH, fun i x hx => ?_⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv => by rw [map_add]; exact Submodule.add_mem V hu hv)
    (fun r u huV hu => by
      rw [hsmul, hahnTheta_mul, hahnTheta_lift_eq]
      exact Submodule.add_mem V (by rw [← hsmul]; exact Submodule.smul_mem V r hu)
        (by rw [← hsmul]; exact Submodule.smul_mem V (fRatTheta i r) huV)) hx
  rintro _ ⟨e, rfl⟩
  rw [show hahnTheta i (gen e) = hahnThetaMulti (e.1 + fun t => if t = i then 1 else 0) F_H by
    dsimp only [gen]; rw [add_comm, hahnThetaMulti_add, hahnThetaMulti_single i 1,
      Function.iterate_one]]
  exact hV_multi _ _ le_rfl

private theorem diagPair_op_rel {k R' : ℕ} {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin (k + 2)) K))
      (HahnSeries (Lex (Fin (k + 2) → ℤ)) K)]
    (hsmul : ∀ (r : FractionRing (MvPolynomial (Fin (k + 2)) K))
      (x : HahnSeries (Lex (Fin (k + 2) → ℤ)) K),
      r • x = IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := k + 2) (K := K)) r * x)
    (F : MvPowerSeries (Fin (k + 2)) K)
    (bVec : Fin R' → HahnSeries (Lex (Fin (k + 2) → ℤ)) K)
    (hb_li : LinearIndependent (FractionRing (MvPolynomial (Fin (k + 2)) K)) bVec)
    (Q_all : MvPolynomial (Fin (k + 2)) K) (hQ_ne : Q_all ≠ 0)
    (d : ℕ) (hd_Q : Q_all.totalDegree ≤ d)
    (CF : Fin R' → MvPolynomial (Fin (k + 2)) K) (hd_CF : ∀ l : Fin R', (CF l).totalDegree ≤ d)
    (hQF_eq : mvPolyToHahn Q_all * mvpsToHahn F = ∑ l : Fin R', mvPolyToHahn (CF l) * bVec l)
    (CS : Fin (k + 2) → Fin R' → Fin R' → MvPolynomial (Fin (k + 2)) K)
    (hd_CS : ∀ i j l, (CS i j l).totalDegree ≤ d)
    (hQS_eq : ∀ i j, mvPolyToHahn Q_all * hahnTheta i (bVec j) =
      ∑ l : Fin R', mvPolyToHahn (CS i j l) * bVec l)
    (d₀ : ℕ) (op : Fin (k + 1)) (B M₀ N₀ M₁ M₂ : ℕ)
    (hB_def : B = 3 ^ (k + 1) * R' * (d + 1) + 1)
    (hM₀_def : M₀ = (B + 1) * d + d₀)
    (hN₀_def : N₀ = 2 * M₀)
    (hM₁_def : M₁ = N₀ + B * d)
    (hM₂_def : M₂ = N₀ + (B + 1) * d)
    (L_U : polySpanW bVec M₁ →ₗ[K] polySpanW bVec M₂)
    (hLU_id : ∀ w, (L_U w).1 = mvPolyToHahn Q_all ^ (B + 1) *
      hahnDiffOp (w.1 * (mvPolyToHahn Q_all ^ B)⁻¹))
    (hker_bound : Module.finrank K (LinearMap.ker L_U) ≤
      R' * Nat.choose (M₁ + d₀ + (k + 1)) (k + 1)) :
    ∃ (m : ℕ) (q : Fin (m + 1) → MvPolynomial (Fin (k + 1)) K),
      q ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧
      ∑ j : Fin (m + 1), (q j : MvPowerSeries (Fin (k + 1)) K) *
        (mvTheta op)^[j.val] (diagPair F) = 0 := by
  classical
  let m := k + 2
  let F_H := mvpsToHahn F
  have hQ_hahn_ne : mvPolyToHahn Q_all ≠ 0 := fun h =>
    hQ_ne (mvPolyToHahn_injective (h.trans (map_zero _).symm))
  let θ_hat := diagThetaIdx op
  have hpow_mem : ∀ n : ℕ, mvPolyToHahn Q_all ^ (n + 1) * ((hahnTheta θ_hat)^[n] F_H) ∈
      polySpanW bVec ((n + 1) * d) := by
    intro n
    induction n with
    | zero =>
        rw [pow_one, Function.iterate_zero, id_eq, hQF_eq]
        exact Submodule.sum_mem _ fun l _ =>
          Submodule.subset_span ⟨l, ⟨CF l, by rw [zero_add, one_mul]; exact hd_CF l⟩, rfl⟩
    | succ n ih =>
        have hQ_pow : mvPolyToHahn Q_all ^ (n + 2) * ((hahnTheta θ_hat)^[n + 1] F_H) =
            mvPolyToHahn Q_all * hahnTheta θ_hat
              (mvPolyToHahn Q_all ^ (n + 1) * ((hahnTheta θ_hat)^[n] F_H)) -
              ((n + 1 : ℕ) : K) • (hahnTheta θ_hat (mvPolyToHahn Q_all) *
                (mvPolyToHahn Q_all ^ (n + 1) * ((hahnTheta θ_hat)^[n] F_H))) := by
          rw [hahnTheta_mul, Function.iterate_succ_apply', hahnTheta_mvPoly_pow, mul_add]
          simp only [Algebra.smul_def, map_natCast]
          rw [pow_succ' (mvPolyToHahn Q_all) (n + 1), pow_succ (mvPolyToHahn Q_all) n]; ring
        rw [hQ_pow, show (n + 1 + 1) * d = (n + 1) * d + d by ring]
        refine Submodule.sub_mem _ (polySpan_hahnTheta_mul hsmul bVec hb_li Q_all d hd_Q
          θ_hat (CS θ_hat) (hd_CS θ_hat) (hQS_eq θ_hat) ((n + 1) * d) ⟨_, ih⟩) ?_
        refine Submodule.smul_mem _ _ ?_
        rw [hahnTheta_mvPolyToHahn]
        have hdegDQ : (MvPolynomial.X θ_hat * MvPolynomial.pderiv θ_hat Q_all).totalDegree ≤ d :=
          le_trans (mvPoly_x_mul_pderiv_totalDegree_le θ_hat Q_all) hd_Q
        exact polySpan_mul_poly hsmul bVec hb_li ((n + 1) * d) d ⟨_, hdegDQ⟩ ⟨_, ih⟩
  let PolysSpace := Fin (B + 1) → polyDegLE (k + 1) M₀ K
  let toSpan : PolysSpace →ₗ[K] polySpanW bVec M₂ :=
    { toFun := fun r_tup =>
        ⟨∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (r_tup j).1) *
            (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H)),
          Submodule.sum_mem _ fun j _ => by
            have hQB_eq : mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H) =
                mvPolyToHahn (Q_all ^ (B - j.val)) *
                  (mvPolyToHahn Q_all ^ (j.val + 1) * ((hahnTheta θ_hat)^[j.val] F_H)) := by
              rw [map_pow, ← mul_assoc, ← pow_add]; congr 2
              have hj := Nat.lt_succ_iff.mp j.isLt; omega
            rw [hQB_eq]
            have hdeg : (diagSubst K (r_tup j).1 * Q_all ^ (B - j.val)).totalDegree ≤
                N₀ + (B - j.val) * d := by
              have hds := le_trans (diagSubst_totalDegree_le (r_tup j).1)
                (Nat.mul_le_mul_left 2 (r_tup j).2)
              have hqp := le_trans (MvPolynomial.totalDegree_pow Q_all (B - j.val))
                (Nat.mul_le_mul_left (B - j.val) hd_Q)
              rw [hN₀_def]
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hds hqp)
            have hprod := polySpan_mul_poly hsmul bVec hb_li
              ((j.val + 1) * d) (N₀ + (B - j.val) * d) ⟨_, hdeg⟩ ⟨_, hpow_mem j.val⟩
            have hj := Nat.lt_succ_iff.mp j.isLt
            have heq_deg : (j.val + 1) * d + (N₀ + (B - j.val) * d) = M₂ := by
              calc (j.val + 1) * d + (N₀ + (B - j.val) * d)
                  = N₀ + (j.val + 1 + (B - j.val)) * d := by ring
                _ = N₀ + (B + 1) * d := by rw [show j.val + 1 + (B - j.val) = B + 1 by omega]
                _ = M₂ := hM₂_def.symm
            rw [heq_deg] at hprod
            simpa only [map_mul, mul_assoc] using hprod⟩
      map_add' := fun x₁ x₂ => by
        apply Subtype.ext
        change (∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K ((x₁ + x₂) j).1) *
            (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H))) =
          (∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (x₁ j).1) *
            (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H))) +
          (∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (x₂ j).1) *
            (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H)))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change mvPolyToHahn (diagSubst K ((x₁ j).1 + (x₂ j).1)) * _ = _
        rw [map_add, map_add, add_mul]
      map_smul' := fun c r => by
        apply Subtype.ext
        change (∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (c • (r j).1)) *
            (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H))) =
          c • ∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (r j).1) *
            (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul (diagSubst K), map_smul mvPolyToHahn, smul_mul_assoc] }
  let Ψ : PolysSpace →ₗ[K] (polySpanW bVec M₂ ⧸ LinearMap.range L_U) :=
    (LinearMap.range L_U).mkQ.comp toSpan
  have hfin_lt : Module.finrank K (polySpanW bVec M₂ ⧸ LinearMap.range L_U) <
      Module.finrank K PolysSpace := by
    have : Module.Finite K (polySpanW bVec M₂) := (polySpan_finrank hsmul bVec hb_li M₂).1
    have : Module.Finite K (polySpanW bVec M₁) := (polySpan_finrank hsmul bVec hb_li M₁).1
    have hquot : Module.finrank K (polySpanW bVec M₂ ⧸ LinearMap.range L_U) =
        Module.finrank K (polySpanW bVec M₂) - Module.finrank K (LinearMap.range L_U) :=
      Submodule.finrank_quotient (LinearMap.range L_U)
    have hrange : Module.finrank K (LinearMap.range L_U) =
        Module.finrank K (polySpanW bVec M₁) - Module.finrank K (LinearMap.ker L_U) :=
      Nat.eq_sub_of_add_eq (finrank_range_add_finrank_ker_local L_U)
    have hM2_eq : M₂ = M₁ + d := by rw [hM₂_def, hM₁_def]; ring
    have hdiff : Module.finrank K (polySpanW bVec M₂) - Module.finrank K (polySpanW bVec M₁) ≤
        R' * d * Nat.choose (M₂ + (k + 1)) (k + 1) := by
      rw [(polySpan_finrank hsmul bVec hb_li M₂).2,
        (polySpan_finrank hsmul bVec hb_li M₁).2,
        ← Nat.mul_sub_left_distrib, show k + 2 = (k + 1) + 1 from rfl, hM2_eq]
      exact le_trans (Nat.mul_le_mul_left R' (choose_sub_choose_le d M₁ (k + 1))) (le_of_eq (by ring))
    have hM2_le : M₂ + (k + 1) ≤ 2 * M₀ + M₀ + (k + 1) := by
      rw [hM₂_def, hN₀_def, hM₀_def]; omega
    have hM1_le : M₁ + d₀ + (k + 1) ≤ 2 * M₀ + M₀ + (k + 1) := by
      have hBd : B * d ≤ (B + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ B)
      rw [hM₁_def, hN₀_def, hM₀_def]; omega
    have hC1 : Nat.choose (M₂ + (k + 1)) (k + 1) ≤
        3 ^ (k + 1) * Nat.choose (M₀ + (k + 1)) (k + 1) :=
      le_trans (Nat.choose_le_choose (k + 1) hM2_le) (choose_two_mul_add_le M₀ M₀ (k + 1) le_rfl)
    have hC2 : Nat.choose (M₁ + d₀ + (k + 1)) (k + 1) ≤
        3 ^ (k + 1) * Nat.choose (M₀ + (k + 1)) (k + 1) :=
      le_trans (Nat.choose_le_choose (k + 1) hM1_le) (choose_two_mul_add_le M₀ M₀ (k + 1) le_rfl)
    have : Module.Finite K (polyDegLE (k + 1) M₀ K) :=
      Module.Finite.of_basis (polyDegLEBasis (k + 1) M₀ K)
    have hfin_poly : Module.finrank K PolysSpace =
        (B + 1) * Nat.choose (M₀ + (k + 1)) (k + 1) := by
      dsimp only [PolysSpace]
      rw [Module.finrank_pi_fintype, finrank_polyDegLE, Finset.sum_const, Finset.card_fin,
        smul_eq_mul]
    have hch_pos : 0 < Nat.choose (M₀ + (k + 1)) (k + 1) := Nat.choose_pos (by omega)
    rw [hquot, hrange, hfin_poly]
    calc Module.finrank K (polySpanW bVec M₂) -
          (Module.finrank K (polySpanW bVec M₁) - Module.finrank K (LinearMap.ker L_U))
        ≤ (Module.finrank K (polySpanW bVec M₂) - Module.finrank K (polySpanW bVec M₁)) +
            Module.finrank K (LinearMap.ker L_U) := by omega
      _ ≤ R' * d * (3 ^ (k + 1) * Nat.choose (M₀ + (k + 1)) (k + 1)) +
            R' * (3 ^ (k + 1) * Nat.choose (M₀ + (k + 1)) (k + 1)) :=
          Nat.add_le_add (le_trans hdiff (Nat.mul_le_mul_left _ hC1))
            (le_trans hker_bound (Nat.mul_le_mul_left _ hC2))
      _ = (3 ^ (k + 1) * R' * (d + 1)) * Nat.choose (M₀ + (k + 1)) (k + 1) := by ring
      _ < (B + 1) * Nat.choose (M₀ + (k + 1)) (k + 1) :=
          Nat.mul_lt_mul_of_pos_right (by rw [hB_def]; omega) hch_pos
  have : Module.Finite K (polySpanW bVec M₂) := (polySpan_finrank hsmul bVec hb_li M₂).1
  have : Module.Finite K PolysSpace := by
    have : Module.Finite K (polyDegLE (k + 1) M₀ K) :=
      Module.Finite.of_basis (polyDegLEBasis (k + 1) M₀ K)
    infer_instance
  obtain ⟨r_tup, hr_ne, hr_ker⟩ := exists_ne_zero_in_ker_of_finrank_lt Ψ hfin_lt
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hr_ker
  have hw_H : (L_U w).1 = ∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (r_tup j).1) *
      (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H)) := congrArg Subtype.val hw
  rw [hLU_id w] at hw_H
  have hfactor : (∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (r_tup j).1) *
      (mvPolyToHahn Q_all ^ (B + 1) * ((hahnTheta θ_hat)^[j.val] F_H))) =
      mvPolyToHahn Q_all ^ (B + 1) * ∑ j : Fin (B + 1),
        mvPolyToHahn (diagSubst K (r_tup j).1) * ((hahnTheta θ_hat)^[j.val] F_H) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor] at hw_H
  have hcancel := mul_left_cancel₀ (pow_ne_zero (B + 1) hQ_hahn_ne) hw_H.symm
  have hLHS_mvps : ∑ j : Fin (B + 1), mvPolyToHahn (diagSubst K (r_tup j).1) *
      ((hahnTheta θ_hat)^[j.val] F_H) =
      mvpsToHahn (∑ j : Fin (B + 1), (diagSubst K (r_tup j).1 : MvPowerSeries (Fin m) K) *
        ((mvTheta θ_hat)^[j.val] F)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hahnTheta_iterate_mvpsToHahn]; rfl
  have hdiag0 := congrArg hahnDiagPair (hLHS_mvps.symm.trans hcancel)
  rw [hahnDiagPair_mvpsToHahn, hahnDiagPair_hahnDiffOp_eq_zero, diagPair_sum] at hdiag0
  have hdiag_rel : ∑ j : Fin (B + 1), ((r_tup j).1 : MvPowerSeries (Fin (k + 1)) K) *
      ((mvTheta op)^[j.val] (diagPair F)) = 0 := by
    rw [← hdiag0]
    exact Finset.sum_congr rfl fun j _ => by rw [diagPair_diagSubst_mul_eq, diagPair_mvTheta_iterate]
  have hex_ne : ∃ j : Fin (B + 1), (r_tup j).1 ≠ 0 := by
    by_contra hall; push Not at hall; exact hr_ne (funext fun j => Subtype.ext (hall j))
  let NZ := Finset.univ.filter fun j : Fin (B + 1) => (r_tup j).1 ≠ 0
  obtain ⟨jw, hjw⟩ := hex_ne
  have hNZ_ne : NZ.Nonempty := ⟨jw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjw⟩⟩
  let j_top := NZ.max' hNZ_ne
  refine ⟨j_top.val, fun i => (r_tup ⟨i.val, by omega⟩).1, (Finset.mem_filter.mp
    (Finset.max'_mem NZ hNZ_ne)).2, ?_⟩
  let idxFun : Fin (j_top.val + 1) → Fin (B + 1) := fun i => ⟨i.val, by omega⟩
  have hinj : Function.Injective idxFun := fun _ _ hab =>
    Fin.ext (by simpa [idxFun] using congrArg Fin.val hab)
  have htrunc :
      (∑ i : Fin (j_top.val + 1), ((r_tup ⟨i.val, by omega⟩).1 : MvPowerSeries (Fin (k + 1)) K) *
        ((mvTheta op)^[i.val] (diagPair F))) =
      ∑ j : Fin (B + 1), ((r_tup j).1 : MvPowerSeries (Fin (k + 1)) K) *
        ((mvTheta op)^[j.val] (diagPair F)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image idxFun Finset.univ))]
    · rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    · intro j _ hnot
      have hgt : j_top.val < j.val := by
        by_contra hle; exact hnot (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hj0 : (r_tup j).1 = 0 := by
        by_contra hne
        exact absurd hgt (not_lt_of_ge (Finset.le_max' NZ j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)))
      rw [hj0, MvPolynomial.coe_zero, zero_mul]
  rw [htrunc, hdiag_rel]

private theorem diagPair_preserves_mvThetaDFinite {k : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : MvPowerSeries (Fin (k + 2)) K) (hdf : IsMvThetaDFinite F) :
    IsMvThetaDFinite (diagPair F) := by
  classical
  let m := k + 2
  let H := HahnSeries (Lex (Fin m → ℤ)) K
  let F_rat := FractionRing (MvPolynomial (Fin m) K)
  let φ : F_rat →ₐ[K] H := IsFractionRing.liftAlgHom (mvPolyToHahn_injective (m := m) (K := K))
  let : Algebra F_rat H := φ.toRingHom.toAlgebra
  have hsmul_eq : ∀ (r : F_rat) (x : H), r • x = φ r * x := fun _ _ => rfl
  by_cases hF0 : F = 0
  · intro op; refine ⟨0, fun _ => 1, one_ne_zero, ?_⟩
    have hd0 : diagPair F = 0 := by ext β; simp [hF0]
    simp [hd0]
  · have hFH0 : mvpsToHahn F ≠ 0 := fun h =>
      hF0 (mvpsToHahn_injective (h.trans (map_zero _).symm))
    let F_H : H := mvpsToHahn F
    have hord_ex : ∀ i : Fin m, ∃ (ord : ℕ) (p : Fin (ord + 1) → MvPolynomial (Fin m) K),
        0 < ord ∧ p ⟨ord, Nat.lt_succ_self ord⟩ ≠ 0 ∧
        ∑ j : Fin (ord + 1), mvPolyToHahn (p j) * (hahnTheta i)^[j.val] F_H = 0 := by
      intro i
      obtain ⟨mi, pi, hpmi, hreci⟩ := hdf i
      have hmap : ∑ j : Fin (mi + 1), mvPolyToHahn (pi j) * (hahnTheta i)^[j.val] F_H = 0 := by
        have h1 := congrArg (mvpsToHahn (m := m) (K := K)) hreci
        rw [map_sum, map_zero] at h1
        exact (Finset.sum_congr rfl fun j _ => by
          rw [map_mul, hahnTheta_iterate_mvpsToHahn]; rfl).trans h1
      by_cases hm0 : mi = 0
      · subst hm0; rw [Fin.sum_univ_one] at hmap; simp at hmap
        have hp0_ne : mvPolyToHahn (pi 0) ≠ 0 := fun h =>
          hpmi (mvPolyToHahn_injective (h.trans (map_zero _).symm))
        exact absurd (hmap.resolve_left hp0_ne) hFH0
      · exact ⟨mi, pi, Nat.pos_of_ne_zero hm0, hpmi, hmap⟩
    choose ord p hord_pos hp_top hp_rel using hord_ex
    obtain ⟨V, hV_fin, hb_FH, hV_closed⟩ :=
      mvThetaSpan_finite_closed hsmul_eq F_H ord p hord_pos hp_top hp_rel
    let R' := Module.finrank F_rat V
    let b : Module.Basis (Fin R') F_rat V := Module.finBasis F_rat V
    let bVec : Fin R' → H := fun j => (b j).1
    have hb_li : LinearIndependent F_rat bVec := b.linearIndependent.map' V.subtype V.ker_subtype
    let cF : Fin R' → F_rat := fun l => b.repr ⟨F_H, hb_FH⟩ l
    let cStep : Fin m → Fin R' → Fin R' → F_rat := fun i j l =>
      b.repr ⟨hahnTheta i (bVec j), hV_closed i (bVec j) (b j).2⟩ l
    choose NF DF hDF_ne hDF_eq using fun l => fRat_clear_denom (cF l)
    choose NS DS hDS_ne hDS_eq using fun i j l => fRat_clear_denom (cStep i j l)
    let Q_all : MvPolynomial (Fin m) K :=
      (∏ l : Fin R', DF l) * ∏ i : Fin m, ∏ j : Fin R', ∏ l : Fin R', DS i j l
    have hQ_all_ne : Q_all ≠ 0 := mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun l _ => hDF_ne l)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
        Finset.prod_ne_zero_iff.mpr fun l _ => hDS_ne i j l)
    have hCF_poly : ∀ l : Fin R', ∃ C : MvPolynomial (Fin m) K,
        mvPolyToHahn Q_all * φ (cF l) = mvPolyToHahn C := fun l =>
      mul_eq_poly_of_dvd (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem DF (Finset.mem_univ l)) _)
        (hDF_eq l)
    have hCS_poly : ∀ i : Fin m, ∀ j l : Fin R', ∃ C : MvPolynomial (Fin m) K,
        mvPolyToHahn Q_all * φ (cStep i j l) = mvPolyToHahn C := fun i j l =>
      mul_eq_poly_of_dvd (dvd_mul_of_dvd_right (dvd_finProd3 DS i j l) _) (hDS_eq i j l)
    let CF : Fin R' → MvPolynomial (Fin m) K := fun l => (hCF_poly l).choose
    let CS : Fin m → Fin R' → Fin R' → MvPolynomial (Fin m) K :=
      fun i j l => (hCS_poly i j l).choose
    let d : ℕ := max Q_all.totalDegree
      (max (Finset.univ.sup fun l : Fin R' => (CF l).totalDegree)
        (Finset.univ.sup fun i : Fin m => Finset.univ.sup fun j : Fin R' =>
          Finset.univ.sup fun l : Fin R' => (CS i j l).totalDegree))
    have hd_Q : Q_all.totalDegree ≤ d := le_max_left _ _
    have hd_CF : ∀ l : Fin R', (CF l).totalDegree ≤ d := fun l =>
      le_trans (Finset.le_sup (f := fun l' : Fin R' => (CF l').totalDegree) (Finset.mem_univ l))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hd_CS : ∀ i j l, (CS i j l).totalDegree ≤ d := fun i j l =>
      le_trans (Finset.le_sup (f := fun l' : Fin R' => (CS i j l').totalDegree) (Finset.mem_univ l))
        (le_trans (Finset.le_sup (f := fun j' => Finset.univ.sup fun l' => (CS i j' l').totalDegree)
          (Finset.mem_univ j))
        (le_trans (Finset.le_sup (f := fun i' => Finset.univ.sup fun j' =>
          Finset.univ.sup fun l' => (CS i' j' l').totalDegree) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hQF_eq : mvPolyToHahn Q_all * F_H = ∑ l : Fin R', mvPolyToHahn (CF l) * bVec l := by
      have hrep : F_H = ∑ l : Fin R', φ (cF l) * bVec l := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, hsmul_eq] using
          congrArg (fun v : V => v.1) (b.sum_repr ⟨F_H, hb_FH⟩).symm
      rw [hrep, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, (hCF_poly l).choose_spec]
    have hQS_eq : ∀ (i : Fin m) (j : Fin R'),
        mvPolyToHahn Q_all * hahnTheta i (bVec j) =
          ∑ l : Fin R', mvPolyToHahn (CS i j l) * bVec l := by
      intro i j
      have hrep : hahnTheta i (bVec j) = ∑ l : Fin R', φ (cStep i j l) * bVec l := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, hsmul_eq] using
          congrArg (fun v : V => v.1)
            (b.sum_repr ⟨hahnTheta i (bVec j), hV_closed i (bVec j) (b j).2⟩).symm
      rw [hrep, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, (hCS_poly i j l).choose_spec]
    obtain ⟨r, u_fin, hr_le, hu_li, hu_diff, hu_span⟩ := maxDiffKerBasis V
    have hu_top : ⊤ ≤ Submodule.span F_rat (Set.range u_fin) := by
      by_contra hnt
      have hlt : Submodule.span F_rat (Set.range u_fin) < ⊤ :=
        lt_top_iff_ne_top.mpr fun heq => hnt (le_of_eq heq.symm)
      obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt hlt
      have hle := (linearIndependent_finCons.mpr ⟨hu_li, hx⟩).fintype_card_le_finrank
      simp at hle
    let u_basis : Module.Basis (Fin R') F_rat V := Module.Basis.mk hu_li hu_top
    have hu_basis_coe : ∀ l : Fin R', (u_basis l : V) = u_fin l := fun l =>
      congrFun (Module.Basis.coe_mk hu_li hu_top) l
    let cB : Fin R' → Fin R' → F_rat := fun j l => u_basis.repr (b j) l
    choose NB DB hDB_ne hDB_eq using fun j l => fRat_clear_denom (cB j l)
    let D₀ : MvPolynomial (Fin m) K := ∏ j : Fin R', ∏ l : Fin R', DB j l
    have hD₀_ne : D₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun l _ => hDB_ne j l
    have hND_poly : ∀ j l : Fin R', ∃ N : MvPolynomial (Fin m) K,
        mvPolyToHahn D₀ * φ (cB j l) = mvPolyToHahn N := fun j l =>
      mul_eq_poly_of_dvd (dvd_finProd2 DB j l) (hDB_eq j l)
    let N_mat : Fin R' → Fin R' → MvPolynomial (Fin m) K := fun j l => (hND_poly j l).choose
    let d₀ : ℕ := Finset.univ.sup fun j : Fin R' => Finset.univ.sup fun l : Fin R' =>
      (N_mat j l).totalDegree
    have hd₀_le : ∀ j l : Fin R', (N_mat j l).totalDegree ≤ d₀ := fun j l =>
      le_trans (Finset.le_sup (f := fun l' : Fin R' => (N_mat j l').totalDegree)
        (Finset.mem_univ l))
        (Finset.le_sup (f := fun j' => Finset.univ.sup fun l' => (N_mat j' l').totalDegree)
          (Finset.mem_univ j))
    have hD₀b_eq : ∀ j : Fin R', mvPolyToHahn D₀ * bVec j =
        ∑ l : Fin R', mvPolyToHahn (N_mat j l) * (u_basis l).1 := by
      intro j
      have hrep : bVec j = ∑ l : Fin R', φ (cB j l) * (u_basis l).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, hsmul_eq] using
          congrArg (fun v : V => v.1) (u_basis.sum_repr (b j)).symm
      rw [hrep, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, (hND_poly j l).choose_spec]
    let B : ℕ := 3 ^ (k + 1) * R' * (d + 1) + 1
    let M₀ : ℕ := (B + 1) * d + d₀
    let N₀ : ℕ := 2 * M₀
    let M₁ : ℕ := N₀ + B * d
    let M₂ : ℕ := N₀ + (B + 1) * d
    obtain ⟨L_U, hLU_id, hker_bound⟩ := diagPair_diffKer_finrank_le hsmul_eq bVec hb_li Q_all
      hQ_all_ne d hd_Q CS hd_CS hQS_eq V (fun j => (b j).2) r u_basis hr_le
      (fun l hl => by rw [hu_basis_coe l]; exact hu_diff l hl)
      (fun v hv => by
        obtain ⟨c, hc1, hc2⟩ := hu_span v hv
        refine ⟨c, hc1, hc2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
        rw [hu_basis_coe l])
      D₀ hD₀_ne N_mat d₀ hd₀_le hD₀b_eq B M₁ M₂ (by dsimp only [B]; omega)
      (by dsimp only [M₁, M₂]; ring)
    exact fun op => diagPair_op_rel hsmul_eq F bVec hb_li Q_all hQ_all_ne d hd_Q CF hd_CF hQF_eq
      CS hd_CS hQS_eq d₀ op B M₀ N₀ M₁ M₂ rfl rfl rfl rfl rfl L_U hLU_id hker_bound

end HahnLipshitz

/-- Full diagonal univariate formal power series `∑_{n ≥ 0} F_{n, …, n} t^n` extracted from a
`(k + 1)`-variable formal power series `F : MvPowerSeries (Fin (k + 1)) K`. -/
noncomputable def fullDiag {k : ℕ} {K : Type*} [CommRing K]
    (F : MvPowerSeries (Fin (k + 1)) K) : PowerSeries K :=
  PowerSeries.mk fun n => F.coeff (Finsupp.equivFunOnFinite.symm fun _ => n)

private theorem fullDiag_diagPair {k : ℕ} {K : Type*} [CommRing K]
    (F : MvPowerSeries (Fin (k + 2)) K) :
    fullDiag (diagPair F) = fullDiag F := by
  ext n
  rw [fullDiag, PowerSeries.coeff_mk, coeff_diagPair, fullDiag, PowerSeries.coeff_mk]
  refine congrArg (fun α => MvPowerSeries.coeff α F) (Finsupp.ext fun i => ?_)
  refine Fin.cases rfl (fun i1 => Fin.cases rfl (fun _ => rfl) i1) i

private noncomputable def uniEquiv (K : Type*) [CommRing K] :
    MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
  let h := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : K[X]))
  { toFun := h, invFun := Polynomial.aeval (MvPolynomial.X 0),
    left_inv := fun p => by induction p using MvPolynomial.induction_on with
      | C _ => simp [h]
      | add _ _ ih1 ih2 => simp [h, map_add, ih1, ih2]
      | mul_X _ i ih => rw [Fin.eq_zero i]; simp [h, ih]
    right_inv := fun p => by induction p using Polynomial.induction_on' with
      | add _ _ ih1 ih2 => simp [h, map_add, ih1, ih2]
      | monomial _ _ => simp [h, map_mul, map_pow, Polynomial.C_mul_X_pow_eq_monomial]
    map_mul' := map_mul h, map_add' := map_add h, commutes' := h.commutes }

private noncomputable def uniPS (K : Type*) [CommRing K] :
    MvPowerSeries (Fin 1) K ≃ₐ[K] PowerSeries K where
  toFun G := PowerSeries.mk fun n => G.coeff (Finsupp.single 0 n)
  invFun f α := f.coeff (α 0)
  left_inv G := by
    ext α; have hα : α = Finsupp.single 0 (α 0) := Finsupp.ext fun i => by rw [Fin.eq_zero i]; simp
    change (PowerSeries.mk fun n => G.coeff (Finsupp.single 0 n)).coeff (α 0) = G α
    rw [PowerSeries.coeff_mk, ← hα]; rfl
  right_inv f := by
    ext n; dsimp only; rw [PowerSeries.coeff_mk]
    change f.coeff ((Finsupp.single 0 n) 0) = f.coeff n; rw [Finsupp.single_eq_same]
  map_mul' A B := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_bij (fun p _ => (p.1 0, p.2 0)) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) hp
    · intro p₁ _ p₂ _ hp; exact Prod.ext
        (Finsupp.ext fun i => by rw [Fin.eq_zero i]; exact (Prod.ext_iff.mp hp).1)
        (Finsupp.ext fun i => by rw [Fin.eq_zero i]; exact (Prod.ext_iff.mp hp).2)
    · intro ab hab; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      refine ⟨(Finsupp.single 0 ab.1, Finsupp.single 0 ab.2), ?_, by simp⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact Finsupp.ext fun i => by rw [Fin.eq_zero i]; simp [hab]
    · intro p _
      have hp1 : Finsupp.single 0 (p.1 0) = p.1 := Finsupp.ext fun i => by rw [Fin.eq_zero i]; simp
      have hp2 : Finsupp.single 0 (p.2 0) = p.2 := Finsupp.ext fun i => by rw [Fin.eq_zero i]; simp
      simp [hp1, hp2]
  map_add' _ _ := by ext n; simp
  commutes' r := by
    ext n; have halgM : algebraMap K (MvPowerSeries (Fin 1) K) r = MvPowerSeries.C r := rfl
    have halgP : algebraMap K (PowerSeries K) r = PowerSeries.C r := rfl
    rw [halgM, halgP]; cases n <;> simp [PowerSeries.coeff_C, MvPowerSeries.coeff_C]

private theorem lipshitz_diagonal_mvTheta :
    ∀ (k : ℕ) {K : Type*} [Field K] [CharZero K] (F : MvPowerSeries (Fin (k + 1)) K),
      IsMvThetaDFinite F → IsDFinitePowerSeries (fullDiag F)
  | 0, K, _, _, F, hdf => by
      obtain ⟨m, q, hqm, hrec⟩ := hdf 0
      have huc : ∀ (G : MvPowerSeries (Fin 1) K) (n : ℕ),
          (uniPS K G).coeff n = G.coeff (Finsupp.single 0 n) := fun G n => by
        change (PowerSeries.mk fun k => G.coeff (Finsupp.single 0 k)).coeff n = _
        rw [PowerSeries.coeff_mk]
      have heq_fd : uniPS K F = fullDiag F := by
        ext n; rw [huc, fullDiag, PowerSeries.coeff_mk]
        exact congrArg (fun α => MvPowerSeries.coeff α F)
          (Finsupp.ext fun i => by rw [Fin.eq_zero i]; simp)
      have heq_poly : ∀ P : MvPolynomial (Fin 1) K,
          uniPS K (P : MvPowerSeries (Fin 1) K) = (uniEquiv K P : PowerSeries K) := by
        intro P; induction P using MvPolynomial.induction_on with
        | C a =>
            ext n; rw [huc, MvPolynomial.coe_C, MvPowerSeries.coeff_C]
            have hC : uniEquiv K (MvPolynomial.C a) = Polynomial.C a := by simp [uniEquiv]
            rw [hC, Polynomial.coeff_coe, Polynomial.coeff_C]; cases n <;> simp [Finsupp.single_eq_zero]
        | add _ _ ih1 ih2 => simp [MvPolynomial.coe_add, map_add, ih1, ih2]
        | mul_X _ i ih =>
            rw [Fin.eq_zero i, MvPolynomial.coe_mul, map_mul, ih, map_mul, Polynomial.coe_mul]
            congr 1; ext n; rw [huc, MvPolynomial.coe_X, MvPowerSeries.coeff_X]
            have hX : uniEquiv K (MvPolynomial.X 0) = Polynomial.X := by simp [uniEquiv]
            rw [hX, Polynomial.coeff_coe, Polynomial.coeff_X]
            congr 1; exact propext ⟨fun h => by simpa using (congrArg (fun f : Fin 1 →₀ ℕ => f 0) h).symm,
              fun h => by subst h; rfl⟩
      have heq_theta : ∀ (n : ℕ) (G : MvPowerSeries (Fin 1) K),
          uniPS K ((mvTheta 0)^[n] G) = psTheta^[n] (uniPS K G) := by
        intro n G; induction n with
        | zero => rfl
        | succ n ihn =>
            ext m; have h1 := congrArg (PowerSeries.coeff m) ihn; rw [huc] at h1
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', huc,
              mvTheta_coeff, psTheta_coeff, Finsupp.single_eq_same, h1]
      refine psThetaDFinite_implies_isDFinitePowerSeries (fullDiag F) m (fun j => uniEquiv K (q j))
        ⟨⟨m, Nat.lt_succ_self m⟩, fun h0 => hqm ((uniEquiv K).injective (h0.trans (map_zero _).symm))⟩
        ?_
      have hmap := congrArg (uniPS K) hrec; rw [map_sum, map_zero] at hmap; rw [← heq_fd, ← hmap]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, heq_poly, heq_theta]
  | k + 1, K, _, _, F, hdf => by
      rw [← fullDiag_diagPair F]
      exact lipshitz_diagonal_mvTheta k (diagPair F) (diagPair_preserves_mvThetaDFinite F hdf)

/-- **Lipshitz (`J. Algebra` '88) Multivariate Diagonal Theorem (`lipshitz_diagonal_dfinite`):**
Over any `[Field K] [CharZero K]` and any constant dimension `k + 1`, the full diagonal
`fullDiag F = ∑_{n ≥ 0} F_{n, …, n} t^n` of any multivariate `D`-finite formal power series `F`
is univariate `D`-finite (`IsDFinitePowerSeries`) and therefore `P`-recursive. -/
theorem lipshitz_diagonal_dfinite {k : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : MvPowerSeries (Fin (k + 1)) K) (hdf : IsMvDFinite F) :
    IsDFinitePowerSeries (fullDiag F) :=
  lipshitz_diagonal_mvTheta k F (isMvDFinite_implies_mvThetaDFinite F hdf)

/-! ## Section 3: MacMahon Master Theorem Re-Exports (`PNP.MacMahonMasterVNPChasmCore`) -/

export PNP.MacMahonMasterVNPChasmCore
  (macMahonExpr macMahonFamily macMahon_in_vp diagMask macMahon_coeff_prod_eq_perm
   macMahon_det_inv_diag_coeff_eq_perm permanentFamily_eval_eq_matrix_permanent
   witness_macMahon_decide)

end PNP.LipshitzDiagonalAndMacMahonVNPChasm
