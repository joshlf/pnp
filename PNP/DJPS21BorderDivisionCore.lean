/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DJPS21DivisionEliminationCore
import PNP.StrassenHomogenizationCore
import PNP.SchwartzZippelAndPITCore
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# DJPS '21 Multivariate Division Elimination & Border Division Elimination

This module builds the second layer of our zero-black-box formalization of Pranjal Dutta,
Gorav Jindal, Anurag Pandey, and Amit Sinhababu, *"Arithmetic Circuit Complexity of Division and
Truncation"*, *CCC 2021*, LIPIcs Vol. 200, Art. 25, pp. 25:1–25:36
(`https://doi.org/10.4230/LIPIcs.CCC.2021.25`; ECCC `TR21-072`,
`https://eccc.weizmann.ac.il/report/2021/072/`).

## Contents

1. **Monic Shear Transformation (`Lemma 68`), `Theorem 18`, `Remark 19`, & `𝔽_2` Sharpness
   (`Section 1`):**
   - Defines the invertible linear shear `monicShearEquiv α` sending `x_j ↦ x_j + α_j x_m`
     (`j < m`) and `x_m ↦ x_m`, together with its exact `3 * m + 1`-gate circuit compiler
     `applyMonicShearCircuit`.
   - Proves `finLastEquiv_monicShear_deg_and_top_coeff`, `topDegLeadingPoly_ne_zero`, and
     `djps21_lemma68_monic_transformation` via `SchwartzZippelPIT.schwartz_zippel_nonzero_point_exists`.
   - Proves **`djps21_theorem18_multivariate_div_elim`** (`O((s_1 + s_2 + m)(d + 1)^2)` over any
     field with `|S| > d`, plus infinite-field corollary), **`djps21_remark19_constant_free_monic_div`**
     and **`djps21_remark19_bounded_int_shear`** (constant-free monic division and bounded `{0..d}`
     integer shear over `ℤ`), and the sharp **`𝔽_2` obstruction** (`djps21_f2_monic_obstruction`)
     on `x_0^2 + x_0 x_1` over `ZMod 2` vs. `ZMod 3`.
2. **Local Ring `F[ε]_{(ε)}`, Border Complexity (`Definitions 20–21`), & `Lemma 62` (`Section 2`):**
   - Constructs `localRingAtZero F : Subring (RatFunc F)` with evaluation homomorphism
     `evalAtZeroHom F : localRingAtZero F →+* F`, polynomial embedding `polyToLocalRing F`, and
     unit inversion `localRingAtZero_isUnit_of_eval_ne_zero`.
   - Defines `HasBorderSizeLe` (regular `F[ε]_{(ε)}` border circuits) and `HasPolyBorderSizeLe`
     (`F[ε]` polynomial border circuits), proving `HasPolyBorderSizeLe.toHasBorderSizeLe`.
   - Proves `djps21_lemma62_homog_trunc` (`Hom_{≤ d}` truncation in `≤ (d + 1)^2 * s + d` gates)
     and homomorphism commutativity `homogTrunc_map`.
3. **Naive Monicity Counterexample & Repaired `Theorem 22` (`Section 3`):**
   - Exhibits `djps21_border_naive_monicity_counterexample` (`(x_0^2 + x_0 x_1) + ε x_0`),
     showing that lower-degree error coefficients `h_j` cannot be made degree-`d` monic under any
     linear shear.
   - Proves the repaired **`djps21_theorem22_border_division_elimination`** directly over
     `localRingAtZero F`: requiring ONLY `|S| > d` (independent of error degree `e`), `c_d(ε)` is
     already a unit in `F[ε]_{(ε)}`, yielding
     `L̲(f) ≤ 10 * (s_1 + (d + 1)^2 * s_2 + d + 6 * m + 5) * (d + 1)^2 + 3 * m + 3`
     (`O(s_1 (d + 1)^2 + s_2 (d + 1)^4 + m (d + 1)^2)`), together with infinite-field and
     `F[ε]`-input corollaries.
4. **Kronecker Permanent Reduction (`Lemma 69`, `Section 4`):**
   - Formalizes `permPolyFin R n`, `kroneckerPermPoly R n`, `kroneckerPermPoly_homogComp`,
     `kroneckerPermPoly_circuit`, and **`djps21_lemma69_kronecker_hom_trunc`** (`VP = VNP`
     consequence of fast homogeneous truncation).
5. **Constant-Free Integer SLPs (`Definitions 28, 33–34`, `Section 5`):**
   - Defines `IntSLPGate`, `IntSLP`, `HasIntSLPSizeLe` (`τ`), `HasUltimateIntSLPSizeLe` (`τ_1`),
     closure properties, and constant-free univariate evaluation compilation
     (`hasIntSLPSizeLe_of_constFree_circuit_eval_one`).
6. **Division-SLP Elimination (`Prop 58`), Rational Comparison (`Lemma 59`), & `PosSLP`
   Reduction for `x^d ∣ f` (`Theorem 60`) (`Section 6`):**
   - Defines `DivIntSLPGate`, `DivIntSLP` (with nonzero-denominator well-formedness), and `isPosSLP`.
   - Proves **`djps21_proposition58_div_slp_to_pair`** (exact `6 * P.size` division-free numerator/denominator
     compilation) and **`djps21_lemma59_rational_cmp_posslp`** (sign-safe `6 * P1.size + 6 * P2.size + 5`
     single-query `PosSLP` comparator via `(a * q - p * b) * (b * q) > 0`, repairing the paper's sign slip).
   - Proves `sumAbsCoeff_constFree_circuit_le` (`≤ 2 ^ (2 ^ C.size)`), **`djps21_theorem60_m0_witness`**
     (explicit `f = 1 + X`, `d = 2`, `M = 9` counterexample to the paper's "least positive integer" slip),
     **`djps21_theorem60_xd_divisibility_threshold`**, and **`djps21_theorem60_xd_divisibility_posslp`**
     (1-query `PosSLP` reduction of `x^d ∣ f`).
-/

namespace PNP.DJPS21BorderDivisionCore

open scoped BigOperators
open MvPolynomial
open PNP.StrassenHomogenizationCore
open PNP.DJPS21DivisionEliminationCore

/-! ## Section 1: Monic Shear Transformation (`Lemma 68`), `Theorem 18`, `Remark 19`, & `𝔽_2` Sharpness -/

/-- Variable image of the monic shear `τ_α`: maps `x_j ↦ x_j + α_j x_m` for `j < m` and
`x_m ↦ x_m`. -/
noncomputable def monicShearVar {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R) :
    Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
  Fin.lastCases (MvPolynomial.X (Fin.last m))
    (fun j => MvPolynomial.X j.castSucc + MvPolynomial.C (α j) * MvPolynomial.X (Fin.last m))

/-- Endomorphism on `MvPolynomial (Fin (m + 1)) R` induced by `monicShearVar α`. -/
noncomputable def monicShearHom {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R) :
    MvPolynomial (Fin (m + 1)) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.aeval (monicShearVar α)

/-- Composing `monicShearHom (-α)` after `monicShearHom α` is the identity. -/
theorem monicShearHom_comp_neg {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R) :
    (monicShearHom (-α)).comp (monicShearHom α) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp [monicShearHom, monicShearVar]
  · intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, monicShearHom, MvPolynomial.aeval_X,
      monicShearVar, Fin.lastCases_castSucc, map_add, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Fin.lastCases_last, Pi.neg_apply, map_neg]
    ring

/-- Invertible monic shear `R`-algebra automorphism `τ_α` on `MvPolynomial (Fin (m + 1)) R`. -/
noncomputable def monicShearEquiv {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R) :
    MvPolynomial (Fin (m + 1)) R ≃ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  AlgEquiv.ofAlgHom (monicShearHom α) (monicShearHom (-α))
    (by simpa using monicShearHom_comp_neg (-α))
    (monicShearHom_comp_neg α)

/-- `monicShearEquiv α` fixes `X (Fin.last m)`. -/
@[simp] theorem monicShearEquiv_X_last {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R) :
    monicShearEquiv α (MvPolynomial.X (Fin.last m)) = MvPolynomial.X (Fin.last m) := by
  simp [monicShearEquiv, monicShearHom, monicShearVar]

/-- `monicShearEquiv α` sends `X j.castSucc` to `X j.castSucc + C (α j) * X (Fin.last m)`. -/
@[simp] theorem monicShearEquiv_X_castSucc {R : Type*} [CommRing R] {m : Nat}
    (α : Fin m → R) (j : Fin m) :
    monicShearEquiv α (MvPolynomial.X j.castSucc) =
      MvPolynomial.X j.castSucc + MvPolynomial.C (α j) * MvPolynomial.X (Fin.last m) := by
  simp [monicShearEquiv, monicShearHom, monicShearVar]

/-- `monicShearEquiv α` fixes scalar constants `C c`. -/
@[simp] theorem monicShearEquiv_C {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R) (c : R) :
    monicShearEquiv α (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [monicShearEquiv, monicShearHom]

/-- Inverse of `monicShearEquiv α` equals `monicShearEquiv (-α)`. -/
theorem monicShearEquiv_symm_eq {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R)
    (p : MvPolynomial (Fin (m + 1)) R) :
    (monicShearEquiv α).symm p = monicShearEquiv (-α) p := rfl

/-- `monicShearEquiv` commutes with coefficient-ring homomorphisms `φ : R →+* S`. -/
theorem monicShearEquiv_map {R S : Type*} [CommRing R] [CommRing S] {m : Nat}
    (φ : R →+* S) (α : Fin m → R) (p : MvPolynomial (Fin (m + 1)) R) :
    MvPolynomial.map φ (monicShearEquiv α p) =
      monicShearEquiv (fun j => φ (α j)) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.map_X, map_mul]
    congr 1
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

/-- Top-degree leading-coefficient polynomial `p_d(x_0, ..., x_{m-1}, 1)` in `m` variables. -/
noncomputable def topDegLeadingPoly {R : Type*} [CommSemiring R] {m : Nat}
    (p : MvPolynomial (Fin (m + 1)) R) : MvPolynomial (Fin m) R :=
  MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) R) MvPolynomial.X)
    (homogComp p.totalDegree p)

-- Project an exponent vector on `Fin (m + 1)` to its first `m` coordinates.
private noncomputable def projCastSuccExp {m : Nat} (e : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin m => e j.castSucc)

private theorem projCastSuccExp_apply {m : Nat} (e : Fin (m + 1) →₀ ℕ) (j : Fin m) :
    projCastSuccExp e j = e j.castSucc := rfl

private theorem aeval_lastOne_monomial {R : Type*} [CommSemiring R] {m : Nat}
    (e : Fin (m + 1) →₀ ℕ) (c : R) :
    MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) R) MvPolynomial.X)
      (MvPolynomial.monomial e c) = MvPolynomial.monomial (projCastSuccExp e) c := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- `topDegLeadingPoly p` has total degree at most `p.totalDegree`. -/
theorem topDegLeadingPoly_totalDegree_le {R : Type*} [CommSemiring R] {m : Nat}
    (p : MvPolynomial (Fin (m + 1)) R) :
    (topDegLeadingPoly p).totalDegree ≤ p.totalDegree := by
  unfold topDegLeadingPoly
  set q := homogComp p.totalDegree p
  rw [MvPolynomial.as_sum q, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
  rw [aeval_lastOne_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have heq : e.sum (fun _ v => v) = p.totalDegree := by
    have hcoeff : q.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [show q = MvPolynomial.homogeneousComponent p.totalDegree p from rfl,
      MvPolynomial.coeff_homogeneousComponent] at hcoeff
    by_cases hdeg : e.degree = p.totalDegree
    · exact hdeg
    · simp [hdeg] at hcoeff
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← heq,
    Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
  exact Nat.le_add_right _ _

/-- If `p ≠ 0`, then `topDegLeadingPoly p ≠ 0` (the map `e ↦ e ∘ castSucc` is injective on
monomials of fixed total degree `d = p.totalDegree`). -/
theorem topDegLeadingPoly_ne_zero {R : Type*} [CommSemiring R] {m : Nat}
    {p : MvPolynomial (Fin (m + 1)) R} (hp : p ≠ 0) :
    topDegLeadingPoly p ≠ 0 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨e₀, he₀, hdeg₀⟩ := Finset.exists_mem_eq_sup p.support hne (fun e => e.sum fun _ v => v)
  have he₀Deg : e₀.degree = p.totalDegree := hdeg₀.symm
  have hp₀ : p.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
  intro hzero
  have hc0 : (topDegLeadingPoly p).coeff (projCastSuccExp e₀) = 0 := by rw [hzero]; simp
  unfold topDegLeadingPoly at hc0
  set q := homogComp p.totalDegree p
  rw [MvPolynomial.as_sum q, map_sum, MvPolynomial.coeff_sum] at hc0
  have he₀q : e₀ ∈ q.support := by
    rw [MvPolynomial.mem_support_iff]
    show (MvPolynomial.homogeneousComponent p.totalDegree p).coeff e₀ ≠ 0
    rw [MvPolynomial.coeff_homogeneousComponent]
    simp only [he₀Deg, ↓reduceIte]
    exact hp₀
  have hsum : (∑ e ∈ q.support,
      (MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) R) MvPolynomial.X)
        (MvPolynomial.monomial e (q.coeff e))).coeff (projCastSuccExp e₀)) = q.coeff e₀ := by
    rw [Finset.sum_eq_single e₀]
    · rw [aeval_lastOne_monomial, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
    · intro e he hne'
      rw [aeval_lastOne_monomial, MvPolynomial.coeff_monomial]
      have hprojNe : projCastSuccExp e ≠ projCastSuccExp e₀ := by
        intro hpeq
        apply hne'
        have heDeg : e.degree = p.totalDegree := by
          have hc := MvPolynomial.mem_support_iff.mp he
          change (MvPolynomial.homogeneousComponent p.totalDegree p).coeff e ≠ 0 at hc
          rw [MvPolynomial.coeff_homogeneousComponent] at hc
          by_cases hd : e.degree = p.totalDegree
          · exact hd
          · simp [hd] at hc
        have hcast : ∀ j : Fin m, e j.castSucc = e₀ j.castSucc := fun j =>
          congrArg (fun f : Fin m →₀ ℕ => f j) hpeq
        have hsumEq : (∑ j : Fin m, e j.castSucc) + e (Fin.last m) =
            (∑ j : Fin m, e₀ j.castSucc) + e₀ (Fin.last m) := by
          rw [← Fin.sum_univ_castSucc, ← Fin.sum_univ_castSucc,
            ← Finsupp.sum_fintype e (fun _ v => v) (fun _ => rfl),
            ← Finsupp.sum_fintype e₀ (fun _ v => v) (fun _ => rfl)]
          exact heDeg.trans he₀Deg.symm
        have hsumCast : (∑ j : Fin m, e j.castSucc) = ∑ j : Fin m, e₀ j.castSucc :=
          Finset.sum_congr rfl fun j _ => hcast j
        have hlast : e (Fin.last m) = e₀ (Fin.last m) := by omega
        ext i
        exact Fin.lastCases hlast hcast i
      simp [hprojNe]
    · intro hnot; exact absurd he₀q hnot
  rw [hsum] at hc0
  exact MvPolynomial.mem_support_iff.mp he₀q hc0

/-- Top-coefficient formula for a product of two polynomials with bounded degrees. -/
private theorem poly_coeff_mul_of_natDegree_le {A : Type*} [CommSemiring A]
    {p q : Polynomial A} {m n : Nat} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b) (m + n),
    Finset.sum_eq_single m]
  · simp
  · intro a ha hne
    rw [Finset.mem_range] at ha
    by_cases hlt : m < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hlt), zero_mul]
    · have hgt : n < m + n - a := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Degree bound and top-coefficient formula for a finite product of polynomials. -/
private theorem poly_finset_prod_natDegree_and_coeff {A : Type*} [CommSemiring A] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial A) (n : ι → Nat)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hds, hcs⟩ := ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
    have hda : (f a).natDegree ≤ n a := hdeg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨(Polynomial.natDegree_mul_le (p := f a) (q := ∏ i ∈ s, f i)).trans
        (Nat.add_le_add hda hds), ?_⟩
    rw [poly_coeff_mul_of_natDegree_le hda hds, hcs]

/-- Degree bound and top-coefficient formula for a power `p ^ k` of a polynomial with
`p.natDegree ≤ 1`. -/
private theorem poly_pow_natDegree_and_coeff {A : Type*} [CommSemiring A]
    (p : Polynomial A) (hp : p.natDegree ≤ 1) (k : Nat) :
    (p ^ k).natDegree ≤ k ∧ (p ^ k).coeff k = (p.coeff 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine ⟨(Polynomial.natDegree_mul_le (p := p ^ k) (q := p)).trans (Nat.add_le_add ih.1 hp), ?_⟩
    rw [poly_coeff_mul_of_natDegree_le ih.1 hp, ih.2]

/-- Evaluating `topDegLeadingPoly p` at `α` agrees with evaluating `homogComp p.totalDegree p`
at `(α_0, ..., α_{m-1}, 1)`. -/
theorem eval_topDegLeadingPoly {R : Type*} [CommSemiring R] {m : Nat}
    (α : Fin m → R) (p : MvPolynomial (Fin (m + 1)) R) :
    MvPolynomial.eval α (topDegLeadingPoly p) =
      MvPolynomial.eval (Fin.lastCases 1 α) (homogComp p.totalDegree p) := by
  unfold topDegLeadingPoly
  set q := homogComp p.totalDegree p
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    congr 1
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

/-- **Key Monic-Shear Algebraic Identity (`finLastEquiv_monicShear_deg_and_top_coeff`):**
For ANY commutative ring `R`, ANY polynomial `p : MvPolynomial (Fin (m + 1)) R`, ANY bound
`d ≥ p.totalDegree`, and ANY shear vector `α : Fin m → R`:
1. `(finLastEquiv R m (monicShearEquiv α p)).natDegree ≤ d`, and
2. `(finLastEquiv R m (monicShearEquiv α p)).coeff d = MvPolynomial.C (eval (Fin.lastCases 1 α) (homogComp d p))`. -/
theorem finLastEquiv_monicShear_deg_and_top_coeff {R : Type*} [CommRing R] {m : Nat}
    (α : Fin m → R) (p : MvPolynomial (Fin (m + 1)) R) (d : Nat) (hd : p.totalDegree ≤ d) :
    (finLastEquiv R m (monicShearEquiv α p)).natDegree ≤ d ∧
    (finLastEquiv R m (monicShearEquiv α p)).coeff d =
      MvPolynomial.C (MvPolynomial.eval (Fin.lastCases 1 α) (homogComp d p)) := by
  have hmono : ∀ (e : Fin (m + 1) →₀ ℕ) (c : R), e.degree ≤ d →
      (finLastEquiv R m (monicShearEquiv α (MvPolynomial.monomial e c))).natDegree ≤ d ∧
      (finLastEquiv R m (monicShearEquiv α (MvPolynomial.monomial e c))).coeff d =
        if e.degree = d then MvPolynomial.C (c * ∏ j : Fin m, α j ^ e j.castSucc) else 0 := by
    intro e c he
    have hexp : finLastEquiv R m (monicShearEquiv α (MvPolynomial.monomial e c)) =
        Polynomial.C (MvPolynomial.C c) *
          (∏ j : Fin m,
            (Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X) ^
              e j.castSucc) * Polynomial.X ^ e (Fin.last m) := by
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, monicShearEquiv_C, finLastEquiv_C,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc, map_mul, map_mul,
        map_pow, map_pow, monicShearEquiv_X_last, finLastEquiv_X_last,
        map_prod (monicShearEquiv α), map_prod (finLastEquiv R m)]
      have hprod : (∏ j : Fin m, finLastEquiv R m (monicShearEquiv α (MvPolynomial.X j.castSucc ^ e j.castSucc))) =
          ∏ j : Fin m,
            (Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X) ^
              e j.castSucc := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow, map_pow, monicShearEquiv_X_castSucc, map_add, map_mul, finLastEquiv_X_castSucc,
          finLastEquiv_C, finLastEquiv_X_last]
      rw [hprod]
      ring
    set prodP : Polynomial (MvPolynomial (Fin m) R) :=
      ∏ j : Fin m,
        (Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X) ^
          e j.castSucc
    have hlin : ∀ j : Fin m,
        ((Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X) ^
          e j.castSucc).natDegree ≤ e j.castSucc ∧
        ((Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X) ^
          e j.castSucc).coeff (e j.castSucc) = MvPolynomial.C (α j) ^ e j.castSucc := by
      intro j
      have h1 : (Polynomial.C (MvPolynomial.X j) +
          Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      have hc1 : (Polynomial.C (MvPolynomial.X j) +
          Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X).coeff 1 = MvPolynomial.C (α j) := by
        simp [Polynomial.coeff_add, Polynomial.coeff_C]
      have hp := poly_pow_natDegree_and_coeff _ h1 (e j.castSucc)
      rwa [hc1] at hp
    obtain ⟨hprodDeg, hprodCoeff⟩ := poly_finset_prod_natDegree_and_coeff Finset.univ
      (fun j : Fin m =>
        (Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X) ^
          e j.castSucc)
      (fun j : Fin m => e j.castSucc) (fun j _ => (hlin j).1)
    have hsumDeg : (∑ j : Fin m, e j.castSucc) + e (Fin.last m) = e.degree := by
      rw [← Fin.sum_univ_castSucc]
      exact (Finsupp.sum_fintype e (fun _ v => v) (fun _ => rfl)).symm
    have hfullDeg : (finLastEquiv R m (monicShearEquiv α (MvPolynomial.monomial e c))).natDegree ≤
        e.degree := by
      rw [hexp, ← hsumDeg]
      refine (Polynomial.natDegree_mul_le (p := Polynomial.C (MvPolynomial.C c) * prodP)
        (q := Polynomial.X ^ e (Fin.last m))).trans ?_
      have h1 := (Polynomial.natDegree_C_mul_le (MvPolynomial.C c) prodP).trans hprodDeg
      have h2 := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin m) R) (e (Fin.last m))
      omega
    refine ⟨hfullDeg.trans he, ?_⟩
    by_cases hdeq : e.degree = d
    · simp only [hdeq, ↓reduceIte]
      rw [hexp, ← hdeq, ← hsumDeg, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, hprodCoeff]
      have hprodC : (∏ j : Fin m,
          ((Polynomial.C (MvPolynomial.X j) + Polynomial.C (MvPolynomial.C (α j)) * Polynomial.X) ^
            e j.castSucc).coeff (e j.castSucc)) =
          MvPolynomial.C (∏ j : Fin m, α j ^ e j.castSucc) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [(hlin j).2, map_pow]
      rw [hprodC, map_mul]
    · simp only [hdeq, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hfullDeg (by omega))
  rw [MvPolynomial.as_sum p, map_sum, map_sum]
  refine ⟨?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
    have heLe : e.degree ≤ d :=
      (Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ => s.sum fun _ v => v) he).trans hd
    exact (hmono e (p.coeff e) heLe).1
  · rw [Polynomial.finsetSum_coeff]
    have hcomp : homogComp d (∑ e ∈ p.support, MvPolynomial.monomial e (p.coeff e)) =
        ∑ e ∈ p.support, if e.degree = d then MvPolynomial.monomial e (p.coeff e) else 0 := by
      ext s
      rw [MvPolynomial.coeff_sum]
      show (MvPolynomial.homogeneousComponent d _).coeff s = _
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
      by_cases hs : s.degree = d
      · simp only [hs, ↓reduceIte]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hes : e = s
        · subst hes; simp [hs]
        · by_cases hed : e.degree = d <;> simp [hed, MvPolynomial.coeff_monomial, hes]
      · simp only [hs, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hed : e.degree = d
        · have hne : e ≠ s := by intro h; subst h; exact hs hed
          simp [hed, MvPolynomial.coeff_monomial, hne]
        · simp [hed]
    rw [hcomp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heLe : e.degree ≤ d :=
      (Finset.le_sup (f := fun s : Fin (m + 1) →₀ ℕ => s.sum fun _ v => v) he).trans hd
    rw [(hmono e (p.coeff e) heLe).2]
    by_cases hed : e.degree = d
    · simp only [hed, ↓reduceIte, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, one_pow, mul_one]
    · simp [hed]

/-- Prefix gates of length `1 + 3 * m` preparing `x_m`, `α_j`, `α_j * x_m`, and `x_j` for each
`j < m`. -/
def monicShearPrefix {R : Type*} {m : Nat} (α : Fin m → R) : List (ArithGate R (m + 1)) :=
  [.var (Fin.last m)] ++
    (List.finRange m).flatMap fun j =>
      [.const (α j), .mul (1 + 3 * j.val) 0, .var j.castSucc]

/-- Remap a single gate of `C` to read sheared inputs `x_j + α_j x_m` from `monicShearPrefix α`. -/
def remapShearGate {R : Type*} (m : Nat) : ArithGate R (m + 1) → ArithGate R (m + 1)
  | .const c => .const c
  | .var i => Fin.lastCases (.var (Fin.last m))
      (fun j => .add (3 + 3 * j.val) (2 + 3 * j.val)) i
  | .add u v => .add (u + (1 + 3 * m)) (v + (1 + 3 * m))
  | .sub u v => .sub (u + (1 + 3 * m)) (v + (1 + 3 * m))
  | .mul u v => .mul (u + (1 + 3 * m)) (v + (1 + 3 * m))

/-- Circuit compiler for the monic shear `monicShearEquiv α`: adds exactly `3 * m + 1` gates. -/
def applyMonicShearCircuit {R : Type*} {m : Nat} (α : Fin m → R)
    (C : ArithCircuit R (m + 1)) : ArithCircuit R (m + 1) :=
  { gates := monicShearPrefix α ++ C.gates.map (remapShearGate m)
    out := C.out + (1 + 3 * m) }

/-- Length of `monicShearPrefix α` is `1 + 3 * m`. -/
private theorem monicShearPrefix_length {R : Type*} {m : Nat} (α : Fin m → R) :
    (monicShearPrefix α).length = 1 + 3 * m := by
  unfold monicShearPrefix
  rw [List.length_append, List.length_singleton, List.length_flatMap]
  have hmap : ((List.finRange m).map fun j : Fin m =>
      ([ArithGate.const (α j), ArithGate.mul (1 + 3 * j.val) 0,
        ArithGate.var j.castSucc] : List (ArithGate R (m + 1))).length) =
      List.replicate m 3 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]; omega

/-- Validity and evaluation of `monicShearPrefix α`. -/
private theorem monicShearPrefix_spec {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R) :
    arithGatesValid 0 (monicShearPrefix α) = true ∧
    (evalArithGates MvPolynomial.C MvPolynomial.X [] (monicShearPrefix α)).getD 0 0 =
      MvPolynomial.X (Fin.last m) ∧
    (∀ j : Fin m,
      (evalArithGates MvPolynomial.C MvPolynomial.X [] (monicShearPrefix α)).getD
          (2 + 3 * j.val) 0 = MvPolynomial.C (α j) * MvPolynomial.X (Fin.last m) ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] (monicShearPrefix α)).getD
          (3 + 3 * j.val) 0 = MvPolynomial.X j.castSucc) := by
  have htake : ∀ (k : Nat) (hk : k ≤ m),
      let pref := [.var (Fin.last m)] ++ ((List.finRange m).take k).flatMap fun j : Fin m =>
        ([ArithGate.const (α j), ArithGate.mul (1 + 3 * j.val) 0,
          ArithGate.var j.castSucc] : List (ArithGate R (m + 1)))
      pref.length = 1 + 3 * k ∧
      arithGatesValid 0 pref = true ∧
      (evalArithGates MvPolynomial.C MvPolynomial.X [] pref).getD 0 0 =
        MvPolynomial.X (Fin.last m) ∧
      (∀ (j : Fin m), j.val < k →
        (evalArithGates MvPolynomial.C MvPolynomial.X [] pref).getD (2 + 3 * j.val) 0 =
          MvPolynomial.C (α j) * MvPolynomial.X (Fin.last m) ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] pref).getD (3 + 3 * j.val) 0 =
          MvPolynomial.X j.castSucc) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp, by simp [arithGatesValid, ArithGate.valid], rfl, fun _ h => nomatch h⟩
    | succ k ih =>
      intro hk
      obtain ⟨hlen, hval, h0Ev, hinv⟩ := ih (Nat.le_of_succ_le hk)
      set pref₀ : List (ArithGate R (m + 1)) :=
        [.var (Fin.last m)] ++ ((List.finRange m).take k).flatMap fun j : Fin m =>
          [.const (α j), .mul (1 + 3 * j.val) 0, .var j.castSucc]
      set jk : Fin m := ⟨k, hk⟩
      set blk : List (ArithGate R (m + 1)) :=
        [.const (α jk), .mul (1 + 3 * k) 0, .var jk.castSucc]
      have htakeSucc : ((List.finRange m).take (k + 1)) =
          ((List.finRange m).take k) ++ [jk] := by
        rw [List.take_succ_eq_append_getElem (by simp; exact hk)]
        simp [jk]
      have hprefEq : ([.var (Fin.last m)] ++ ((List.finRange m).take (k + 1)).flatMap
            fun j : Fin m => ([.const (α j), .mul (1 + 3 * j.val) 0, .var j.castSucc] :
              List (ArithGate R (m + 1)))) = pref₀ ++ blk := by
        rw [htakeSucc, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
      rw [hprefEq]
      have hL : (evalArithGates MvPolynomial.C MvPolynomial.X [] pref₀).length = 1 + 3 * k := by
        rw [evalArithGates_length, List.length_nil, Nat.zero_add, hlen]
      have hprefGet : ∀ w < pref₀.length,
          (evalArithGates MvPolynomial.C MvPolynomial.X [] (pref₀ ++ blk)).getD w 0 =
            (evalArithGates MvPolynomial.C MvPolynomial.X [] pref₀).getD w 0 := fun w hw => by
        rw [evalArithGates_append,
          evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
      refine ⟨by simp [blk, hlen]; omega, ?_, ?_, ?_⟩
      · rw [arithGatesValid_append, hval, Bool.true_and, Nat.zero_add, hlen]
        simp only [blk, arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, ⟨by omega, by omega⟩, trivial, trivial⟩
      · rw [hprefGet 0 (by omega), h0Ev]
      · intro j hj
        by_cases hjk : j.val < k
        · obtain ⟨h2, h3⟩ := hinv j hjk
          exact ⟨by rw [hprefGet _ (by omega), h2], by rw [hprefGet _ (by omega), h3]⟩
        · have hjeq : j = jk := Fin.ext (show j.val = k by omega)
          subst hjeq
          set vals₀ := evalArithGates MvPolynomial.C MvPolynomial.X [] pref₀
          have hget0 : (vals₀ ++ [MvPolynomial.C (α jk)]).getD 0 0 =
              MvPolynomial.X (Fin.last m) := by
            rw [getD_append_left vals₀ _ 0 0 (by omega), h0Ev]
          have hget1 : (vals₀ ++ [MvPolynomial.C (α jk)]).getD (1 + 3 * k) 0 =
              MvPolynomial.C (α jk) := by
            rw [getD_append_right vals₀ _ (1 + 3 * k) 0 (by omega), hL, Nat.sub_self]; rfl
          constructor
          · rw [evalArithGates_append]
            simp only [blk, evalArithGates, evalArithGate, List.append_assoc]
            rw [hget0, hget1, getD_append_right vals₀ _ (2 + 3 * k) 0 (by omega), hL,
              show 2 + 3 * k - (1 + 3 * k) = 1 by omega]; rfl
          · rw [evalArithGates_append]
            simp only [blk, evalArithGates, evalArithGate, List.append_assoc]
            rw [getD_append_right vals₀ _ (3 + 3 * k) 0 (by omega), hL,
              show 3 + 3 * k - (1 + 3 * k) = 2 by omega]; rfl
  obtain ⟨_, hval, h0Ev, hinv⟩ := htake m le_rfl
  have hfull : (List.finRange m).take m = List.finRange m := by
    rw [List.take_of_length_le (by simp)]
  rw [hfull] at hval h0Ev hinv
  exact ⟨hval, h0Ev, fun j => hinv j j.isLt⟩

/-- Full specification of `applyMonicShearCircuit`: well-formed, size `C.size + 3 * m + 1`, and
computes `monicShearEquiv α C.toMvPoly` identically. -/
theorem applyMonicShearCircuit_spec {R : Type*} [CommRing R] {m : Nat} (α : Fin m → R)
    (C : ArithCircuit R (m + 1)) (hWF : C.WellFormed = true) :
    (applyMonicShearCircuit α C).WellFormed = true ∧
    (applyMonicShearCircuit α C).size = C.size + 3 * m + 1 ∧
    (applyMonicShearCircuit α C).toMvPoly = monicShearEquiv α C.toMvPoly := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  obtain ⟨hprefVal, _, hprefEv⟩ := monicShearPrefix_spec α
  have hprefLen := monicShearPrefix_length α
  have hremapVal : ∀ (idx : Nat) (gs : List (ArithGate R (m + 1))),
      arithGatesValid idx gs = true →
      arithGatesValid (idx + (1 + 3 * m)) (gs.map (remapShearGate m)) = true := by
    intro idx gs
    induction gs generalizing idx with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro h
      simp only [arithGatesValid, Bool.and_eq_true] at h
      simp only [List.map_cons, arithGatesValid, Bool.and_eq_true]
      refine ⟨?_, by rw [show idx + (1 + 3 * m) + 1 = (idx + 1) + (1 + 3 * m) by omega]; exact ih _ h.2⟩
      cases g with
      | const _ => rfl
      | var i =>
        refine Fin.lastCases (by simp [remapShearGate, ArithGate.valid]) (fun j => ?_) i
        simp only [remapShearGate, Fin.lastCases_castSucc, ArithGate.valid, Bool.and_eq_true,
          decide_eq_true_eq]
        have hj := j.isLt
        omega
      | add u v | sub u v | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [remapShearGate, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        omega
  have hremapEv : ∀ (pref : List (MvPolynomial (Fin (m + 1)) R)) (gs : List (ArithGate R (m + 1))),
      evalArithGates MvPolynomial.C MvPolynomial.X
        (evalArithGates MvPolynomial.C MvPolynomial.X [] (monicShearPrefix α) ++ pref)
        (gs.map (remapShearGate m)) =
        evalArithGates MvPolynomial.C MvPolynomial.X [] (monicShearPrefix α) ++
          evalArithGates MvPolynomial.C (monicShearVar α) pref gs := by
    intro pref gs
    set base := evalArithGates MvPolynomial.C MvPolynomial.X [] (monicShearPrefix α)
    have hbaseLen : base.length = 1 + 3 * m := by
      rw [evalArithGates_length, List.length_nil, Nat.zero_add, hprefLen]
    induction gs generalizing pref with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalArithGates]
      have hg : evalArithGate MvPolynomial.C MvPolynomial.X (base ++ pref) (remapShearGate m g) =
          evalArithGate MvPolynomial.C (monicShearVar α) pref g := by
        cases g with
        | const _ => rfl
        | var i =>
          refine Fin.lastCases ?_ ?_ i
          · simp [remapShearGate, evalArithGate, monicShearVar]
          · intro j
            simp only [remapShearGate, Fin.lastCases_castSucc, evalArithGate, monicShearVar]
            have hj := j.isLt
            rw [getD_append_left base pref (3 + 3 * j.val) 0 (by omega),
              getD_append_left base pref (2 + 3 * j.val) 0 (by omega),
              (hprefEv j).2, (hprefEv j).1]
        | add u v | sub u v | mul u v =>
          simp only [remapShearGate, evalArithGate,
            getD_append_right base pref (u + (1 + 3 * m)) 0 (by omega),
            getD_append_right base pref (v + (1 + 3 * m)) 0 (by omega), hbaseLen, Nat.add_sub_cancel]
      rw [hg, List.append_assoc]
      exact ih _
  refine ⟨?_, ?_, ?_⟩
  · simp only [applyMonicShearCircuit, ArithCircuit.WellFormed, Bool.and_eq_true,
      decide_eq_true_eq, arithGatesValid_append, hprefVal, Bool.true_and, Nat.zero_add,
      hprefLen, List.length_append, List.length_map]
    exact ⟨by simpa using hremapVal 0 C.gates hWF.1, by omega⟩
  · simp only [applyMonicShearCircuit, ArithCircuit.size, List.length_append, hprefLen,
      List.length_map]; omega
  · unfold applyMonicShearCircuit ArithCircuit.toMvPoly ArithCircuit.evalRing
    dsimp only
    rw [evalArithGates_append]
    have hspec := hremapEv [] C.gates
    simp only [List.append_nil] at hspec
    rw [hspec]
    have hbaseLen : (evalArithGates MvPolynomial.C MvPolynomial.X [] (monicShearPrefix α)).length =
        1 + 3 * m := by rw [evalArithGates_length, List.length_nil, Nat.zero_add, hprefLen]
    rw [getD_append_right _ _ (C.out + (1 + 3 * m)) 0 (by omega), hbaseLen, Nat.add_sub_cancel]
    have hmap := map_evalArithGates (monicShearEquiv α).toRingHom MvPolynomial.C MvPolynomial.X []
      C.gates
    simp only [List.map_nil] at hmap
    have hcomp : evalArithGates (fun c => (monicShearEquiv α).toRingHom (MvPolynomial.C c))
        (fun i => (monicShearEquiv α).toRingHom (MvPolynomial.X i)) [] C.gates =
        evalArithGates MvPolynomial.C (monicShearVar α) [] C.gates := by
      congr 1
      · funext c; exact monicShearEquiv_C α c
      · funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [monicShearVar, Fin.lastCases_last]; exact monicShearEquiv_X_last α
        · intro j; simp only [monicShearVar, Fin.lastCases_castSucc]; exact monicShearEquiv_X_castSucc α j
    rw [← hcomp, ← hmap, list_map_getD_lt _ _ C.out 0 0 (by simp [evalArithGates_length]; exact hWF.2)]
    rfl

/-- Scale a circuit's output polynomial by a scalar `c : R` using 2 additional gates. -/
def scaleCircuit {R : Type*} {n : Nat} (c : R) (C : ArithCircuit R n) : ArithCircuit R n :=
  { gates := C.gates ++ [.const c, .mul C.gates.length C.out]
    out := C.gates.length + 1 }

/-- Specification of `scaleCircuit`: well-formed, size `C.size + 2`, computes `C c * C.toMvPoly`. -/
theorem scaleCircuit_spec {R : Type*} [CommRing R] {n : Nat} (c : R) (C : ArithCircuit R n)
    (hWF : C.WellFormed = true) :
    (scaleCircuit c C).WellFormed = true ∧
    (scaleCircuit c C).size = C.size + 2 ∧
    (scaleCircuit c C).toMvPoly = MvPolynomial.C c * C.toMvPoly := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  refine ⟨?_, by simp [scaleCircuit, ArithCircuit.size], ?_⟩
  · simp only [scaleCircuit, ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      arithGatesValid_append, hWF.1, Bool.true_and, Nat.zero_add, List.length_append,
      List.length_cons, List.length_nil]
    refine ⟨?_, by omega⟩
    simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨trivial, ⟨by omega, by omega⟩, trivial⟩
  · unfold scaleCircuit ArithCircuit.toMvPoly ArithCircuit.evalRing
    dsimp only
    rw [evalArithGates_append]
    set vals := evalArithGates MvPolynomial.C MvPolynomial.X [] C.gates
    have hL : vals.length = C.gates.length := by simp [vals, evalArithGates_length]
    simp only [evalArithGates, evalArithGate, List.append_assoc]
    rw [getD_append_right vals _ (C.gates.length + 1) 0 (by omega), hL,
      show C.gates.length + 1 - C.gates.length = 1 by omega]
    simp only [List.singleton_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [getD_append_right vals _ C.gates.length 0 (by omega), hL, Nat.sub_self,
      List.getD_cons_zero, getD_append_left vals _ C.out 0 (by omega)]

/-- **DJPS '21 Lemma 68 (Monic Transformation over Integral Domains):**
Over any integral domain `R : Type` and any finite subset `S : Finset R` with `h.totalDegree < |S|`,
every nonzero `h : MvPolynomial (Fin (m + 1)) R` admits a shear vector `α ∈ S^m` such that
`τ_α(h)` has `x_m`-degree `d = h.totalDegree` and nonzero constant leading coefficient `c ∈ R \ {0}`. -/
theorem djps21_lemma68_monic_transformation {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {m : Nat} (h : MvPolynomial (Fin (m + 1)) R) (hh : h ≠ 0)
    {S : Finset R} (hS : h.totalDegree < S.card) :
    ∃ (α : Fin m → R) (c : R),
      (∀ j : Fin m, α j ∈ S) ∧
      c ≠ 0 ∧
      (finLastEquiv R m (monicShearEquiv α h)).natDegree = h.totalDegree ∧
      (finLastEquiv R m (monicShearEquiv α h)).coeff h.totalDegree = MvPolynomial.C c := by
  obtain ⟨α, hαMem, hαNz⟩ := PNP.SchwartzZippelPIT.schwartz_zippel_nonzero_point_exists
    (topDegLeadingPoly_ne_zero hh) (topDegLeadingPoly_totalDegree_le h) hS
  set c := MvPolynomial.eval α (topDegLeadingPoly h)
  obtain ⟨hdegLe, htopCoeff⟩ := finLastEquiv_monicShear_deg_and_top_coeff α h h.totalDegree le_rfl
  rw [← eval_topDegLeadingPoly α h] at htopCoeff
  have hcPolyNz : (MvPolynomial.C c : MvPolynomial (Fin m) R) ≠ 0 := by
    intro h0; exact hαNz (MvPolynomial.C_injective (Fin m) R (by simpa using h0))
  have hdegGe : h.totalDegree ≤ (finLastEquiv R m (monicShearEquiv α h)).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [htopCoeff]; exact hcPolyNz
  exact ⟨α, c, PNP.SchwartzZippelPIT.mem_gridPoints.mp hαMem, hαNz,
    le_antisymm hdegLe hdegGe, htopCoeff⟩

/-- **DJPS '21 Theorem 18 (Multivariate Division Elimination — Main Theorem):**
Over every field `F : Type` and every finite subset `S : Finset F` with `d < |S|` where
`d = h.totalDegree`, if `g = f * h` with `h ≠ 0`, `L(g) ≤ s_1`, and `L(h) ≤ s_2`, then `f` has a
well-formed division-free `ArithCircuit F (m + 1)` of size at most
`10 * (s_1 + s_2 + 6 * m + 5) * (d + 1)^2 + 3 * m + 3` (`O((s_1 + s_2 + m)(d + 1)^2)`). -/
theorem djps21_theorem18_multivariate_div_elim {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (Cg Ch : ArithCircuit F (m + 1)) (f : MvPolynomial (Fin (m + 1)) F)
    (hWFg : Cg.WellFormed = true) (hWFh : Ch.WellFormed = true)
    (hh : Ch.toMvPoly ≠ 0) (heq : Cg.toMvPoly = f * Ch.toMvPoly)
    {S : Finset F} (hS : Ch.toMvPoly.totalDegree < S.card) :
    let d := Ch.toMvPoly.totalDegree
    ∃ Cf : ArithCircuit F (m + 1),
      Cf.WellFormed = true ∧
      Cf.size ≤ 10 * (Cg.size + Ch.size + 6 * m + 5) * (d + 1) ^ 2 + 3 * m + 3 ∧
      Cf.toMvPoly = f := by
  set d := Ch.toMvPoly.totalDegree
  obtain ⟨α, c, _, hcNz, hdegEq, htopCoeff⟩ :=
    djps21_lemma68_monic_transformation Ch.toMvPoly hh hS
  set Cg' := applyMonicShearCircuit α Cg
  set Ch' := scaleCircuit c⁻¹ (applyMonicShearCircuit α Ch)
  obtain ⟨hWFg', hszg', hpolyg'⟩ := applyMonicShearCircuit_spec α Cg hWFg
  obtain ⟨hWFh0, hszh0, hpolyh0⟩ := applyMonicShearCircuit_spec α Ch hWFh
  obtain ⟨hWFh', hszh', hpolyh'⟩ := scaleCircuit_spec c⁻¹ (applyMonicShearCircuit α Ch) hWFh0
  set H := finLastEquiv F m Ch'.toMvPoly
  have hH_eq : H = Polynomial.C (MvPolynomial.C c⁻¹) * finLastEquiv F m (monicShearEquiv α Ch.toMvPoly) := by
    change finLastEquiv F m (scaleCircuit c⁻¹ (applyMonicShearCircuit α Ch)).toMvPoly = _
    rw [hpolyh', hpolyh0, map_mul, finLastEquiv_C]
  have hH_deg : H.natDegree = d := by
    rw [hH_eq]
    have hle : (Polynomial.C (MvPolynomial.C c⁻¹) *
        finLastEquiv F m (monicShearEquiv α Ch.toMvPoly)).natDegree ≤ d :=
      (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq hdegEq)
    have hge : d ≤ (Polynomial.C (MvPolynomial.C c⁻¹) *
        finLastEquiv F m (monicShearEquiv α Ch.toMvPoly)).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_C_mul, htopCoeff, ← map_mul, inv_mul_cancel₀ hcNz, map_one]
      exact one_ne_zero
    exact le_antisymm hle hge
  have hH_mon : H.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hH_deg, hH_eq, Polynomial.coeff_C_mul,
      htopCoeff, ← map_mul, inv_mul_cancel₀ hcNz, map_one]
  obtain ⟨Cq, _, hWFq, _, hszq, _, _, hpolyq, _⟩ :=
    djps21_lemma17_multivar_monic_div Cg' Ch' hWFg' hWFh' hH_mon
  set Cf := applyMonicShearCircuit (-α) (scaleCircuit c⁻¹ Cq)
  obtain ⟨hWFs, hszs, hpolys⟩ := scaleCircuit_spec c⁻¹ Cq hWFq
  obtain ⟨hWFf, hszf, hpolyf⟩ := applyMonicShearCircuit_spec (-α) (scaleCircuit c⁻¹ Cq) hWFs
  refine ⟨Cf, hWFf, ?_, ?_⟩
  · have h1 : Cq.size ≤ 10 * (Cg'.size + Ch'.size + 1) * (d + 1) ^ 2 := by
      rw [← hH_deg]; exact hszq
    have h2 : Cg'.size + Ch'.size + 1 = Cg.size + Ch.size + 6 * m + 5 := by
      dsimp only [Cg', Ch']; omega
    rw [h2] at h1
    dsimp only [Cf]; omega
  · have hdivEq : finLastEquiv F m Cg'.toMvPoly /ₘ H =
        Polynomial.C (MvPolynomial.C c) * finLastEquiv F m (monicShearEquiv α f) := by
      have hprod : finLastEquiv F m Cg'.toMvPoly =
          H * (Polynomial.C (MvPolynomial.C c) * finLastEquiv F m (monicShearEquiv α f)) := by
        rw [hpolyg', heq, map_mul, map_mul, hH_eq]
        have hcc : Polynomial.C (MvPolynomial.C c⁻¹) * Polynomial.C (MvPolynomial.C c) =
            (1 : Polynomial (MvPolynomial (Fin m) F)) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hcNz, map_one, map_one]
        calc finLastEquiv F m (monicShearEquiv α f) *
              finLastEquiv F m (monicShearEquiv α Ch.toMvPoly)
            = 1 * (finLastEquiv F m (monicShearEquiv α Ch.toMvPoly) *
                finLastEquiv F m (monicShearEquiv α f)) := by ring
          _ = (Polynomial.C (MvPolynomial.C c⁻¹) * Polynomial.C (MvPolynomial.C c)) *
                (finLastEquiv F m (monicShearEquiv α Ch.toMvPoly) *
                  finLastEquiv F m (monicShearEquiv α f)) := by rw [hcc]
          _ = _ := by ring
      rw [hprod, Polynomial.mul_divByMonic_cancel_left _ hH_mon]
    rw [hpolyf, hpolys, hpolyq, hdivEq, map_mul, map_mul, finLastEquiv_symm_C,
      MvPolynomial.rename_C, AlgEquiv.symm_apply_apply, map_mul, monicShearEquiv_C,
      monicShearEquiv_C, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcNz, map_one, one_mul,
      ← monicShearEquiv_symm_eq, AlgEquiv.symm_apply_apply]

/-- Infinite-field corollary of `djps21_theorem18_multivariate_div_elim`. -/
theorem djps21_theorem18_infinite_field {F : Type} [Field F] [Infinite F] [DecidableEq F] {m : Nat}
    (Cg Ch : ArithCircuit F (m + 1)) (f : MvPolynomial (Fin (m + 1)) F)
    (hWFg : Cg.WellFormed = true) (hWFh : Ch.WellFormed = true)
    (hh : Ch.toMvPoly ≠ 0) (heq : Cg.toMvPoly = f * Ch.toMvPoly) :
    let d := Ch.toMvPoly.totalDegree
    ∃ Cf : ArithCircuit F (m + 1),
      Cf.WellFormed = true ∧
      Cf.size ≤ 10 * (Cg.size + Ch.size + 6 * m + 5) * (d + 1) ^ 2 + 3 * m + 3 ∧
      Cf.toMvPoly = f := by
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq F (Ch.toMvPoly.totalDegree + 1)
  exact djps21_theorem18_multivariate_div_elim Cg Ch f hWFg hWFh hh heq (S := S) (by omega)

/-- **DJPS '21 Remark 19 (Part 1 — Constant-Free Monic Division Preservation):**
Over every commutative ring `R` (in particular `ℤ`), if `Cg` and `Ch` are constant-free circuits
with `h` monic in `x_m` of degree `d`, then both `g /ₘ h` and `g %ₘ h` admit constant-free
well-formed circuits of size `≤ 10 * (s_1 + s_2 + 1) * (d + 1)^2`. -/
theorem djps21_remark19_constant_free_monic_div {R : Type*} [CommRing R] {m : Nat}
    (Cg Ch : ArithCircuit R (m + 1))
    (hWFg : Cg.WellFormed = true) (hWFh : Ch.WellFormed = true)
    (hCFg : circuitIsConstFree Cg) (hCFh : circuitIsConstFree Ch)
    (hmon : (finLastEquiv R m Ch.toMvPoly).Monic) :
    let d := (finLastEquiv R m Ch.toMvPoly).natDegree
    ∃ (Cq Cr : ArithCircuit R (m + 1)),
      Cq.WellFormed = true ∧ Cr.WellFormed = true ∧
      circuitIsConstFree Cq ∧ circuitIsConstFree Cr ∧
      Cq.size ≤ 10 * (Cg.size + Ch.size + 1) * (d + 1) ^ 2 ∧
      Cr.size ≤ 10 * (Cg.size + Ch.size + 1) * (d + 1) ^ 2 ∧
      Cq.toMvPoly = (finLastEquiv R m).symm
        (finLastEquiv R m Cg.toMvPoly /ₘ finLastEquiv R m Ch.toMvPoly) ∧
      Cr.toMvPoly = (finLastEquiv R m).symm
        (finLastEquiv R m Cg.toMvPoly %ₘ finLastEquiv R m Ch.toMvPoly) := by
  obtain ⟨Cq, Cr, hWFq, hWFr, hszq, hszr, hcf, hq, hr⟩ :=
    djps21_lemma17_multivar_monic_div Cg Ch hWFg hWFh hmon
  exact ⟨Cq, Cr, hWFq, hWFr, (hcf hCFg hCFh).1, (hcf hCFg hCFh).2, hszq, hszr, hq, hr⟩

/-- **DJPS '21 Remark 19 (Part 2 — Bounded Integer Shear `{0, ..., d}^m`):**
For every nonzero `h : MvPolynomial (Fin (m + 1)) ℤ` of total degree `d`, there exists a shear
vector `α : Fin m → ℕ` with `∀ j, α j ≤ d` such that `τ_α(h)` has `x_m`-degree `d` and nonzero
integer leading coefficient `c ∈ ℤ \ {0}`. -/
theorem djps21_remark19_bounded_int_shear {m : Nat}
    (h : MvPolynomial (Fin (m + 1)) ℤ) (hh : h ≠ 0) :
    ∃ (α : Fin m → Nat) (c : ℤ),
      (∀ j : Fin m, α j ≤ h.totalDegree) ∧
      c ≠ 0 ∧
      (finLastEquiv ℤ m (monicShearEquiv (fun j => (α j : ℤ)) h)).natDegree = h.totalDegree ∧
      (finLastEquiv ℤ m (monicShearEquiv (fun j => (α j : ℤ)) h)).coeff h.totalDegree =
        MvPolynomial.C c := by
  let S := PNP.SchwartzZippelPIT.natCastGrid ℤ h.totalDegree
  have hScard : h.totalDegree < S.card := by
    rw [PNP.SchwartzZippelPIT.card_natCastGrid]; omega
  obtain ⟨αz, c, hαMem, hcNz, hdegEq, htop⟩ := djps21_lemma68_monic_transformation h hh hScard
  have hαNat : ∀ j : Fin m, ∃ k : Nat, k ≤ h.totalDegree ∧ (k : ℤ) = αz j := by
    intro j
    have hm := hαMem j
    simp only [S, PNP.SchwartzZippelPIT.natCastGrid, Finset.mem_image, Finset.mem_range] at hm
    obtain ⟨k, hk, hkeq⟩ := hm
    exact ⟨k, Nat.lt_succ_iff.mp hk, hkeq⟩
  choose α hαLe hαEq using hαNat
  have hfun : (fun j : Fin m => (α j : ℤ)) = αz := funext hαEq
  exact ⟨α, c, hαLe, hcNz, by rwa [hfun], by rwa [hfun]⟩

/-- Concrete degree-2 homogeneous polynomial `x_0^2 + x_0 x_1` exhibiting sharpness of `|F| > d`. -/
noncomputable def f2MonicObstructionPoly (R : Type*) [CommSemiring R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)

/-- **Sharp `𝔽_2` vs. `𝔽_3` Monic-Shear Obstruction (`djps21_f2_monic_obstruction`):**
1. Over `𝔽_2 = ZMod 2` (`|𝔽_2| = 2 = d`), `h = x_0^2 + x_0 x_1` is nonzero of `totalDegree = 2`,
   yet for EVERY shear `α : Fin 1 → ZMod 2`, the `x_1^2`-coefficient of `τ_α(h)` is `0`!
2. Over `𝔽_3 = ZMod 3` (`|𝔽_3| = 3 > 2`), the same polynomial at `α = fun _ => 1` has nonzero
   `x_1^2`-coefficient `2 ≠ 0` and `x_1`-degree `2`. -/
theorem djps21_f2_monic_obstruction :
    (f2MonicObstructionPoly (ZMod 2) ≠ 0 ∧
      (f2MonicObstructionPoly (ZMod 2)).totalDegree = 2 ∧
      (∀ α : Fin 1 → ZMod 2,
        (finLastEquiv (ZMod 2) 1 (monicShearEquiv α (f2MonicObstructionPoly (ZMod 2)))).coeff 2 =
          0)) ∧
    ((finLastEquiv (ZMod 3) 1
        (monicShearEquiv (fun _ : Fin 1 => (1 : ZMod 3)) (f2MonicObstructionPoly (ZMod 3)))).coeff 2 =
        MvPolynomial.C (2 : ZMod 3) ∧
      (2 : ZMod 3) ≠ 0) := by
  have hcoeff2 : ∀ (R : Type) [CommRing R] (α : Fin 1 → R),
      (finLastEquiv R 1 (monicShearEquiv α (f2MonicObstructionPoly R))).coeff 2 =
        MvPolynomial.C (α 0 ^ 2 + α 0) := by
    intro R _ α
    have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    unfold f2MonicObstructionPoly
    rw [h0, h1, map_add, map_pow, map_mul, monicShearEquiv_X_castSucc, monicShearEquiv_X_last,
      map_add, map_pow, map_mul, map_add, map_mul, finLastEquiv_X_castSucc, finLastEquiv_C,
      finLastEquiv_X_last]
    have hexpand : (Polynomial.C (MvPolynomial.X (0 : Fin 1)) +
          Polynomial.C (MvPolynomial.C (α 0)) * Polynomial.X) ^ 2 +
        (Polynomial.C (MvPolynomial.X (0 : Fin 1)) +
          Polynomial.C (MvPolynomial.C (α 0)) * Polynomial.X) * Polynomial.X =
        Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 2) +
          Polynomial.C ((2 * MvPolynomial.C (α 0) + 1) * MvPolynomial.X (0 : Fin 1)) * Polynomial.X +
          Polynomial.C (MvPolynomial.C (α 0 ^ 2 + α 0)) * Polynomial.X ^ 2 := by
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
      ring
    rw [hexpand, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  have hne2 : f2MonicObstructionPoly (ZMod 2) ≠ 0 := fun h0 => by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) => p.eval ![1, 0]) h0
    simp [f2MonicObstructionPoly] at hc
  have hdeg2 : (f2MonicObstructionPoly (ZMod 2)).totalDegree = 2 := by
    have hle : (f2MonicObstructionPoly (ZMod 2)).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_pow _ _).trans (by simp))
          ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    have hge : 2 ≤ (f2MonicObstructionPoly (ZMod 2)).totalDegree := by
      have hc : (f2MonicObstructionPoly (ZMod 2)).coeff (Finsupp.single 0 2) = 1 := by
        unfold f2MonicObstructionPoly
        rw [show (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (ZMod 2)).coeff (Finsupp.single 0 2) =
            (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).coeff (Finsupp.single 0 2) +
            (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
              MvPolynomial (Fin 2) (ZMod 2)).coeff (Finsupp.single 0 2) from
            (MvPolynomial.lcoeff (ZMod 2) (Finsupp.single 0 2)).map_add _ _,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          show MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ZMod 2) by
              simp [MvPolynomial.X], MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠
            Finsupp.single (0 : Fin 2) 2 := fun heq => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq; simp at this
        simp [hne]
      exact Finset.le_sup_of_le (MvPolynomial.mem_support_iff.mpr (by rw [hc]; decide)) (by simp)
    exact le_antisymm hle hge
  refine ⟨⟨hne2, hdeg2, fun α => ?_⟩, ?_, by decide⟩
  · rw [hcoeff2 (ZMod 2) α]
    have hcases : α 0 = 0 ∨ α 0 = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (α 0)
    rcases hcases with h | h
    · simp [h]
    · rw [h, show (1 : ZMod 2) ^ 2 + (1 : ZMod 2) = 0 by decide, map_zero]
  · rw [hcoeff2 (ZMod 3) (fun _ => 1)]; norm_num

/-! ## Section 2: Local Ring `F[ε]_{(ε)}`, Border Complexity (`Defs 20–21`), & `Lemma 62` -/

/-- The local ring `F[ε]_{(ε)} ⊆ F(ε) = RatFunc F` of univariate rational functions regular at
`ε = 0` (`p(ε) / q(ε)` with `q(0) ≠ 0`). -/
def localRingAtZero (F : Type*) [Field F] : Subring (RatFunc F) where
  carrier := { r | ∃ (p q : Polynomial F), q.eval 0 ≠ 0 ∧
    r = algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q }
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
    refine ⟨p1 * q2 + p2 * q1, q1 * q2, by simp [hq1, hq2], ?_⟩
    have hq1' : algebraMap (Polynomial F) (RatFunc F) q1 ≠ 0 := by
      intro h0
      have : q1 = 0 := RatFunc.algebraMap_injective F (by simpa using h0)
      subst this; simp at hq1
    have hq2' : algebraMap (Polynomial F) (RatFunc F) q2 ≠ 0 := by
      intro h0
      have : q2 = 0 := RatFunc.algebraMap_injective F (by simpa using h0)
      subst this; simp at hq2
    simp only [map_add, map_mul]
    field_simp [hq1', hq2']
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by simp [neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
    refine ⟨p1 * p2, q1 * q2, by simp [hq1, hq2], ?_⟩
    simp only [map_mul]; ring

/-- Value-at-zero well-definedness for `localRingAtZero F`: equal fractions in `RatFunc F`
regular at `0` have identical evaluations `p(0) / q(0)`. -/
private theorem localRingAtZero_eval_wellDefined {F : Type*} [Field F]
    {p1 q1 p2 q2 : Polynomial F} (hq1 : q1.eval 0 ≠ 0) (hq2 : q2.eval 0 ≠ 0)
    (heq : algebraMap (Polynomial F) (RatFunc F) p1 / algebraMap (Polynomial F) (RatFunc F) q1 =
      algebraMap (Polynomial F) (RatFunc F) p2 / algebraMap (Polynomial F) (RatFunc F) q2) :
    p1.eval 0 / q1.eval 0 = p2.eval 0 / q2.eval 0 := by
  have hq1' : algebraMap (Polynomial F) (RatFunc F) q1 ≠ 0 := by
    intro h0
    have hq0 : q1 = 0 := RatFunc.algebraMap_injective F (by rw [h0, map_zero])
    rw [hq0] at hq1; exact hq1 (by simp)
  have hq2' : algebraMap (Polynomial F) (RatFunc F) q2 ≠ 0 := by
    intro h0
    have hq0 : q2 = 0 := RatFunc.algebraMap_injective F (by rw [h0, map_zero])
    rw [hq0] at hq2; exact hq2 (by simp)
  have hcross : algebraMap (Polynomial F) (RatFunc F) (p1 * q2) =
      algebraMap (Polynomial F) (RatFunc F) (p2 * q1) := by
    simp only [map_mul]
    exact (div_eq_div_iff hq1' hq2').mp heq
  have hpoly : p1 * q2 = p2 * q1 := RatFunc.algebraMap_injective F hcross
  have hev := congrArg (Polynomial.eval 0) hpoly
  simp only [Polynomial.eval_mul] at hev
  exact (div_eq_div_iff hq1 hq2).mpr hev

private noncomputable def localRingEvalVal (F : Type*) [Field F] (r : localRingAtZero F) : F :=
  let p := Classical.choose r.2
  let q := Classical.choose (Classical.choose_spec r.2)
  p.eval 0 / q.eval 0

private theorem localRingEvalVal_eq {F : Type*} [Field F] (r : localRingAtZero F)
    {p q : Polynomial F} (hq : q.eval 0 ≠ 0)
    (hr : (r : RatFunc F) =
      algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q) :
    localRingEvalVal F r = p.eval 0 / q.eval 0 := by
  have hspec := Classical.choose_spec (Classical.choose_spec r.2)
  exact localRingAtZero_eval_wellDefined hspec.1 hq (hspec.2.symm.trans hr)

/-- Ring homomorphism `evalAtZeroHom F : localRingAtZero F →+* F` sending `p(ε) / q(ε)` (with
`q(0) ≠ 0`) to `p(0) / q(0)`. -/
noncomputable def evalAtZeroHom (F : Type*) [Field F] : localRingAtZero F →+* F where
  toFun := localRingEvalVal F
  map_one' := by
    have h := localRingEvalVal_eq (1 : localRingAtZero F) (p := 1) (q := 1)
      (by simp) (by simp)
    simpa using h
  map_zero' := by
    have h := localRingEvalVal_eq (0 : localRingAtZero F) (p := 0) (q := 1)
      (by simp) (by simp)
    simpa using h
  map_mul' r1 r2 := by
    obtain ⟨p1, q1, hq1, hr1⟩ := r1.2
    obtain ⟨p2, q2, hq2, hr2⟩ := r2.2
    rw [localRingEvalVal_eq r1 hq1 hr1, localRingEvalVal_eq r2 hq2 hr2]
    have hmul : ((r1 * r2 : localRingAtZero F) : RatFunc F) =
        algebraMap (Polynomial F) (RatFunc F) (p1 * p2) /
          algebraMap (Polynomial F) (RatFunc F) (q1 * q2) := by
      change (r1 : RatFunc F) * (r2 : RatFunc F) = _
      rw [hr1, hr2, map_mul, map_mul]; ring
    rw [localRingEvalVal_eq (r1 * r2) (by simp [hq1, hq2]) hmul]
    simp [div_mul_div_comm]
  map_add' r1 r2 := by
    obtain ⟨p1, q1, hq1, hr1⟩ := r1.2
    obtain ⟨p2, q2, hq2, hr2⟩ := r2.2
    rw [localRingEvalVal_eq r1 hq1 hr1, localRingEvalVal_eq r2 hq2 hr2]
    have hq1' : algebraMap (Polynomial F) (RatFunc F) q1 ≠ 0 := by
      intro h0
      have hq0 : q1 = 0 := RatFunc.algebraMap_injective F (by rw [h0, map_zero])
      rw [hq0] at hq1; exact hq1 (by simp)
    have hq2' : algebraMap (Polynomial F) (RatFunc F) q2 ≠ 0 := by
      intro h0
      have hq0 : q2 = 0 := RatFunc.algebraMap_injective F (by rw [h0, map_zero])
      rw [hq0] at hq2; exact hq2 (by simp)
    have hadd : ((r1 + r2 : localRingAtZero F) : RatFunc F) =
        algebraMap (Polynomial F) (RatFunc F) (p1 * q2 + p2 * q1) /
          algebraMap (Polynomial F) (RatFunc F) (q1 * q2) := by
      change (r1 : RatFunc F) + (r2 : RatFunc F) = _
      rw [hr1, hr2, map_add, map_mul, map_mul, map_mul]
      field_simp [hq1', hq2']
    rw [localRingEvalVal_eq (r1 + r2) (by simp [hq1, hq2]) hadd]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]
    field_simp [hq1, hq2]

/-- Evaluation formula for `evalAtZeroHom F` on any explicit fraction `p / q` with `q(0) ≠ 0`. -/
theorem evalAtZeroHom_apply {F : Type*} [Field F] (r : localRingAtZero F)
    {p q : Polynomial F} (hq : q.eval 0 ≠ 0)
    (hr : (r : RatFunc F) =
      algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q) :
    evalAtZeroHom F r = p.eval 0 / q.eval 0 :=
  localRingEvalVal_eq r hq hr

/-- Canonical ring embedding `F[ε] →+* F[ε]_{(ε)}`. -/
noncomputable def polyToLocalRing (F : Type*) [Field F] : Polynomial F →+* localRingAtZero F where
  toFun p := ⟨algebraMap (Polynomial F) (RatFunc F) p, p, 1, by simp, by simp⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' p q := Subtype.ext (map_mul _ p q)
  map_add' p q := Subtype.ext (map_add _ p q)

/-- Evaluating `polyToLocalRing F p` at `ε = 0` yields `p.eval 0`. -/
@[simp] theorem evalAtZeroHom_polyToLocalRing {F : Type*} [Field F] (p : Polynomial F) :
    evalAtZeroHom F (polyToLocalRing F p) = p.eval 0 := by
  have h := evalAtZeroHom_apply (polyToLocalRing F p) (p := p) (q := 1) (by simp) (by simp [polyToLocalRing])
  simpa using h

/-- Canonical scalar embedding `F →+* F[ε]_{(ε)}`. -/
noncomputable def constToLocalRing (F : Type*) [Field F] : F →+* localRingAtZero F :=
  (polyToLocalRing F).comp Polynomial.C

/-- Evaluating a constant `constToLocalRing F c` at `ε = 0` recovers `c`. -/
@[simp] theorem evalAtZeroHom_constToLocalRing {F : Type*} [Field F] (c : F) :
    evalAtZeroHom F (constToLocalRing F c) = c := by
  simp [constToLocalRing]

/-- **Local-Ring Unit Criterion (`localRingAtZero_isUnit_of_eval_ne_zero`):**
Every `r ∈ F[ε]_{(ε)}` with nonzero `ε = 0` specialization `evalAtZeroHom F r ≠ 0` is a unit in
`localRingAtZero F`. -/
theorem localRingAtZero_isUnit_of_eval_ne_zero {F : Type*} [Field F]
    {r : localRingAtZero F} (hr : evalAtZeroHom F r ≠ 0) :
    ∃ inv : localRingAtZero F, inv * r = 1 ∧ r * inv = 1 := by
  obtain ⟨p, q, hq, heq⟩ := r.2
  have hev : p.eval 0 / q.eval 0 ≠ 0 := by rw [← evalAtZeroHom_apply r hq heq]; exact hr
  have hp0 : p.eval 0 ≠ 0 := fun h0 => hev (by simp [h0])
  have hp' : algebraMap (Polynomial F) (RatFunc F) p ≠ 0 := fun h0 => by
    have : p = 0 := RatFunc.algebraMap_injective F (by rw [h0, map_zero]); simp [this] at hp0
  have hq' : algebraMap (Polynomial F) (RatFunc F) q ≠ 0 := fun h0 => by
    have : q = 0 := RatFunc.algebraMap_injective F (by rw [h0, map_zero]); simp [this] at hq
  let inv : localRingAtZero F :=
    ⟨algebraMap (Polynomial F) (RatFunc F) q / algebraMap (Polynomial F) (RatFunc F) p, q, p, hp0, rfl⟩
  refine ⟨inv, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (inv : RatFunc F) * (r : RatFunc F) = 1; rw [heq]; dsimp only [inv]; field_simp [hp', hq']
  · change (r : RatFunc F) * (inv : RatFunc F) = 1; rw [heq]; dsimp only [inv]; field_simp [hp', hq']

/-- **DJPS '21 Definitions 20–21 (Border Circuit Complexity `L̲(f) ≤ s`):**
`f : MvPolynomial (Fin n) F` has border circuit size at most `s` iff there exists a well-formed
circuit `C : ArithCircuit (localRingAtZero F) n` of size `≤ s` whose `ε = 0` specialization equals
`f` identically (`MvPolynomial.map (evalAtZeroHom F) C.toMvPoly = f`). -/
def HasBorderSizeLe {F : Type*} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (s : Nat) : Prop :=
  ∃ C : ArithCircuit (localRingAtZero F) n,
    C.WellFormed = true ∧
    C.size ≤ s ∧
    MvPolynomial.map (evalAtZeroHom F) C.toMvPoly = f

/-- Polynomial-in-`ε` border circuit complexity (`G(x, ε) = f(x) + ε · (...) ∈ F[ε][x]`). -/
def HasPolyBorderSizeLe {F : Type*} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (s : Nat) : Prop :=
  ∃ C : ArithCircuit (Polynomial F) n,
    C.WellFormed = true ∧
    C.size ≤ s ∧
    MvPolynomial.map (Polynomial.evalRingHom 0) C.toMvPoly = f

/-- Map gate constants across a ring homomorphism `φ : R →+* S`. -/
def mapArithGate {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {n : Nat} :
    ArithGate R n → ArithGate S n
  | .const c => .const (φ c)
  | .var i => .var i
  | .add u v => .add u v
  | .sub u v => .sub u v
  | .mul u v => .mul u v

/-- Map an entire `ArithCircuit R n` across a ring homomorphism `φ : R →+* S`. -/
def mapArithCircuit {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {n : Nat}
    (C : ArithCircuit R n) : ArithCircuit S n :=
  { gates := C.gates.map (mapArithGate φ), out := C.out }

/-- Specification of `mapArithCircuit`: preserves well-formedness and size, and applies
`MvPolynomial.map φ` to `C.toMvPoly`. -/
theorem mapArithCircuit_spec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : Nat}
    (C : ArithCircuit R n) (hWF : C.WellFormed = true) :
    (mapArithCircuit φ C).WellFormed = true ∧
    (mapArithCircuit φ C).size = C.size ∧
    (mapArithCircuit φ C).toMvPoly = MvPolynomial.map φ C.toMvPoly := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  have hval : ∀ (idx : Nat) (gs : List (ArithGate R n)),
      arithGatesValid idx (gs.map (mapArithGate φ)) = arithGatesValid idx gs := by
    intro idx gs
    induction gs generalizing idx with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, arithGatesValid]
      have hg : (mapArithGate φ g).valid idx = g.valid idx := by cases g <;> rfl
      rw [hg, ih]
  have hev : ∀ (acc : List (MvPolynomial (Fin n) R)) (gs : List (ArithGate R n)),
      evalArithGates MvPolynomial.C MvPolynomial.X (acc.map (MvPolynomial.map φ))
        (gs.map (mapArithGate φ)) =
        (evalArithGates MvPolynomial.C MvPolynomial.X acc gs).map (MvPolynomial.map φ) := by
    intro acc gs
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalArithGates]
      have hgate : evalArithGate MvPolynomial.C MvPolynomial.X (acc.map (MvPolynomial.map φ))
          (mapArithGate φ g) =
          MvPolynomial.map φ (evalArithGate MvPolynomial.C MvPolynomial.X acc g) := by
        cases g with
        | const c => simp [mapArithGate, evalArithGate]
        | var i => simp [mapArithGate, evalArithGate]
        | add u v | sub u v | mul u v =>
          have hget : ∀ w : Nat, (acc.map (MvPolynomial.map φ)).getD w 0 =
              MvPolynomial.map φ (acc.getD w 0) := by
            intro w
            by_cases hw : w < acc.length
            · exact list_map_getD_lt _ acc w 0 0 hw
            · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_none (Nat.le_of_not_lt hw)]; simp
          simp only [mapArithGate, evalArithGate, hget, map_add, map_sub, map_mul]
      rw [hgate, ← List.map_singleton, ← List.map_append]
      exact ih _
  refine ⟨by simp [mapArithCircuit, ArithCircuit.WellFormed, hval, hWF.1, hWF.2],
    by simp [mapArithCircuit, ArithCircuit.size], ?_⟩
  unfold mapArithCircuit ArithCircuit.toMvPoly ArithCircuit.evalRing
  dsimp only
  have h0 := hev [] C.gates
  simp only [List.map_nil] at h0
  rw [h0, list_map_getD_lt _ _ C.out 0 0 (by simp [evalArithGates_length]; exact hWF.2)]

/-- Every polynomial-in-`ε` border circuit embeds directly into `HasBorderSizeLe` with identical
size. -/
theorem HasPolyBorderSizeLe.toHasBorderSizeLe {F : Type*} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} {s : Nat} (h : HasPolyBorderSizeLe f s) :
    HasBorderSizeLe f s := by
  obtain ⟨C, hWF, hsz, hmap⟩ := h
  obtain ⟨hWF', hsz', hpoly'⟩ := mapArithCircuit_spec (polyToLocalRing F) C hWF
  refine ⟨mapArithCircuit (polyToLocalRing F) C, hWF', by omega, ?_⟩
  rw [hpoly', MvPolynomial.map_map]
  have hcomp : (evalAtZeroHom F).comp (polyToLocalRing F) = Polynomial.evalRingHom 0 := by
    apply RingHom.ext; intro p; simp
  rw [hcomp, hmap]

/-- Homogeneous truncation `Hom_{≤ d}(p) = ∑_{k=0}^d homogComp k p`. -/
noncomputable def homogTrunc {R : Type*} [CommSemiring R] {n : Nat} (d : Nat)
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ k : Fin (d + 1), homogComp k.val p

/-- `homogTrunc d p` always has `totalDegree ≤ d`. -/
theorem homogTrunc_totalDegree_le {R : Type*} [CommSemiring R] {n : Nat} (d : Nat)
    (p : MvPolynomial (Fin n) R) : (homogTrunc d p).totalDegree ≤ d := by
  unfold homogTrunc
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (MvPolynomial.IsHomogeneous.totalDegree_le
    (MvPolynomial.homogeneousComponent_isHomogeneous k.val p)).trans (Nat.lt_succ_iff.mp k.isLt)

/-- `homogTrunc d p = p` whenever `p.totalDegree ≤ d`. -/
theorem homogTrunc_eq_self {R : Type*} [CommSemiring R] {n : Nat} {d : Nat}
    {p : MvPolynomial (Fin n) R} (hd : p.totalDegree ≤ d) : homogTrunc d p = p :=
  sum_homogComp_fin_eq hd

/-- `homogComp k` commutes with `MvPolynomial.map φ`. -/
theorem homogComp_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (k : Nat) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (homogComp k p) = homogComp k (MvPolynomial.map φ p) := by
  ext e
  rw [MvPolynomial.coeff_map]
  show φ ((MvPolynomial.homogeneousComponent k p).coeff e) =
    (MvPolynomial.homogeneousComponent k (MvPolynomial.map φ p)).coeff e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_map]
  by_cases h : e.degree = k <;> simp [h]

/-- `homogTrunc d` commutes with `MvPolynomial.map φ`. -/
theorem homogTrunc_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Nat}
    (φ : R →+* S) (d : Nat) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (homogTrunc d p) = homogTrunc d (MvPolynomial.map φ p) := by
  unfold homogTrunc
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => homogComp_map φ k.val p

/-- **DJPS '21 Lemma 62 (Low-Degree Homogeneous Truncation `Hom_{≤ d}`):**
Over every commutative ring `R`, any well-formed `C : ArithCircuit R n` of size `s` compiles via
Strassen homogenization into a well-formed circuit `C_≤d` of size `≤ (d + 1)^2 * s + d` computing
`homogTrunc d C.toMvPoly` identically (with `C_≤d.toMvPoly.totalDegree ≤ d`). -/
theorem djps21_lemma62_homog_trunc {R : Type*} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (d : Nat) (hWF : C.WellFormed = true) :
    let C' := (homogenizeArithCircuit d C).sumOutputsToArith
    C'.WellFormed = true ∧
    C'.size ≤ (d + 1) ^ 2 * C.size + d ∧
    C'.toMvPoly = homogTrunc d C.toMvPoly ∧
    C'.toMvPoly.totalDegree ≤ d := by
  obtain ⟨hHWF, hHsz, _, hHout⟩ := strassen_homogenization C d hWF
  obtain ⟨hSWF, hSsz, hSpoly⟩ := (homogenizeArithCircuit d C).sumOutputsToArith_spec hHWF
  have hpoly : (homogenizeArithCircuit d C).sumOutputsToArith.toMvPoly = homogTrunc d C.toMvPoly := by
    rw [hSpoly]; unfold homogTrunc
    exact Finset.sum_congr rfl fun k _ => hHout k
  refine ⟨hSWF, by omega, hpoly, by rw [hpoly]; exact homogTrunc_totalDegree_le d C.toMvPoly⟩

/-! ## Section 3: Naive Monicity Counterexample & Repaired `Theorem 22` -/

/-- **Counterexample to Naive All-`τ(h_j)` Monicity:**
For the border approximation `H(x_0, x_1, ε) = (x_0^2 + x_0 x_1) + ε · x_0` over any field `F`,
the base polynomial `h_0 = x_0^2 + x_0 x_1` has total degree `2`, while the `ε^1`-error
coefficient `h_1 = x_0` has total degree `1 < 2`, so for EVERY shear `α : Fin 1 → F`, `τ_α(h_1)`
has `x_1^2`-coefficient `0` and is NEVER degree-2 monic. Thus `Theorem 22` cannot make individual
`h_j` degree-`d` monic; working over `localRingAtZero F` needs ONLY `c_{d,0} ≠ 0`! -/
theorem djps21_border_naive_monicity_counterexample (F : Type*) [Field F] :
    let h0 : MvPolynomial (Fin 2) F := f2MonicObstructionPoly F
    let h1 : MvPolynomial (Fin 2) F := MvPolynomial.X (0 : Fin 2)
    h0 ≠ 0 ∧ h1.totalDegree = 1 ∧
    (∀ α : Fin 1 → F, (finLastEquiv F 1 (monicShearEquiv α h1)).coeff 2 = 0) := by
  have h0ne : f2MonicObstructionPoly F ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.eval ![1, 0]) h0
    simp [f2MonicObstructionPoly] at hc
  refine ⟨h0ne, by simp, fun α => ?_⟩
  have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  rw [h0, monicShearEquiv_X_castSucc, map_add, map_mul, finLastEquiv_X_castSucc, finLastEquiv_C,
    finLastEquiv_X_last, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X]
  simp

/-- Pushing `MvPolynomial.eval` through any ring homomorphism `φ : R →+* S`. -/
private theorem ringHom_eval_eq_eval_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} (φ : R →+* S) (x : σ → R) (p : MvPolynomial σ R) :
    φ (MvPolynomial.eval x p) = MvPolynomial.eval (fun i => φ (x i)) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => simp [map_mul, hf]

/-- **DJPS '21 Theorem 22 (Repaired Border Division Elimination over `F[ε]_{(ε)}`):**
Over every field `F : Type` and every finite subset `S : Finset F` with `d < |S|` where
`d = h.totalDegree` (requiring ONLY `|S| > d`, independent of the error degree!), if `g = f * h`
with `h ≠ 0`, `HasBorderSizeLe g s_1`, and `HasBorderSizeLe h s_2`, then
`HasBorderSizeLe f (10 * (s_1 + (d + 1)^2 * s_2 + d + 6 * m + 5) * (d + 1)^2 + 3 * m + 3)`
(`L̲(f) = O(s_1 (d + 1)^2 + s_2 (d + 1)^4 + m (d + 1)^2)`). -/
theorem djps21_theorem22_border_division_elimination {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (f g h : MvPolynomial (Fin (m + 1)) F) (hh : h ≠ 0) (heq : g = f * h)
    {s1 s2 : Nat} (hg : HasBorderSizeLe g s1) (hhb : HasBorderSizeLe h s2)
    {S : Finset F} (hS : h.totalDegree < S.card) :
    let d := h.totalDegree
    HasBorderSizeLe f (10 * (s1 + (d + 1) ^ 2 * s2 + d + 6 * m + 5) * (d + 1) ^ 2 + 3 * m + 3) := by
  set d := h.totalDegree
  obtain ⟨Cg, hWFg, hszg, hmapg⟩ := hg; obtain ⟨Ch, hWFh, hszh, hmaph⟩ := hhb
  obtain ⟨hWFhT, hszhT, hpolyhT, hdeghT⟩ := djps21_lemma62_homog_trunc Ch d hWFh
  set ChT := (homogenizeArithCircuit d Ch).sumOutputsToArith
  have hmaphT : MvPolynomial.map (evalAtZeroHom F) ChT.toMvPoly = h := by
    rw [hpolyhT, homogTrunc_map, hmaph, homogTrunc_eq_self le_rfl]
  obtain ⟨α, c0, _, hc0Nz, hdegBase, htopBase⟩ := djps21_lemma68_monic_transformation h hh hS
  set αL : Fin m → localRingAtZero F := fun j => constToLocalRing F (α j)
  have hαEval : (fun j => evalAtZeroHom F (αL j)) = α := by funext j; simp [αL]
  set cEps : localRingAtZero F := MvPolynomial.eval (Fin.lastCases 1 αL) (homogComp d ChT.toMvPoly)
  have hcEpsEval : evalAtZeroHom F cEps = c0 := by
    have hmapEval : evalAtZeroHom F cEps =
        MvPolynomial.eval (Fin.lastCases 1 α) (MvPolynomial.map (evalAtZeroHom F) (homogComp d ChT.toMvPoly)) := by
      dsimp only [cEps]; rw [ringHom_eval_eq_eval_map (evalAtZeroHom F)]
      have harg : (fun i => evalAtZeroHom F (Fin.lastCases 1 αL i)) = Fin.lastCases 1 α := by
        funext i; refine Fin.lastCases (by simp) (fun j => by simp [αL]) i
      rw [harg]
    rw [hmapEval, homogComp_map, hmaphT, ← eval_topDegLeadingPoly α h]
    have hbase := (finLastEquiv_monicShear_deg_and_top_coeff α h d le_rfl).2
    rw [htopBase, ← eval_topDegLeadingPoly α h] at hbase
    exact MvPolynomial.C_injective (Fin m) F hbase.symm
  obtain ⟨cEpsInv, hcInvL, _⟩ := localRingAtZero_isUnit_of_eval_ne_zero (by rw [hcEpsEval]; exact hc0Nz)
  have hcInvEval : evalAtZeroHom F cEpsInv = c0⁻¹ := by
    have h1 := congrArg (evalAtZeroHom F) hcInvL; rw [map_mul, map_one, hcEpsEval] at h1
    exact mul_right_cancel₀ hc0Nz (by rw [h1, inv_mul_cancel₀ hc0Nz])
  set Cg' := applyMonicShearCircuit αL Cg; set Ch' := scaleCircuit cEpsInv (applyMonicShearCircuit αL ChT)
  obtain ⟨hWFg', hszg', hpolyg'⟩ := applyMonicShearCircuit_spec αL Cg hWFg
  obtain ⟨hWFh0, hszh0, hpolyh0⟩ := applyMonicShearCircuit_spec αL ChT hWFhT
  obtain ⟨hWFh', hszh', hpolyh'⟩ := scaleCircuit_spec cEpsInv (applyMonicShearCircuit αL ChT) hWFh0
  obtain ⟨hH0Deg, hH0Top⟩ := finLastEquiv_monicShear_deg_and_top_coeff αL ChT.toMvPoly d hdeghT
  set H := finLastEquiv (localRingAtZero F) m Ch'.toMvPoly
  have hH_eq : H = Polynomial.C (MvPolynomial.C cEpsInv) *
      finLastEquiv (localRingAtZero F) m (monicShearEquiv αL ChT.toMvPoly) := by
    change finLastEquiv (localRingAtZero F) m (scaleCircuit cEpsInv (applyMonicShearCircuit αL ChT)).toMvPoly = _
    rw [hpolyh', hpolyh0, map_mul, finLastEquiv_C]
  have hH_deg : H.natDegree = d := by
    rw [hH_eq]; refine le_antisymm ((Polynomial.natDegree_C_mul_le _ _).trans hH0Deg) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_C_mul, hH0Top, ← map_mul, hcInvL, map_one]; exact one_ne_zero
  have hH_mon : H.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hH_deg, hH_eq, Polynomial.coeff_C_mul,
      hH0Top, ← map_mul, hcInvL, map_one]
  obtain ⟨Cq, _, hWFq, _, hszq, _, _, hpolyq, _⟩ :=
    djps21_lemma17_multivar_monic_div Cg' Ch' hWFg' hWFh' hH_mon
  set Cf := applyMonicShearCircuit (-αL) (scaleCircuit cEpsInv Cq)
  obtain ⟨hWFs, hszs, hpolys⟩ := scaleCircuit_spec cEpsInv Cq hWFq
  obtain ⟨hWFf, hszf, hpolyf⟩ := applyMonicShearCircuit_spec (-αL) (scaleCircuit cEpsInv Cq) hWFs
  refine ⟨Cf, hWFf, ?_, ?_⟩
  · have h1 : Cq.size ≤ 10 * (Cg'.size + Ch'.size + 1) * (d + 1) ^ 2 := by
      rw [← hH_deg]; exact hszq
    have h2 : Cg'.size + Ch'.size + 1 ≤ s1 + (d + 1) ^ 2 * s2 + d + 6 * m + 5 := by
      have hmul : (d + 1) ^ 2 * Ch.size ≤ (d + 1) ^ 2 * s2 := Nat.mul_le_mul_left _ hszh
      dsimp only [Cg', Ch']; omega
    have h3 : 10 * (Cg'.size + Ch'.size + 1) * (d + 1) ^ 2 ≤
        10 * (s1 + (d + 1) ^ 2 * s2 + d + 6 * m + 5) * (d + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 h2)
    dsimp only [Cf]; omega
  · set ev := evalAtZeroHom F
    have hnegα : (fun j : Fin m => ev ((-αL) j)) = -α := by funext j; simp [ev, αL]
    rw [hpolyf, monicShearEquiv_map, hnegα, hpolys, map_mul, MvPolynomial.map_C, hcInvEval,
      hpolyq]
    have hmapSymm : ∀ p : Polynomial (MvPolynomial (Fin m) (localRingAtZero F)),
        MvPolynomial.map ev ((finLastEquiv (localRingAtZero F) m).symm p) =
          (finLastEquiv F m).symm (Polynomial.map (MvPolynomial.map ev) p) := fun p => by
      apply (finLastEquiv F m).injective
      rw [finLastEquiv_map, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have hCgEv : MvPolynomial.map ev Cg'.toMvPoly = monicShearEquiv α g := by
      dsimp only [Cg']; rw [hpolyg', monicShearEquiv_map, hαEval, hmapg]
    have hChEv : MvPolynomial.map ev Ch'.toMvPoly = MvPolynomial.C c0⁻¹ * monicShearEquiv α h := by
      dsimp only [Ch']
      rw [hpolyh', hpolyh0, map_mul, MvPolynomial.map_C, hcInvEval, monicShearEquiv_map, hαEval, hmaphT]
    rw [hmapSymm, Polynomial.map_divByMonic (MvPolynomial.map ev) hH_mon, ← finLastEquiv_map,
      ← finLastEquiv_map, hCgEv, hChEv]
    have hHmapMon : (finLastEquiv F m (MvPolynomial.C c0⁻¹ * monicShearEquiv α h)).Monic := by
      have hmp := hH_mon.map (MvPolynomial.map ev); rw [← finLastEquiv_map, hChEv] at hmp; exact hmp
    have hdivBase : finLastEquiv F m (monicShearEquiv α g) /ₘ
        finLastEquiv F m (MvPolynomial.C c0⁻¹ * monicShearEquiv α h) =
        Polynomial.C (MvPolynomial.C c0) * finLastEquiv F m (monicShearEquiv α f) := by
      have hprod : finLastEquiv F m (monicShearEquiv α g) =
          finLastEquiv F m (MvPolynomial.C c0⁻¹ * monicShearEquiv α h) *
            (Polynomial.C (MvPolynomial.C c0) * finLastEquiv F m (monicShearEquiv α f)) := by
        rw [heq, map_mul, map_mul, map_mul, finLastEquiv_C]
        have hcc : Polynomial.C (MvPolynomial.C c0⁻¹) * Polynomial.C (MvPolynomial.C c0) =
            (1 : Polynomial (MvPolynomial (Fin m) F)) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0Nz, map_one, map_one]
        calc finLastEquiv F m (monicShearEquiv α f) * finLastEquiv F m (monicShearEquiv α h)
            = (Polynomial.C (MvPolynomial.C c0⁻¹) * Polynomial.C (MvPolynomial.C c0)) *
                (finLastEquiv F m (monicShearEquiv α h) * finLastEquiv F m (monicShearEquiv α f)) := by
                rw [hcc]; ring
          _ = _ := by ring
      rw [hprod, Polynomial.mul_divByMonic_cancel_left _ hHmapMon]
    rw [hdivBase, map_mul (finLastEquiv F m).symm, finLastEquiv_symm_C, MvPolynomial.rename_C,
      AlgEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0Nz, map_one, one_mul,
      ← monicShearEquiv_symm_eq, AlgEquiv.symm_apply_apply]

/-- Infinite-field corollary of `djps21_theorem22_border_division_elimination`. -/
theorem djps21_theorem22_infinite_field {F : Type} [Field F] [Infinite F] [DecidableEq F] {m : Nat}
    (f g h : MvPolynomial (Fin (m + 1)) F) (hh : h ≠ 0) (heq : g = f * h)
    {s1 s2 : Nat} (hg : HasBorderSizeLe g s1) (hhb : HasBorderSizeLe h s2) :
    let d := h.totalDegree
    HasBorderSizeLe f (10 * (s1 + (d + 1) ^ 2 * s2 + d + 6 * m + 5) * (d + 1) ^ 2 + 3 * m + 3) := by
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq F (h.totalDegree + 1)
  exact djps21_theorem22_border_division_elimination f g h hh heq hg hhb (S := S) (by omega)

/-- `F[ε]`-input corollary of `djps21_theorem22_border_division_elimination`. -/
theorem djps21_theorem22_from_poly_border {F : Type} [Field F] [DecidableEq F] {m : Nat}
    (f g h : MvPolynomial (Fin (m + 1)) F) (hh : h ≠ 0) (heq : g = f * h)
    {s1 s2 : Nat} (hg : HasPolyBorderSizeLe g s1) (hhb : HasPolyBorderSizeLe h s2)
    {S : Finset F} (hS : h.totalDegree < S.card) :
    let d := h.totalDegree
    HasBorderSizeLe f (10 * (s1 + (d + 1) ^ 2 * s2 + d + 6 * m + 5) * (d + 1) ^ 2 + 3 * m + 3) :=
  djps21_theorem22_border_division_elimination f g h hh heq hg.toHasBorderSizeLe
    hhb.toHasBorderSizeLe hS

/-! ## Section 4: Circuit Composition & Kronecker Homogenization Hardness (`Lemma 69`) -/

/-- Shift gate-reference indices of an `ArithGate` by `sh`. -/
private def shiftArithGate {R : Type*} {n : Nat} (sh : Nat) : ArithGate R n → ArithGate R n
  | .const a => .const a
  | .var i => .var i
  | .add u v => .add (u + sh) (v + sh)
  | .sub u v => .sub (u + sh) (v + sh)
  | .mul u v => .mul (u + sh) (v + sh)

private theorem shiftArithGates_valid {R : Type*} {n : Nat} (sh idx : Nat) (gs : List (ArithGate R n))
    (h : arithGatesValid idx gs = true) :
    arithGatesValid (idx + sh) (gs.map (shiftArithGate sh)) = true := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
    simp only [arithGatesValid, Bool.and_eq_true] at h
    simp only [List.map_cons, arithGatesValid, Bool.and_eq_true]
    refine ⟨?_, by rw [show idx + sh + 1 = idx + 1 + sh by omega]; exact ih _ h.2⟩
    cases g with
    | const _ | var _ => rfl
    | add u v | sub u v | mul u v =>
      simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [shiftArithGate, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem shiftArithGates_eval {R : Type*} [CommRing R] {n : Nat}
    (v1 acc : List (MvPolynomial (Fin n) R)) (gs : List (ArithGate R n)) :
    evalArithGates MvPolynomial.C MvPolynomial.X (v1 ++ acc) (gs.map (shiftArithGate v1.length)) =
      v1 ++ evalArithGates MvPolynomial.C MvPolynomial.X acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalArithGates]
    have hg : evalArithGate MvPolynomial.C MvPolynomial.X (v1 ++ acc) (shiftArithGate v1.length g) =
        evalArithGate MvPolynomial.C MvPolynomial.X acc g := by
      cases g with
      | const _ | var _ => rfl
      | add u v | sub u v | mul u v =>
        simp only [shiftArithGate, evalArithGate,
          getD_append_right v1 acc (u + v1.length) 0 (by omega),
          getD_append_right v1 acc (v + v1.length) 0 (by omega), Nat.add_sub_cancel]
    rw [hg, List.append_assoc]; exact ih _

/-- Combine two well-formed circuits into their sum `C1 + C2` in `C1.size + C2.size + 1` gates. -/
def addCircuits {R : Type*} {n : Nat} (C1 C2 : ArithCircuit R n) : ArithCircuit R n :=
  { gates := C1.gates ++ C2.gates.map (shiftArithGate C1.gates.length) ++
      [.add C1.out (C2.out + C1.gates.length)]
    out := C1.gates.length + C2.gates.length }

/-- Specification of `addCircuits`: well-formed, size `C1.size + C2.size + 1`, preserves
constant-freeness, and computes `C1.toMvPoly + C2.toMvPoly`. -/
theorem addCircuits_spec {R : Type*} [CommRing R] {n : Nat} (C1 C2 : ArithCircuit R n)
    (hWF1 : C1.WellFormed = true) (hWF2 : C2.WellFormed = true) :
    (addCircuits C1 C2).WellFormed = true ∧
    (addCircuits C1 C2).size = C1.size + C2.size + 1 ∧
    (circuitIsConstFree C1 → circuitIsConstFree C2 → circuitIsConstFree (addCircuits C1 C2)) ∧
    (addCircuits C1 C2).toMvPoly = C1.toMvPoly + C2.toMvPoly := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF1 hWF2
  let shift := C1.gates.length
  set v1 := evalArithGates MvPolynomial.C MvPolynomial.X [] C1.gates
  have hv1L : v1.length = shift := by rw [evalArithGates_length, List.length_nil, Nat.zero_add]
  refine ⟨?_, by simp [addCircuits, ArithCircuit.size]; omega, ?_, ?_⟩
  · simp only [addCircuits, ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      arithGatesValid_append, hWF1.1, Bool.true_and, Nat.zero_add, List.length_append,
      List.length_map, List.length_singleton]
    refine ⟨⟨by simpa [shift] using shiftArithGates_valid shift 0 C2.gates hWF2.1, ?_⟩, by omega⟩
    simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  · intro h1 h2 g hg
    simp only [addCircuits, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (hm1 | ⟨g', hm2, rfl⟩) | rfl
    · exact h1 g hm1
    · have h2' := h2 g' hm2
      cases g' with | const _ => exact h2' | var _ | add _ _ | sub _ _ | mul _ _ => trivial
    · trivial
  · unfold addCircuits ArithCircuit.toMvPoly ArithCircuit.evalRing; dsimp only
    rw [evalArithGates_append, evalArithGates_append]
    have hsp := shiftArithGates_eval v1 [] C2.gates; simp only [List.append_nil, hv1L] at hsp
    change (evalArithGates MvPolynomial.C MvPolynomial.X
      (evalArithGates MvPolynomial.C MvPolynomial.X v1 (C2.gates.map (shiftArithGate shift)))
      [.add C1.out (C2.out + shift)]).getD (shift + C2.gates.length) 0 = _
    rw [hsp]
    set v2 := evalArithGates MvPolynomial.C MvPolynomial.X [] C2.gates
    have hv2L : v2.length = C2.gates.length := by
      rw [evalArithGates_length, List.length_nil, Nat.zero_add]
    simp only [evalArithGates, evalArithGate]
    rw [getD_append_right (v1 ++ v2) _ (shift + C2.gates.length) 0
        (by simp [List.length_append, hv1L, hv2L]),
      List.length_append, hv1L, hv2L, Nat.sub_self, List.getD_cons_zero,
      getD_append_left v1 v2 C1.out 0 (by omega),
      getD_append_right v1 v2 (C2.out + shift) 0 (by omega), hv1L, Nat.add_sub_cancel]

/-- Flatten `(i, j) : Fin n × Fin n` into `Fin (n * n)`. -/
def finPairIdx (n : Nat) (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hi⟩

/-- `finPairIdx n` is injective on `Fin n × Fin n`. -/
theorem finPairIdx_injective (n : Nat) :
    Function.Injective (fun p : Fin n × Fin n => finPairIdx n p.1 p.2) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  have hval : i1.val * n + j1.val = i2.val * n + j2.val := congrArg Fin.val h
  have hj1 := j1.isLt; have hj2 := j2.isLt
  have hi : i1.val = i2.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i1.val + 1) * n ≤ i2.val * n := Nat.mul_le_mul_right n hlt
      nlinarith
    · have : (i2.val + 1) * n ≤ i1.val * n := Nat.mul_le_mul_right n hgt
      nlinarith
  have hj : j1.val = j2.val := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Symbolic `n × n` permanent polynomial on variables `Fin (n * n)`. -/
noncomputable def permPolyFin (R : Type*) [CommSemiring R] (n : Nat) :
    MvPolynomial (Fin (n * n)) R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X (finPairIdx n i (σ i))

/-- Kronecker-substituted polynomial `∏_{i < n} (∑_{j < n} x^{(n+1)^j} z_{i,j})` in `n^2 + 1`
variables (with `x = X (Fin.last (n * n))`). -/
noncomputable def kroneckerPermPoly (R : Type*) [CommSemiring R] (n : Nat) :
    MvPolynomial (Fin (n * n + 1)) R :=
  ∏ i : Fin n, ∑ j : Fin n,
    MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) *
      MvPolynomial.X (finPairIdx n i j).castSucc

/-- Target Kronecker exponent `J_n = ∑_{j < n} (n + 1)^j`. -/
def kroneckerTargetExp (n : Nat) : Nat :=
  ∑ j : Fin n, (n + 1) ^ j.val

/-- Uniqueness of base-`B` (`B ≥ 2`) digit sums `∑_{j < k} c_j * B^j` when all digits `c_j < B`. -/
private theorem base_digits_unique {B : Nat} (hB : 2 ≤ B) :
    ∀ {k : Nat} (c₁ c₂ : Fin k → Nat),
      (∀ j, c₁ j < B) → (∀ j, c₂ j < B) →
      (∑ j : Fin k, c₁ j * B ^ j.val) = (∑ j : Fin k, c₂ j * B ^ j.val) →
      c₁ = c₂ := by
  intro k
  induction k with
  | zero => intro c₁ c₂ _ _ _; funext j; exact Fin.elim0 j
  | succ k ih =>
    intro c₁ c₂ h1 h2 hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hfac1 : (∑ j : Fin k, c₁ j.succ * (B * B ^ j.val)) =
        B * ∑ j : Fin k, c₁ j.succ * B ^ j.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hfac2 : (∑ j : Fin k, c₂ j.succ * (B * B ^ j.val)) =
        B * ∑ j : Fin k, c₂ j.succ * B ^ j.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac1, hfac2] at hsum
    have h0 : c₁ 0 = c₂ 0 := by
      have hmod := congrArg (· % B) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h1 0), Nat.mod_eq_of_lt (h2 0)] at hmod
      exact hmod
    have hdiv : (∑ j : Fin k, c₁ j.succ * B ^ j.val) = ∑ j : Fin k, c₂ j.succ * B ^ j.val := by
      have hsub : B * ∑ j : Fin k, c₁ j.succ * B ^ j.val =
          B * ∑ j : Fin k, c₂ j.succ * B ^ j.val := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hsub
    have htail := ih (fun j => c₁ j.succ) (fun j => c₂ j.succ)
      (fun j => h1 j.succ) (fun j => h2 j.succ) hdiv
    funext j
    refine Fin.cases h0 (fun j' => congrFun htail j') j

/-- Exact homogeneous extraction of `permPolyFin` from `kroneckerPermPoly` (`Lemma 69` core):
`homogComp (kroneckerTargetExp n + n) (kroneckerPermPoly R n) =
  X (Fin.last (n * n)) ^ kroneckerTargetExp n * rename Fin.castSucc (permPolyFin R n)`. -/
theorem kroneckerPermPoly_homogComp (R : Type*) [CommSemiring R] (n : Nat) :
    homogComp (kroneckerTargetExp n + n) (kroneckerPermPoly R n) =
      MvPolynomial.X (Fin.last (n * n)) ^ kroneckerTargetExp n *
        MvPolynomial.rename Fin.castSucc (permPolyFin R n) := by
  classical
  unfold kroneckerPermPoly
  rw [Fintype.prod_sum]
  have hhom : ∀ f : Fin n → Fin n,
      (∏ i : Fin n,
        MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ (f i).val) *
          MvPolynomial.X (finPairIdx n i (f i)).castSucc :
        MvPolynomial (Fin (n * n + 1)) R).IsHomogeneous
        ((∑ i : Fin n, (n + 1) ^ (f i).val) + n) := by
    intro f
    have hre : (∏ i : Fin n,
        MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ (f i).val) *
          MvPolynomial.X (finPairIdx n i (f i)).castSucc :
        MvPolynomial (Fin (n * n + 1)) R) =
        MvPolynomial.X (Fin.last (n * n)) ^ (∑ i : Fin n, (n + 1) ^ (f i).val) *
        ∏ i : Fin n, MvPolynomial.X (finPairIdx n i (f i)).castSucc := by
      rw [Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum Finset.univ (a := (MvPolynomial.X (Fin.last (n * n)) :
          MvPolynomial (Fin (n * n + 1)) R))]
    rw [hre]
    refine MvPolynomial.IsHomogeneous.mul ?_ ?_
    · simpa using (MvPolynomial.isHomogeneous_X R (Fin.last (n * n))).pow
        (∑ i : Fin n, (n + 1) ^ (f i).val)
    · have h1 := MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i : Fin n => (MvPolynomial.X (finPairIdx n i (f i)).castSucc :
          MvPolynomial (Fin (n * n + 1)) R)) (fun _ => 1)
        (fun i _ => MvPolynomial.isHomogeneous_X R _)
      simpa using h1
  change (MvPolynomial.homogeneousComponent (kroneckerTargetExp n + n))
    (∑ f : Fin n → Fin n, ∏ i : Fin n,
      MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ (f i).val) *
        MvPolynomial.X (finPairIdx n i (f i)).castSucc) = _
  rw [map_sum]
  have hterm : ∀ f : Fin n → Fin n,
      (MvPolynomial.homogeneousComponent (kroneckerTargetExp n + n))
        (∏ i : Fin n,
          (MvPolynomial.X (Fin.last (n * n)) : MvPolynomial (Fin (n * n + 1)) R) ^
              ((n + 1) ^ (f i).val) *
            MvPolynomial.X (finPairIdx n i (f i)).castSucc) =
      if Function.Bijective f then
        MvPolynomial.X (Fin.last (n * n)) ^ kroneckerTargetExp n *
          ∏ i : Fin n, MvPolynomial.X (finPairIdx n i (f i)).castSucc
      else 0 := by
    intro f
    have hwt : (∑ i : Fin n, (n + 1) ^ (f i).val) =
        ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => f i = j).card * (n + 1) ^ j.val := by
      have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := f) (fun _ _ => Finset.mem_univ _) (fun i => (n + 1) ^ (f i).val)
      rw [← hpart]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin n => f i = j),
          (n + 1) ^ (f i).val = (n + 1) ^ j.val := fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    have hiff : (∑ i : Fin n, (n + 1) ^ (f i).val) = kroneckerTargetExp n ↔
        Function.Bijective f := by
      constructor
      · intro heq
        by_cases hn0 : n = 0
        · subst hn0; exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
        · rw [hwt] at heq
          have h1 : ∑ j : Fin n, 1 * (n + 1) ^ j.val = kroneckerTargetExp n := by
            simp [kroneckerTargetExp]
          have hdig := base_digits_unique (B := n + 1) (by omega)
            (fun j => (Finset.univ.filter fun i : Fin n => f i = j).card) (fun _ => 1)
            (fun j => lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp))
            (fun _ => by omega) (heq.trans h1.symm)
          have hsurj : Function.Surjective f := by
            intro j
            have hc1 : (Finset.univ.filter fun i : Fin n => f i = j).card = 1 := congrFun hdig j
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc1]; decide)
            exact ⟨i, (Finset.mem_filter.mp hi).2⟩
          exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro hbij
        rw [kroneckerTargetExp]
        exact Fintype.sum_bijective f hbij _ _ fun _ => rfl
    by_cases hbij : Function.Bijective f
    · have hsumEq : (∑ i : Fin n, (n + 1) ^ (f i).val) = kroneckerTargetExp n := hiff.mpr hbij
      simp only [hbij, ↓reduceIte]
      have hh' := hhom f
      rw [hsumEq] at hh'
      rw [MvPolynomial.homogeneousComponent_of_mem hh']
      simp only [↓reduceIte]
      rw [Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum Finset.univ (a := (MvPolynomial.X (Fin.last (n * n)) :
          MvPolynomial (Fin (n * n + 1)) R)), hsumEq]
    · have hsumNe : (∑ i : Fin n, (n + 1) ^ (f i).val) + n ≠ kroneckerTargetExp n + n := by
        intro heq; exact hbij (hiff.mp (by omega))
      simp only [hbij, ↓reduceIte]
      rw [MvPolynomial.homogeneousComponent_of_mem (hhom f)]
      simp only [hsumNe.symm, ↓reduceIte]
  rw [Finset.sum_congr rfl fun f _ => hterm f, ← Finset.sum_filter,
    permPolyFin, map_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun (f : Fin n → Fin n) hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f1 _ f2 _ heq
    funext i; exact congrArg (fun e : Equiv.Perm (Fin n) => e i) heq
  · intro σ _
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, ?_⟩
    ext i; rfl
  · intro f hf
    simp [map_prod, MvPolynomial.rename_X]

/-- Specialize the last variable `X (Fin.last m) ↦ 1` in an `ArithCircuit R (m + 1)` without
adding any gates. -/
def setLastVarOneCircuit {R : Type*} [One R] {m : Nat} (C : ArithCircuit R (m + 1)) :
    ArithCircuit R m :=
  let remap : ArithGate R (m + 1) → ArithGate R m
    | .const a => .const a
    | .var i => Fin.lastCases (.const 1) .var i
    | .add u v => .add u v
    | .sub u v => .sub u v
    | .mul u v => .mul u v
  { gates := C.gates.map remap, out := C.out }

/-- Specification of `setLastVarOneCircuit`: preserves well-formedness and size, and maps
`X (Fin.last m) ↦ 1`, `X j.castSucc ↦ X j`. -/
theorem setLastVarOneCircuit_spec {R : Type*} [CommRing R] {m : Nat} (C : ArithCircuit R (m + 1))
    (hWF : C.WellFormed = true) :
    (setLastVarOneCircuit C).WellFormed = true ∧
    (setLastVarOneCircuit C).size = C.size ∧
    (setLastVarOneCircuit C).toMvPoly =
      MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) R) MvPolynomial.X) C.toMvPoly := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  let remap : ArithGate R (m + 1) → ArithGate R m
    | .const a => .const a
    | .var i => Fin.lastCases (.const 1) .var i
    | .add u v => .add u v
    | .sub u v => .sub u v
    | .mul u v => .mul u v
  have hval : ∀ (idx : Nat) (gs : List (ArithGate R (m + 1))),
      arithGatesValid idx (gs.map remap) = arithGatesValid idx gs := by
    intro idx gs
    induction gs generalizing idx with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, arithGatesValid]
      have hg : (remap g).valid idx = g.valid idx := by
        cases g with
        | const _ | add _ _ | sub _ _ | mul _ _ => rfl
        | var i =>
          refine Fin.lastCases (by simp [remap, ArithGate.valid])
            (fun _ => by simp [remap, ArithGate.valid]) i
      rw [hg, ih]
  let φ : MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin m) R :=
    (MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin m) R) MvPolynomial.X)).toRingHom
  have hev : ∀ (acc : List (MvPolynomial (Fin (m + 1)) R)) (gs : List (ArithGate R (m + 1))),
      evalArithGates MvPolynomial.C MvPolynomial.X (acc.map φ) (gs.map remap) =
        (evalArithGates MvPolynomial.C MvPolynomial.X acc gs).map φ := by
    intro acc gs
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, evalArithGates]
      have hg : evalArithGate MvPolynomial.C MvPolynomial.X (acc.map φ) (remap g) =
          φ (evalArithGate MvPolynomial.C MvPolynomial.X acc g) := by
        cases g with
        | const a => simp [remap, evalArithGate, φ, MvPolynomial.algebraMap_eq]
        | var i =>
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [remap, evalArithGate, φ]
          · simp [remap, evalArithGate, φ]
        | add u v | sub u v | mul u v =>
          have hget : ∀ w, (acc.map φ).getD w 0 = φ (acc.getD w 0) := by
            intro w
            by_cases hw : w < acc.length
            · exact list_map_getD_lt φ acc w 0 0 hw
            · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_none (Nat.le_of_not_lt hw)]; simp
          simp only [remap, evalArithGate, hget, map_add, map_sub, map_mul]
      rw [hg, ← List.map_singleton, ← List.map_append]; exact ih _
  refine ⟨?_, by simp [setLastVarOneCircuit, ArithCircuit.size], ?_⟩
  · simp only [setLastVarOneCircuit, ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      List.length_map]
    exact ⟨by simpa [remap, hWF.1] using hval 0 C.gates, hWF.2⟩
  · unfold setLastVarOneCircuit ArithCircuit.toMvPoly ArithCircuit.evalRing
    dsimp only
    have h0 := hev [] C.gates
    simp only [List.map_nil] at h0
    rw [h0, list_map_getD_lt φ _ C.out 0 0 (by simp [evalArithGates_length]; exact hWF.2)]
    rfl

/-- Polynomial-size circuit computing `kroneckerPermPoly R n` (`O(n^2 log n)` gates). -/
theorem kroneckerPermPoly_circuit {R : Type*} [CommRing R] (n : Nat) :
    ∃ C : ArithCircuit R (n * n + 1),
      C.WellFormed = true ∧
      C.size ≤ n * (5 * (Nat.log 2 ((n + 1) ^ n + 1) + 1) + 5) + 3 * n * n + 3 ∧
      C.toMvPoly = kroneckerPermPoly R n := by
  have hpowCirc : ∀ j : Fin n,
      ∃ Cj : ArithCircuit R (n * n + 1),
        Cj.WellFormed = true ∧
        Cj.size ≤ 5 * (Nat.log 2 ((n + 1) ^ n + 1) + 1) + 3 ∧
        Cj.toMvPoly = MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) := by
    intro j
    obtain ⟨C1, hWF1, _, hsz1, hpoly1⟩ :=
      djps21_monomial_pow_log_circuit (R := R) ((n + 1) ^ j.val)
    let lift : ArithGate R 1 → ArithGate R (n * n + 1)
      | .const a => .const a
      | .var _ => .var (Fin.last (n * n))
      | .add u v => .add u v
      | .sub u v => .sub u v
      | .mul u v => .mul u v
    let Clift : ArithCircuit R (n * n + 1) := { gates := C1.gates.map lift, out := C1.out }
    have hlogLe : Nat.log 2 ((n + 1) ^ j.val) ≤ Nat.log 2 ((n + 1) ^ n + 1) :=
      Nat.log_mono_right (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt j.isLt))
        (Nat.le_succ _))
    simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF1
    have hval : ∀ (idx : Nat) (gs : List (ArithGate R 1)),
        arithGatesValid idx (gs.map lift) = arithGatesValid idx gs := by
      intro idx gs; induction gs generalizing idx with
      | nil => rfl
      | cons g gs ih =>
        simp only [List.map_cons, arithGatesValid]
        have hg : (lift g).valid idx = g.valid idx := by cases g <;> rfl
        rw [hg, ih]
    let φ : Polynomial R →+* MvPolynomial (Fin (n * n + 1)) R :=
      (Polynomial.aeval (MvPolynomial.X (Fin.last (n * n)))).toRingHom
    have hev : ∀ (acc : List (Polynomial R)) (gs : List (ArithGate R 1)),
        evalArithGates MvPolynomial.C MvPolynomial.X (acc.map φ) (gs.map lift) =
          (evalArithGates Polynomial.C (fun _ => Polynomial.X) acc gs).map φ := by
      intro acc gs; induction gs generalizing acc with
      | nil => rfl
      | cons g gs ih =>
        simp only [List.map_cons, evalArithGates]
        have hg : evalArithGate MvPolynomial.C MvPolynomial.X (acc.map φ) (lift g) =
            φ (evalArithGate Polynomial.C (fun _ => Polynomial.X) acc g) := by
          cases g with
          | const a => simp [lift, evalArithGate, φ, MvPolynomial.algebraMap_eq]
          | var _ => simp [lift, evalArithGate, φ]
          | add u v | sub u v | mul u v =>
            have hget : ∀ w, (acc.map φ).getD w 0 = φ (acc.getD w 0) := by
              intro w
              by_cases hw : w < acc.length
              · exact list_map_getD_lt φ acc w 0 0 hw
              · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_none (Nat.le_of_not_lt hw)]; simp
            simp only [lift, evalArithGate, hget, map_add, map_sub, map_mul]
        rw [hg, ← List.map_singleton, ← List.map_append]; exact ih _
    refine ⟨Clift, by simp [Clift, ArithCircuit.WellFormed, hval, hWF1.1, hWF1.2], ?_, ?_⟩
    · simp only [Clift, ArithCircuit.size, List.length_map]
      have hsz1' : C1.gates.length ≤ 5 * (Nat.log 2 ((n + 1) ^ j.val) + 1) + 3 := hsz1
      omega
    · unfold Clift ArithCircuit.toMvPoly ArithCircuit.evalRing
      dsimp only
      have h0 := hev [] C1.gates
      simp only [List.map_nil] at h0
      rw [h0, list_map_getD_lt φ _ C1.out 0 0 (by simp [evalArithGates_length]; exact hWF1.2)]
      change φ (ArithCircuit.evalRing Polynomial.C (fun _ => Polynomial.X) C1) = _
      rw [← circuitToPoly_eq_evalRing, hpoly1]
      simp [φ]
  choose powC hpowWF hpowSz hpowPoly using hpowCirc
  set Lpow := 5 * (Nat.log 2 ((n + 1) ^ n + 1) + 1) + 3
  have hpowAll : ∀ k ≤ n,
      ∃ (gs : List (ArithGate R (n * n + 1))) (pw : List Nat),
        arithGatesValid 0 gs = true ∧
        gs.length ≤ k * Lpow ∧
        pw.length = k ∧
        ∀ j : Fin n, j.val < k →
          pw.getD j.val 0 < gs.length ∧
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (pw.getD j.val 0) 0 =
            MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨[], [], rfl, by simp, rfl, fun _ h => nomatch h⟩
    | succ k ih =>
      intro hk
      obtain ⟨gs0, pw0, hval0, hlen0, hpw0, hinv0⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin n := ⟨k, hk⟩
      let Ck := powC jk
      have hWFk := hpowWF jk
      simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWFk
      let sh := gs0.length
      set v0 := evalArithGates MvPolynomial.C MvPolynomial.X [] gs0
      have hv0L : v0.length = sh := by rw [evalArithGates_length, List.length_nil, Nat.zero_add]
      refine ⟨gs0 ++ Ck.gates.map (shiftArithGate sh), pw0 ++ [Ck.out + sh], ?_, ?_, by simp [hpw0], ?_⟩
      · rw [arithGatesValid_append, hval0, Bool.true_and, Nat.zero_add]
        simpa [sh] using shiftArithGates_valid sh 0 Ck.gates hWFk.1
      · simp only [List.length_append, List.length_map]
        have hszk' : Ck.gates.length ≤ Lpow := hpowSz jk
        have hmul : (k + 1) * Lpow = k * Lpow + Lpow := by ring
        omega
      · intro j hj
        by_cases hlt : j.val < k
        · obtain ⟨hw, hev⟩ := hinv0 j hlt
          rw [getD_append_left pw0 _ j.val 0 (by omega), evalArithGates_append,
            evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw)]
          exact ⟨by rw [List.length_append]; omega, hev⟩
        · have hjeq : j = jk := Fin.ext (show j.val = k by omega)
          subst hjeq
          rw [getD_append_right pw0 _ k 0 (by omega), hpw0, Nat.sub_self, List.getD_cons_zero]
          refine ⟨by
            dsimp only [Ck, sh]
            rw [List.length_append, List.length_map, Nat.add_comm gs0.length _]
            exact Nat.add_lt_add_right hWFk.2 gs0.length, ?_⟩
          rw [evalArithGates_append]
          have hsp := shiftArithGates_eval v0 [] Ck.gates; simp only [List.append_nil, hv0L] at hsp
          change (evalArithGates MvPolynomial.C MvPolynomial.X v0
            (Ck.gates.map (shiftArithGate sh))).getD (Ck.out + sh) 0 = _
          rw [hsp, getD_append_right v0 _ (Ck.out + sh) 0 (by omega), hv0L, Nat.add_sub_cancel]
          exact hpowPoly jk
  obtain ⟨gsP, pw, hvalP, hlenP, _, hinvP⟩ := hpowAll n le_rfl
  have hrowAdd : ∀ (i : Fin n) (gs : List (ArithGate R (n * n + 1))) (k : Nat), k ≤ n →
      arithGatesValid 0 gs = true →
      (∀ j : Fin n, pw.getD j.val 0 < gs.length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] gs).getD (pw.getD j.val 0) 0 =
          MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val)) →
      ∃ (ext : List (ArithGate R (n * n + 1))) (w : Nat),
        ext.length ≤ 3 * k + 1 ∧
        arithGatesValid 0 (gs ++ ext) = true ∧
        w < (gs ++ ext).length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] (gs ++ ext)).getD w 0 =
          ∑ j : Fin n, if j.val < k then
            MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) *
              MvPolynomial.X (finPairIdx n i j).castSucc
          else 0 := by
    intro i gs k
    induction k with
    | zero =>
      intro _ hval _
      refine ⟨[.const 0], gs.length, by simp, ?_, by simp, ?_⟩
      · rw [arithGatesValid_append, hval, Bool.true_and]; simp [arithGatesValid, ArithGate.valid]
      · rw [evalArithGates_append]; simp [evalArithGates, evalArithGate, evalArithGates_length]
    | succ k ih =>
      intro hk hval hpw
      obtain ⟨ext0, w0, hlen0, hval0, hw0, hev0⟩ := ih (Nat.le_of_succ_le hk) hval hpw
      let jk : Fin n := ⟨k, hk⟩
      set gs1 := gs ++ ext0
      set L := gs1.length
      have hpwk : pw.getD k 0 < L ∧
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs1).getD (pw.getD k 0) 0 =
            MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ k) := by
        obtain ⟨h1, h2⟩ := hpw jk
        have h1' : pw.getD k 0 < gs.length := h1
        refine ⟨by rw [show L = (gs ++ ext0).length from rfl, List.length_append]; omega, ?_⟩
        rw [show gs1 = gs ++ ext0 from rfl, evalArithGates_append,
          evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact h1)]
        exact h2
      set tail : List (ArithGate R (n * n + 1)) :=
        [.var (finPairIdx n i jk).castSucc, .mul (pw.getD k 0) L, .add w0 (L + 1)]
      refine ⟨ext0 ++ tail, L + 2, by simp [tail]; omega, ?_, ?_, ?_⟩
      · rw [← List.append_assoc, arithGatesValid_append, hval0, Bool.true_and, Nat.zero_add]
        simp only [tail, arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        have hLdef : (gs ++ ext0).length = L := rfl
        rw [hLdef]
        exact ⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      · rw [← List.append_assoc, List.length_append]
        have hLdef : (gs ++ ext0).length = L := rfl
        rw [hLdef]; simp [tail]
      · rw [← List.append_assoc, evalArithGates_append]
        set v1 := evalArithGates MvPolynomial.C MvPolynomial.X [] gs1
        have hv1L : v1.length = L := by rw [evalArithGates_length, List.length_nil, Nat.zero_add]
        simp only [tail, evalArithGates, evalArithGate, List.append_assoc]
        rw [getD_append_right v1 _ (L + 2) 0 (by omega), hv1L, show L + 2 - L = 2 by omega]
        simp only [List.singleton_append, List.getD_cons_succ, List.getD_cons_zero]
        rw [getD_append_left v1 _ w0 0 (by omega),
          getD_append_right v1 _ (L + 1) 0 (by omega), hv1L, show L + 1 - L = 1 by omega,
          List.getD_cons_succ, List.getD_cons_zero,
          getD_append_left v1 _ (pw.getD k 0) 0 (by omega),
          getD_append_right v1 _ L 0 (by omega), hv1L, Nat.sub_self, List.getD_cons_zero,
          hev0, hpwk.2]
        let f : Fin n → MvPolynomial (Fin (n * n + 1)) R := fun j =>
          MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) *
            MvPolynomial.X (finPairIdx n i j).castSucc
        change (∑ j : Fin n, if j.val < k then f j else 0) + f jk =
          ∑ j : Fin n, if j.val < k + 1 then f j else 0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jk),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ jk)]
        simp only [jk, lt_irrefl, ↓reduceIte, Nat.lt_succ_self, zero_add]
        rw [add_comm _ (f jk)]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ k := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
        simp [show j.val < k + 1 ↔ j.val < k by omega]
  have hprodRows : ∀ r ≤ n,
      ∃ (ext : List (ArithGate R (n * n + 1))) (w : Nat),
        ext.length ≤ r * (3 * n + 2) + 1 ∧
        arithGatesValid 0 (gsP ++ ext) = true ∧
        w < (gsP ++ ext).length ∧
        (evalArithGates MvPolynomial.C MvPolynomial.X [] (gsP ++ ext)).getD w 0 =
          ∏ i : Fin n, if i.val < r then
            ∑ j : Fin n,
              MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) *
                MvPolynomial.X (finPairIdx n i j).castSucc
          else 1 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨[.const 1], gsP.length, by simp, ?_, by simp, ?_⟩
      · rw [arithGatesValid_append, hvalP, Bool.true_and]; simp [arithGatesValid, ArithGate.valid]
      · rw [evalArithGates_append]; simp [evalArithGates, evalArithGate, evalArithGates_length]
    | succ r ih =>
      intro hr
      obtain ⟨ext0, w0, hlen0, hval0, hw0, hev0⟩ := ih (Nat.le_of_succ_le hr)
      let ir : Fin n := ⟨r, hr⟩
      set gs1 := gsP ++ ext0
      have hpw1 : ∀ j : Fin n, pw.getD j.val 0 < gs1.length ∧
          (evalArithGates MvPolynomial.C MvPolynomial.X [] gs1).getD (pw.getD j.val 0) 0 =
            MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) := by
        intro j
        obtain ⟨h1, h2⟩ := hinvP j j.isLt
        refine ⟨by rw [show gs1 = gsP ++ ext0 from rfl, List.length_append]; omega, ?_⟩
        rw [show gs1 = gsP ++ ext0 from rfl, evalArithGates_append,
          evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact h1)]
        exact h2
      obtain ⟨extR, wR, hlenR, hvalR, hwR, hevR⟩ := hrowAdd ir gs1 n le_rfl hval0 hpw1
      set gs2 := gs1 ++ extR
      set L2 := gs2.length
      refine ⟨ext0 ++ extR ++ [.mul w0 wR], L2, by simp; nlinarith, ?_, ?_, ?_⟩
      · rw [show gsP ++ (ext0 ++ extR ++ [.mul w0 wR]) = gs2 ++ [.mul w0 wR] by
            simp [gs1, gs2, List.append_assoc],
          arithGatesValid_append, hvalR, Bool.true_and, Nat.zero_add]
        simp only [arithGatesValid, ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simp [gs2]; omega, hwR⟩, trivial⟩
      · rw [show gsP ++ (ext0 ++ extR ++ [.mul w0 wR]) = gs2 ++ [.mul w0 wR] by
            simp [gs1, gs2, List.append_assoc], List.length_append]
        simp [L2]
      · rw [show gsP ++ (ext0 ++ extR ++ [.mul w0 wR]) = gs2 ++ [.mul w0 wR] by
            simp [gs1, gs2, List.append_assoc],
          evalArithGates_append]
        set v2 := evalArithGates MvPolynomial.C MvPolynomial.X [] gs2
        have hv2L : v2.length = L2 := by rw [evalArithGates_length, List.length_nil, Nat.zero_add]
        simp only [evalArithGates, evalArithGate]
        rw [getD_append_right v2 _ L2 0 (by omega), hv2L, Nat.sub_self, List.getD_cons_zero]
        have hw0Ev : v2.getD w0 0 =
            ∏ i : Fin n, if i.val < r then
              ∑ j : Fin n,
                MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) *
                  MvPolynomial.X (finPairIdx n i j).castSucc
            else 1 := by
          dsimp only [v2, gs2]
          rw [evalArithGates_append,
            evalArithGates_prefix_getD _ _ _ _ (by simp [evalArithGates_length]; exact hw0)]
          exact hev0
        have hwREv : v2.getD wR 0 =
            ∑ j : Fin n,
              MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) *
                MvPolynomial.X (finPairIdx n ir j).castSucc := by
          rw [hevR]
          refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
        rw [hw0Ev, hwREv]
        let rowP : Fin n → MvPolynomial (Fin (n * n + 1)) R := fun i =>
          ∑ j : Fin n, MvPolynomial.X (Fin.last (n * n)) ^ ((n + 1) ^ j.val) *
            MvPolynomial.X (finPairIdx n i j).castSucc
        change (∏ i : Fin n, if i.val < r then rowP i else 1) * rowP ir =
          ∏ i : Fin n, if i.val < r + 1 then rowP i else 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ir),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ ir)]
        simp only [ir, lt_irrefl, ↓reduceIte, Nat.lt_succ_self, one_mul]
        rw [mul_comm _ (rowP ir)]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.val ≠ r := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
        simp [show i.val < r + 1 ↔ i.val < r by omega]
  obtain ⟨ext, w, hlenE, hvalE, hwE, hevE⟩ := hprodRows n le_rfl
  refine ⟨⟨gsP ++ ext, w⟩, ?_, ?_, ?_⟩
  · rw [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hvalE, hwE⟩
  · simp only [ArithCircuit.size, List.length_append]
    have h1 : n * Lpow + (n * (3 * n + 2) + 1) ≤
        n * (5 * (Nat.log 2 ((n + 1) ^ n + 1) + 1) + 5) + 3 * n * n + 3 := by
      dsimp only [Lpow]; nlinarith
    exact (Nat.add_le_add hlenP hlenE).trans h1
  · unfold ArithCircuit.toMvPoly ArithCircuit.evalRing
    dsimp only
    rw [hevE]
    unfold kroneckerPermPoly
    refine Finset.prod_congr rfl fun i _ => by simp [i.isLt]

/-- `homogTrunc (m + 1) p - homogTrunc m p = homogComp (m + 1) p`. -/
private theorem homogTrunc_succ_sub {R : Type*} [CommRing R] {n : Nat} (m : Nat)
    (p : MvPolynomial (Fin n) R) :
    homogTrunc (m + 1) p - homogTrunc m p = homogComp (m + 1) p := by
  unfold homogTrunc
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, add_sub_cancel_left]

/-- **DJPS '21 Lemma 69 (Kronecker Homogenization-Truncation Reduction to Permanent / `VP = VNP`):**
If every circuit `C` of size `s` admits a circuit of size `≤ B s (Nat.log 2 (d + 2))` computing
`homogTrunc d C.toMvPoly`, then for every `n ≥ 1` the `n × n` symbolic permanent `permPolyFin R n`
has a division-free `ArithCircuit R (n * n)` of size
`≤ 2 * B sBound (Nat.log 2 (kroneckerTargetExp n + n + 2)) + 3` where
`sBound = n * (5 * (Nat.log 2 ((n + 1)^n + 1) + 1) + 5) + 3 * n * n + 3`. -/
theorem djps21_lemma69_kronecker_hom_trunc {R : Type*} [CommRing R] (n : Nat) (hn : 1 ≤ n)
    (B : Nat → Nat → Nat)
    (hTrunc : ∀ (C : ArithCircuit R (n * n + 1)) (d : Nat),
      C.WellFormed = true →
      ∃ Ct : ArithCircuit R (n * n + 1),
        Ct.WellFormed = true ∧
        Ct.size ≤ B C.size (Nat.log 2 (d + 2)) ∧
        Ct.toMvPoly = homogTrunc d C.toMvPoly)
    (hBmono : ∀ s1 s2 l1 l2, s1 ≤ s2 → l1 ≤ l2 → B s1 l1 ≤ B s2 l2) :
    let m := kroneckerTargetExp n + n
    let sBound := n * (5 * (Nat.log 2 ((n + 1) ^ n + 1) + 1) + 5) + 3 * n * n + 3
    ∃ Cperm : ArithCircuit R (n * n),
      Cperm.WellFormed = true ∧
      Cperm.size ≤ 2 * B sBound (Nat.log 2 (m + 2)) + 3 ∧
      Cperm.toMvPoly = permPolyFin R n := by
  set m := kroneckerTargetExp n + n
  set sBound := n * (5 * (Nat.log 2 ((n + 1) ^ n + 1) + 1) + 5) + 3 * n * n + 3
  obtain ⟨Ck, hWFk, hszk, hpolyk⟩ := kroneckerPermPoly_circuit (R := R) n
  obtain ⟨C1, hWF1, hsz1, hpoly1⟩ := hTrunc Ck m hWFk
  obtain ⟨C2, hWF2, hsz2, hpoly2⟩ := hTrunc Ck (m - 1) hWFk
  set Cneg := scaleCircuit (-1 : R) C2
  obtain ⟨hWFneg, hszneg, hpolyneg⟩ := scaleCircuit_spec (-1 : R) C2 hWF2
  set Cdiff := addCircuits C1 Cneg
  obtain ⟨hWFdiff, hszdiff, _, hpolydiff⟩ := addCircuits_spec C1 Cneg hWF1 hWFneg
  set Cperm := setLastVarOneCircuit Cdiff
  obtain ⟨hWFperm, hszperm, hpolyperm⟩ := setLastVarOneCircuit_spec Cdiff hWFdiff
  refine ⟨Cperm, hWFperm, ?_, ?_⟩
  · have hB1 : B Ck.size (Nat.log 2 (m + 2)) ≤ B sBound (Nat.log 2 (m + 2)) :=
      hBmono Ck.size sBound _ _ hszk le_rfl
    have hB2 : B Ck.size (Nat.log 2 (m - 1 + 2)) ≤ B sBound (Nat.log 2 (m + 2)) :=
      hBmono Ck.size sBound _ _ hszk (Nat.log_mono_right (by omega))
    have hs1 : Cperm.size = C1.size + C2.size + 3 := by
      dsimp only [Cperm, Cdiff, Cneg]; rw [hszperm, hszdiff, hszneg]; omega
    omega
  · have hmPos : 1 ≤ m := by dsimp only [m]; omega
    have hsubEq : homogTrunc m (kroneckerPermPoly R n) - homogTrunc (m - 1) (kroneckerPermPoly R n) =
        homogComp m (kroneckerPermPoly R n) := by
      have hm : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm]
      conv_rhs => rw [hm]
      exact homogTrunc_succ_sub (m - 1) (kroneckerPermPoly R n)
    have hdiffPoly : Cdiff.toMvPoly = homogComp m (kroneckerPermPoly R n) := by
      dsimp only [Cdiff, Cneg]
      rw [hpolydiff, hpolyneg, hpoly1, hpoly2, hpolyk, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
      exact hsubEq
    rw [hpolyperm, hdiffPoly, kroneckerPermPoly_homogComp, map_mul, map_pow, MvPolynomial.aeval_X,
      Fin.lastCases_last, one_pow, one_mul]
    have hcomp : ∀ p : MvPolynomial (Fin (n * n)) R,
        MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin (n * n)) R) MvPolynomial.X)
          (MvPolynomial.rename Fin.castSucc p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg]
      | mul_X f i hf => rw [map_mul, map_mul, hf]; simp
    exact hcomp (permPolyFin R n)


/-! ## Section 5: Constant-Free Integer SLPs (`τ`, `τ_1`) -/

/-- Constant-free integer straight-line program gate using only `{1, -, +, ×}`. -/
inductive IntSLPGate where
  | constOne : IntSLPGate
  | neg : Nat → IntSLPGate
  | add : Nat → Nat → IntSLPGate
  | sub : Nat → Nat → IntSLPGate
  | mul : Nat → Nat → IntSLPGate
deriving DecidableEq, Repr

/-- Acyclicity validity of an `IntSLPGate` at index `idx`. -/
def IntSLPGate.valid (idx : Nat) : IntSLPGate → Bool
  | .constOne => true
  | .neg u => decide (u < idx)
  | .add u v => decide (u < idx) && decide (v < idx)
  | .sub u v => decide (u < idx) && decide (v < idx)
  | .mul u v => decide (u < idx) && decide (v < idx)

/-- Acyclicity validity for a list of `IntSLPGate`s starting at index `idx`. -/
def intSLPGatesValid : Nat → List IntSLPGate → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && intSLPGatesValid (idx + 1) gs

/-- Evaluate one `IntSLPGate` against previously computed wire values. -/
def evalIntSLPGate (vals : List Int) : IntSLPGate → Int
  | .constOne => 1
  | .neg u => -(vals.getD u 0)
  | .add u v => vals.getD u 0 + vals.getD v 0
  | .sub u v => vals.getD u 0 - vals.getD v 0
  | .mul u v => vals.getD u 0 * vals.getD v 0

/-- Sequentially evaluate a list of `IntSLPGate`s starting from accumulator `acc`. -/
def evalIntSLPGates : List Int → List IntSLPGate → List Int
  | acc, [] => acc
  | acc, g :: gs => evalIntSLPGates (acc ++ [evalIntSLPGate acc g]) gs

/-- Constant-free integer straight-line program (`IntSLP`). -/
structure IntSLP where
  gates : List IntSLPGate
  out : Nat

/-- Well-formedness of an `IntSLP`. -/
def IntSLP.WellFormed (P : IntSLP) : Bool :=
  intSLPGatesValid 0 P.gates && decide (P.out < P.gates.length)

/-- Number of gates in an `IntSLP`. -/
def IntSLP.size (P : IntSLP) : Nat := P.gates.length

/-- Integer value computed by an `IntSLP`. -/
def IntSLP.eval (P : IntSLP) : Int := (evalIntSLPGates [] P.gates).getD P.out 0

/-- **DJPS '21 Definition 28 (`τ(z) ≤ s`):** integer `z` admits a well-formed `IntSLP` of size
`≤ s`. -/
def HasIntSLPSizeLe (s : Nat) (z : Int) : Prop :=
  ∃ P : IntSLP, P.WellFormed = true ∧ P.size ≤ s ∧ P.eval = z

/-- **DJPS '21 Definitions 33–34 (`τ_1(z) ≤ s`):** some nonzero multiple `b * z` admits an
`IntSLP` of size `≤ s`. -/
def HasUltimateIntSLPSizeLe (s : Nat) (z : Int) : Prop :=
  ∃ b : Int, b ≠ 0 ∧ HasIntSLPSizeLe s (b * z)

/-- Append decomposition of `intSLPGatesValid`. -/
theorem intSLPGatesValid_append (idx : Nat) (l1 l2 : List IntSLPGate) :
    intSLPGatesValid idx (l1 ++ l2) =
      (intSLPGatesValid idx l1 && intSLPGatesValid (idx + l1.length) l2) := by
  induction l1 generalizing idx with
  | nil => simp [intSLPGatesValid]
  | cons g gs ih =>
    simp only [List.cons_append, intSLPGatesValid, List.length_cons, ih, Bool.and_assoc]
    rw [show idx + 1 + gs.length = idx + (gs.length + 1) by omega]

/-- Append decomposition of `evalIntSLPGates`. -/
theorem evalIntSLPGates_append (acc : List Int) (l1 l2 : List IntSLPGate) :
    evalIntSLPGates acc (l1 ++ l2) = evalIntSLPGates (evalIntSLPGates acc l1) l2 := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- Output length of `evalIntSLPGates`. -/
theorem evalIntSLPGates_length (acc : List Int) (gs : List IntSLPGate) :
    (evalIntSLPGates acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalIntSLPGates]
  | cons g gs ih =>
    simp only [evalIntSLPGates, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Prefix preservation of `evalIntSLPGates`. -/
theorem evalIntSLPGates_prefix_getD (acc : List Int) (gs : List IntSLPGate) (i : Nat)
    (hi : i < acc.length) :
    (evalIntSLPGates acc gs).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalIntSLPGates]
    rw [ih (acc ++ [evalIntSLPGate acc g]) (by simp; omega), getD_append_left acc _ i 0 hi]

/-- Monotonicity of `HasIntSLPSizeLe` in the size bound. -/
theorem hasIntSLPSizeLe_mono {s1 s2 : Nat} {z : Int} (hle : s1 ≤ s2)
    (h : HasIntSLPSizeLe s1 z) : HasIntSLPSizeLe s2 z := by
  obtain ⟨P, hWF, hsz, hev⟩ := h
  exact ⟨P, hWF, hsz.trans hle, hev⟩

/-- Monotonicity of `HasUltimateIntSLPSizeLe` in the size bound. -/
theorem hasUltimateIntSLPSizeLe_mono {s1 s2 : Nat} {z : Int} (hle : s1 ≤ s2)
    (h : HasUltimateIntSLPSizeLe s1 z) : HasUltimateIntSLPSizeLe s2 z := by
  obtain ⟨b, hb, hs⟩ := h
  exact ⟨b, hb, hasIntSLPSizeLe_mono hle hs⟩

/-- `HasIntSLPSizeLe 1 1`. -/
theorem hasIntSLPSizeLe_one : HasIntSLPSizeLe 1 1 :=
  ⟨⟨[.constOne], 0⟩, by decide, le_rfl, rfl⟩

/-- `HasIntSLPSizeLe 2 0`. -/
theorem hasIntSLPSizeLe_zero : HasIntSLPSizeLe 2 0 :=
  ⟨⟨[.constOne, .sub 0 0], 1⟩, by decide, le_rfl, rfl⟩

/-- Shift wire indices of an `IntSLPGate` by `sh`. -/
private def shiftIntSLPGate (sh : Nat) : IntSLPGate → IntSLPGate
  | .constOne => .constOne
  | .neg u => .neg (u + sh)
  | .add u v => .add (u + sh) (v + sh)
  | .sub u v => .sub (u + sh) (v + sh)
  | .mul u v => .mul (u + sh) (v + sh)

private theorem shiftIntSLPGates_valid (sh idx : Nat) (gs : List IntSLPGate)
    (h : intSLPGatesValid idx gs = true) :
    intSLPGatesValid (idx + sh) (gs.map (shiftIntSLPGate sh)) = true := by
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
    simp only [intSLPGatesValid, Bool.and_eq_true] at h
    simp only [List.map_cons, intSLPGatesValid, Bool.and_eq_true]
    refine ⟨?_, by rw [show idx + sh + 1 = idx + 1 + sh by omega]; exact ih _ h.2⟩
    cases g with
    | constOne => rfl
    | neg u =>
      simp only [IntSLPGate.valid, decide_eq_true_eq] at h
      simp only [shiftIntSLPGate, IntSLPGate.valid, decide_eq_true_eq]; omega
    | add u v | sub u v | mul u v =>
      simp only [IntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [shiftIntSLPGate, IntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem shiftIntSLPGates_eval (v1 acc : List Int) (gs : List IntSLPGate) :
    evalIntSLPGates (v1 ++ acc) (gs.map (shiftIntSLPGate v1.length)) =
      v1 ++ evalIntSLPGates acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalIntSLPGates]
    have hg : evalIntSLPGate (v1 ++ acc) (shiftIntSLPGate v1.length g) =
        evalIntSLPGate acc g := by
      cases g with
      | constOne => rfl
      | neg u =>
        simp only [shiftIntSLPGate, evalIntSLPGate,
          getD_append_right v1 acc (u + v1.length) 0 (by omega), Nat.add_sub_cancel]
      | add u v | sub u v | mul u v =>
        simp only [shiftIntSLPGate, evalIntSLPGate,
          getD_append_right v1 acc (u + v1.length) 0 (by omega),
          getD_append_right v1 acc (v + v1.length) 0 (by omega), Nat.add_sub_cancel]
    rw [hg, List.append_assoc]; exact ih _

private theorem evalIntSLPGates_singleton (v : List Int) (g : IntSLPGate) :
    (evalIntSLPGates v [g]).getD v.length 0 = evalIntSLPGate v g := by
  simp only [evalIntSLPGates]
  rw [getD_append_right v _ v.length 0 le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- Append a single unary gate referencing `P.out` onto a well-formed `IntSLP`. -/
private theorem appendUnaryIntSLP {s : Nat} {z : Int} (op : Nat → IntSLPGate) (f : Int → Int)
    (hvalid : ∀ idx u, u < idx → (op u).valid idx = true)
    (heval : ∀ vals u, evalIntSLPGate vals (op u) = f (vals.getD u 0))
    (h : HasIntSLPSizeLe s z) : HasIntSLPSizeLe (s + 1) (f z) := by
  obtain ⟨P, hWF, hsz, hev⟩ := h
  simp only [IntSLP.size] at hsz
  simp only [IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  refine ⟨⟨P.gates ++ [op P.out], P.gates.length⟩, ?_, by simp [IntSLP.size]; omega, ?_⟩
  · simp only [IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, intSLPGatesValid_append,
      hWF.1, Bool.true_and, Nat.zero_add, List.length_append, List.length_singleton]
    exact ⟨by simp [intSLPGatesValid, hvalid _ _ hWF.2], by omega⟩
  · simp only [IntSLP.eval, evalIntSLPGates_append]
    have hvL : (evalIntSLPGates [] P.gates).length = P.gates.length := by
      rw [evalIntSLPGates_length]; simp
    rw [← hvL, evalIntSLPGates_singleton, heval]; exact congrArg f hev

/-- Negation costs at most `1` extra gate in an `IntSLP`. -/
theorem hasIntSLPSizeLe_neg {s : Nat} {z : Int} (h : HasIntSLPSizeLe s z) :
    HasIntSLPSizeLe (s + 1) (-z) :=
  appendUnaryIntSLP .neg (fun x => -x) (fun _ _ hu => by simp [IntSLPGate.valid, hu])
    (fun _ _ => rfl) h

/-- Generic binary combination (`add`/`sub`/`mul`) of two `IntSLP`s in `s1 + s2 + 1` gates. -/
private theorem combineIntSLP_spec (op : Nat → Nat → IntSLPGate) (f : Int → Int → Int)
    (hvalid : ∀ idx u v, u < idx → v < idx → (op u v).valid idx = true)
    (heval : ∀ vals u v, evalIntSLPGate vals (op u v) = f (vals.getD u 0) (vals.getD v 0))
    {s1 s2 : Nat} {z1 z2 : Int} (h1 : HasIntSLPSizeLe s1 z1) (h2 : HasIntSLPSizeLe s2 z2) :
    HasIntSLPSizeLe (s1 + s2 + 1) (f z1 z2) := by
  obtain ⟨P1, hWF1, hsz1, hev1⟩ := h1; obtain ⟨P2, hWF2, hsz2, hev2⟩ := h2
  simp only [IntSLP.size] at hsz1 hsz2
  simp only [IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF1 hWF2
  let sh := P1.gates.length; set v1 := evalIntSLPGates [] P1.gates
  have hv1L : v1.length = sh := by rw [evalIntSLPGates_length]; simp [sh]
  let P : IntSLP :=
    { gates := P1.gates ++ P2.gates.map (shiftIntSLPGate sh) ++ [op P1.out (P2.out + sh)]
      out := sh + P2.gates.length }
  refine ⟨P, ?_, by simp [P, IntSLP.size, sh]; omega, ?_⟩
  · simp only [P, IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, intSLPGatesValid_append,
      hWF1.1, Bool.true_and, Nat.zero_add, List.length_append, List.length_map, List.length_singleton]
    exact ⟨⟨by simpa [sh] using shiftIntSLPGates_valid sh 0 P2.gates hWF2.1,
      by simp only [intSLPGatesValid, Bool.and_eq_true]; exact ⟨hvalid _ _ _ (by omega) (by omega), trivial⟩⟩,
      by omega⟩
  · unfold IntSLP.eval; dsimp only [P]; rw [evalIntSLPGates_append, evalIntSLPGates_append]
    have hsp := shiftIntSLPGates_eval v1 [] P2.gates; simp only [List.append_nil, hv1L] at hsp
    change (evalIntSLPGates (evalIntSLPGates v1 (P2.gates.map (shiftIntSLPGate sh)))
      [op P1.out (P2.out + sh)]).getD (sh + P2.gates.length) 0 = f z1 z2
    rw [hsp]; set v2 := evalIntSLPGates [] P2.gates
    have hv12L : (v1 ++ v2).length = sh + P2.gates.length := by simp [v2, hv1L, evalIntSLPGates_length]
    rw [← hv12L, evalIntSLPGates_singleton, heval, getD_append_left v1 v2 P1.out 0 (by omega),
      getD_append_right v1 v2 (P2.out + sh) 0 (by omega), hv1L, Nat.add_sub_cancel]
    exact congrArg₂ f hev1 hev2

/-- Addition of two `IntSLP`s costs `s1 + s2 + 1`. -/
theorem hasIntSLPSizeLe_add {s1 s2 : Nat} {z1 z2 : Int}
    (h1 : HasIntSLPSizeLe s1 z1) (h2 : HasIntSLPSizeLe s2 z2) :
    HasIntSLPSizeLe (s1 + s2 + 1) (z1 + z2) :=
  combineIntSLP_spec .add (· + ·) (fun _ _ _ hu hv => by simp [IntSLPGate.valid, hu, hv])
    (fun _ _ _ => rfl) h1 h2

/-- Subtraction of two `IntSLP`s costs `s1 + s2 + 1`. -/
theorem hasIntSLPSizeLe_sub {s1 s2 : Nat} {z1 z2 : Int}
    (h1 : HasIntSLPSizeLe s1 z1) (h2 : HasIntSLPSizeLe s2 z2) :
    HasIntSLPSizeLe (s1 + s2 + 1) (z1 - z2) :=
  combineIntSLP_spec .sub (· - ·) (fun _ _ _ hu hv => by simp [IntSLPGate.valid, hu, hv])
    (fun _ _ _ => rfl) h1 h2

/-- Multiplication of two `IntSLP`s costs `s1 + s2 + 1`. -/
theorem hasIntSLPSizeLe_mul {s1 s2 : Nat} {z1 z2 : Int}
    (h1 : HasIntSLPSizeLe s1 z1) (h2 : HasIntSLPSizeLe s2 z2) :
    HasIntSLPSizeLe (s1 + s2 + 1) (z1 * z2) :=
  combineIntSLP_spec .mul (· * ·) (fun _ _ _ hu hv => by simp [IntSLPGate.valid, hu, hv])
    (fun _ _ _ => rfl) h1 h2

/-- Squaring an `IntSLP` costs only `1` additional gate (`s + 1`). -/
theorem hasIntSLPSizeLe_sq {s : Nat} {z : Int} (h : HasIntSLPSizeLe s z) :
    HasIntSLPSizeLe (s + 1) (z * z) :=
  appendUnaryIntSLP (fun u => .mul u u) (fun x => x * x)
    (fun _ _ hu => by simp [IntSLPGate.valid, hu]) (fun _ _ => rfl) h

/-- Raising an `IntSLP` to any power `k : Nat` via repeated multiplication (`s + k + 1` gates). -/
theorem hasIntSLPSizeLe_pow {s : Nat} {z : Int} (h : HasIntSLPSizeLe s z) (k : Nat) :
    HasIntSLPSizeLe (s + k + 1) (z ^ k) := by
  obtain ⟨P, hWF, hsz, hev⟩ := h; simp only [IntSLP.size] at hsz
  simp only [IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  have hrec : ∀ m : Nat, ∃ (ext : List IntSLPGate) (w : Nat), ext.length = m + 1 ∧
      intSLPGatesValid 0 (P.gates ++ ext) = true ∧ w < (P.gates ++ ext).length ∧
      (evalIntSLPGates [] (P.gates ++ ext)).getD w 0 = z ^ m := by
    intro m; induction m with
    | zero =>
      refine ⟨[.constOne], P.gates.length, rfl,
        by rw [intSLPGatesValid_append, hWF.1, Bool.true_and]; simp [intSLPGatesValid, IntSLPGate.valid],
        by simp, ?_⟩
      rw [evalIntSLPGates_append]
      have hvL : (evalIntSLPGates [] P.gates).length = P.gates.length := by rw [evalIntSLPGates_length]; simp
      rw [← hvL, evalIntSLPGates_singleton]; simp [evalIntSLPGate]
    | succ m ih =>
      obtain ⟨ext0, w0, hlen0, hval0, hw0, hev0⟩ := ih; set gs1 := P.gates ++ ext0
      refine ⟨ext0 ++ [.mul w0 P.out], gs1.length, by simp [hlen0], ?_,
        by rw [← List.append_assoc, List.length_append]; simp, ?_⟩
      · rw [← List.append_assoc, intSLPGatesValid_append, hval0, Bool.true_and, Nat.zero_add]
        simp only [intSLPGatesValid, IntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hw0, by simp; omega⟩, trivial⟩
      · rw [← List.append_assoc, evalIntSLPGates_append]
        set v1 := evalIntSLPGates [] gs1
        have hv1L : v1.length = gs1.length := by rw [evalIntSLPGates_length]; simp
        rw [← hv1L, evalIntSLPGates_singleton]
        have hpOut : v1.getD P.out 0 = z := by
          dsimp only [v1, gs1]
          rw [evalIntSLPGates_append,
            evalIntSLPGates_prefix_getD _ _ _ (by rw [evalIntSLPGates_length]; simp; exact hWF.2)]
          exact hev
        simp only [evalIntSLPGate, hev0, hpOut, pow_succ]
  obtain ⟨ext, w, hlen, hval, hw, hevE⟩ := hrec k
  exact ⟨⟨P.gates ++ ext, w⟩, by rw [IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hval, hw⟩,
    by simp [IntSLP.size, hlen]; omega, hevE⟩

/-- Any natural number `n : Nat` has a binary-expansion `IntSLP` of size
`≤ 3 * (Nat.log 2 n + 1) + 2`. -/
theorem hasIntSLPSizeLe_of_nat (n : Nat) :
    HasIntSLPSizeLe (3 * (Nat.log 2 n + 1) + 2) (n : Int) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact hasIntSLPSizeLe_mono (by omega) hasIntSLPSizeLe_zero
    · by_cases hn1 : n = 1
      · subst hn1; exact hasIntSLPSizeLe_mono (by omega) hasIntSLPSizeLe_one
      · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hlog : Nat.log 2 (n / 2) + 1 ≤ Nat.log 2 n := by
          have h1 : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
          exact Nat.le_log_of_pow_le (by decide) (by rw [pow_succ]; omega)
        have hhd := appendUnaryIntSLP (fun u => .add u u) (fun x => x + x)
          (fun _ _ hu => by simp [IntSLPGate.valid, hu]) (fun _ _ => rfl) (ih (n / 2) hlt)
        by_cases heven : n % 2 = 0
        · have heq : (↑(n / 2) : Int) + ↑(n / 2) = (n : Int) := by omega
          rw [heq] at hhd; exact hasIntSLPSizeLe_mono (by omega) hhd
        · have h1 := hasIntSLPSizeLe_add hhd hasIntSLPSizeLe_one
          have heq : ((↑(n / 2) : Int) + ↑(n / 2)) + 1 = (n : Int) := by omega
          rw [heq] at h1; exact hasIntSLPSizeLe_mono (by omega) h1

/-- Evaluating any constant-free univariate `ArithCircuit ℤ 1` at `x = 1` compiles directly to an
`IntSLP` of size `≤ 3 * C.size + 3`. -/
theorem hasIntSLPSizeLe_of_constFree_circuit_eval_one (C : ArithCircuit Int 1)
    (hWF : C.WellFormed = true) (hCF : circuitIsConstFree C) :
    HasIntSLPSizeLe (3 * C.size + 3) ((circuitToPoly C).eval 1) := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  let base : List IntSLPGate := [.constOne, .neg 0, .sub 0 0]
  let mapG : ArithGate Int 1 → IntSLPGate
    | .const c => if c = 1 then .add 0 2 else if c = -1 then .add 1 2 else .add 2 2
    | .var _ => .add 0 2
    | .add u v => .add (u + 3) (v + 3)
    | .sub u v => .sub (u + 3) (v + 3)
    | .mul u v => .mul (u + 3) (v + 3)
  have hmv : ∀ (idx : Nat) (gs : List (ArithGate Int 1)),
      arithGatesValid idx gs = true → intSLPGatesValid (idx + 3) (gs.map mapG) = true := by
    intro idx gs; induction gs generalizing idx with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro h; simp only [arithGatesValid, Bool.and_eq_true] at h
      simp only [List.map_cons, intSLPGatesValid, Bool.and_eq_true]
      refine ⟨?_, by rw [show idx + 3 + 1 = idx + 1 + 3 by omega]; exact ih _ h.2⟩
      cases g with
      | const c =>
        dsimp only [mapG]; split <;> [simp [IntSLPGate.valid]; split <;> simp [IntSLPGate.valid]]
      | var _ => simp [mapG, IntSLPGate.valid]
      | add u v | sub u v | mul u v =>
        simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [mapG, IntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hmev : ∀ (acc : List Int) (gs : List (ArithGate Int 1)),
      arithGatesConstFree gs →
      evalIntSLPGates ([1, -1, 0] ++ acc) (gs.map mapG) =
        [1, -1, 0] ++ evalArithGates id (fun _ => (1 : Int)) acc gs := by
    intro acc gs; induction gs generalizing acc with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro hcf
      have hgcf := hcf g (List.mem_cons_self ..)
      have hgscf : arithGatesConstFree gs := fun g' hg' => hcf g' (List.mem_cons_of_mem _ hg')
      simp only [List.map_cons, evalIntSLPGates, evalArithGates]
      have hg : evalIntSLPGate ([1, -1, 0] ++ acc) (mapG g) =
          evalArithGate id (fun _ => (1 : Int)) acc g := by
        cases g with
        | const c => rcases hgcf with rfl | rfl | rfl <;> rfl
        | var _ => rfl
        | add u v | sub u v | mul u v =>
          have h3 : ([1, -1, 0] : List Int).length = 3 := rfl
          simp only [mapG, evalIntSLPGate, evalArithGate,
            getD_append_right [1, -1, 0] acc (u + 3) 0 (by rw [h3]; omega),
            getD_append_right [1, -1, 0] acc (v + 3) 0 (by rw [h3]; omega),
            h3, Nat.add_sub_cancel]
      rw [hg, List.append_assoc]; exact ih _ hgscf
  refine ⟨⟨base ++ C.gates.map mapG, C.out + 3⟩, ?_,
    by simp [IntSLP.size, ArithCircuit.size, base]; omega, ?_⟩
  · simp only [IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, intSLPGatesValid_append,
      Nat.zero_add, List.length_append, List.length_map]
    exact ⟨⟨by decide, by simpa [base] using hmv 0 C.gates hWF.1⟩, by simp [base]; omega⟩
  · unfold IntSLP.eval; dsimp only
    rw [evalIntSLPGates_append, show evalIntSLPGates [] base = [1, -1, 0] from rfl]
    have hsp := hmev [] C.gates hCF; simp only [List.append_nil] at hsp
    rw [hsp, getD_append_right [1, -1, 0] _ (C.out + 3) 0 (by simp),
      show ([1, -1, 0] : List Int).length = 3 from rfl, Nat.add_sub_cancel]
    have hmap := map_evalArithGates (Polynomial.evalRingHom (1 : Int)) Polynomial.C
      (fun _ => Polynomial.X) [] C.gates
    simp only [List.map_nil] at hmap
    have hcomp : evalArithGates (fun c => (Polynomial.evalRingHom (1 : Int)) (Polynomial.C c))
        (fun _ => (Polynomial.evalRingHom (1 : Int)) Polynomial.X) [] C.gates =
        evalArithGates id (fun _ => (1 : Int)) [] C.gates := by
      congr 1
      · funext c; simp
      · funext _; simp
    rw [← hcomp, ← hmap,
      list_map_getD_lt _ _ C.out 0 0 (by simp [evalArithGates_length]; exact hWF.2),
      circuitToPoly_eq_evalRing]; rfl


/-! ## Section 6: Division SLPs (`Prop 58`), Rational Comparison (`Lemma 59`), & `PosSLP` (`Theorem 60`) -/

/-- Constant-free rational straight-line program gate allowing division (`{1, -, +, -, ×, /}`). -/
inductive DivIntSLPGate where
  | constOne : DivIntSLPGate
  | neg : Nat → DivIntSLPGate
  | add : Nat → Nat → DivIntSLPGate
  | sub : Nat → Nat → DivIntSLPGate
  | mul : Nat → Nat → DivIntSLPGate
  | div : Nat → Nat → DivIntSLPGate
deriving DecidableEq, Repr

/-- Acyclicity validity of a `DivIntSLPGate` at index `idx`. -/
def DivIntSLPGate.valid (idx : Nat) : DivIntSLPGate → Bool
  | .constOne => true
  | .neg u => decide (u < idx)
  | .add u v => decide (u < idx) && decide (v < idx)
  | .sub u v => decide (u < idx) && decide (v < idx)
  | .mul u v => decide (u < idx) && decide (v < idx)
  | .div u v => decide (u < idx) && decide (v < idx)

/-- Acyclicity validity for a list of `DivIntSLPGate`s starting at index `idx`. -/
def divIntSLPGatesValid : Nat → List DivIntSLPGate → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && divIntSLPGatesValid (idx + 1) gs

/-- Evaluate one `DivIntSLPGate` over `ℚ` against previously computed wire values. -/
def evalDivIntSLPGate (vals : List ℚ) : DivIntSLPGate → ℚ
  | .constOne => 1
  | .neg u => -(vals.getD u 0)
  | .add u v => vals.getD u 0 + vals.getD v 0
  | .sub u v => vals.getD u 0 - vals.getD v 0
  | .mul u v => vals.getD u 0 * vals.getD v 0
  | .div u v => vals.getD u 0 / vals.getD v 0

/-- Sequentially evaluate a list of `DivIntSLPGate`s over `ℚ`. -/
def evalDivIntSLPGates : List ℚ → List DivIntSLPGate → List ℚ
  | acc, [] => acc
  | acc, g :: gs => evalDivIntSLPGates (acc ++ [evalDivIntSLPGate acc g]) gs

/-- Nonzero-denominator well-definedness along evaluation of a `DivIntSLPGate` list. -/
def divIntSLPGatesNonzeroDiv : List ℚ → List DivIntSLPGate → Prop
  | _, [] => True
  | acc, g :: gs =>
      (match g with | .div _ v => acc.getD v 0 ≠ 0 | _ => True) ∧
      divIntSLPGatesNonzeroDiv (acc ++ [evalDivIntSLPGate acc g]) gs

/-- Constant-free rational straight-line program with divisions (`DivIntSLP`). -/
structure DivIntSLP where
  gates : List DivIntSLPGate
  out : Nat

/-- Size (number of gates) of a `DivIntSLP`. -/
def DivIntSLP.size (P : DivIntSLP) : Nat := P.gates.length

/-- Well-formedness of a `DivIntSLP`: acyclicity, valid output wire, and nonzero denominators. -/
def DivIntSLP.WellFormed (P : DivIntSLP) : Prop :=
  divIntSLPGatesValid 0 P.gates = true ∧ P.out < P.gates.length ∧ divIntSLPGatesNonzeroDiv [] P.gates

/-- Rational value computed by a `DivIntSLP`. -/
def DivIntSLP.eval (P : DivIntSLP) : ℚ := (evalDivIntSLPGates [] P.gates).getD P.out 0

/-- **DJPS '21 Problem 56 (`PosSLP`):** positivity predicate for a division-free `IntSLP`. -/
def isPosSLP (P : IntSLP) : Prop := 0 < P.eval

private theorem divIntSLPGatesValid_append (idx : Nat) (l1 l2 : List DivIntSLPGate) :
    divIntSLPGatesValid idx (l1 ++ l2) =
      (divIntSLPGatesValid idx l1 && divIntSLPGatesValid (idx + l1.length) l2) := by
  induction l1 generalizing idx with
  | nil => simp [divIntSLPGatesValid]
  | cons g gs ih =>
    simp only [List.cons_append, divIntSLPGatesValid, List.length_cons, ih, Bool.and_assoc]
    rw [show idx + 1 + gs.length = idx + (gs.length + 1) by omega]
private theorem evalDivIntSLPGates_append (acc : List ℚ) (l1 l2 : List DivIntSLPGate) :
    evalDivIntSLPGates acc (l1 ++ l2) = evalDivIntSLPGates (evalDivIntSLPGates acc l1) l2 := by
  induction l1 generalizing acc with | nil => rfl | cons _ _ ih => exact ih _
private theorem evalDivIntSLPGates_length (acc : List ℚ) (gs : List DivIntSLPGate) :
    (evalDivIntSLPGates acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalDivIntSLPGates]
  | cons _ _ ih => simp only [evalDivIntSLPGates, ih, List.length_append, List.length_cons,
      List.length_nil]; omega
private theorem evalDivIntSLPGates_prefix_getD (acc : List ℚ) (gs : List DivIntSLPGate) (i : Nat)
    (hi : i < acc.length) :
    (evalDivIntSLPGates acc gs).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalDivIntSLPGates]
    rw [ih (acc ++ [evalDivIntSLPGate acc g]) (by simp; omega), getD_append_left acc _ i 0 hi]
private theorem evalDivIntSLPGates_singleton (v : List ℚ) (g : DivIntSLPGate) :
    (evalDivIntSLPGates v [g]).getD v.length 0 = evalDivIntSLPGate v g := by
  simp only [evalDivIntSLPGates]
  rw [getD_append_right v _ v.length 0 le_rfl, Nat.sub_self, List.getD_cons_zero]
private theorem divIntSLPGatesNonzeroDiv_append (acc : List ℚ) (l1 l2 : List DivIntSLPGate) :
    divIntSLPGatesNonzeroDiv acc (l1 ++ l2) ↔
      divIntSLPGatesNonzeroDiv acc l1 ∧
      divIntSLPGatesNonzeroDiv (evalDivIntSLPGates acc l1) l2 := by
  induction l1 generalizing acc with
  | nil => simp [divIntSLPGatesNonzeroDiv, evalDivIntSLPGates]
  | cons _ _ ih => simp only [List.cons_append, divIntSLPGatesNonzeroDiv, evalDivIntSLPGates, ih,
      and_assoc]

/-- Compile one `DivIntSLPGate` at index `i` into exactly `6` division-free `IntSLPGate`s storing
the numerator at `6 * i + 4` and the nonzero denominator at `6 * i + 5`. -/
def compileDivGate6 (i : Nat) : DivIntSLPGate → List IntSLPGate
  | .constOne => [.constOne, .constOne, .constOne, .constOne, .constOne, .constOne]
  | .neg u => [.constOne, .constOne, .constOne, .constOne, .neg (6 * u + 4),
      .mul (6 * u + 5) (6 * i)]
  | .add u v => [.mul (6 * u + 4) (6 * v + 5), .mul (6 * v + 4) (6 * u + 5), .constOne, .constOne,
      .add (6 * i) (6 * i + 1), .mul (6 * u + 5) (6 * v + 5)]
  | .sub u v => [.mul (6 * u + 4) (6 * v + 5), .mul (6 * v + 4) (6 * u + 5), .constOne, .constOne,
      .sub (6 * i) (6 * i + 1), .mul (6 * u + 5) (6 * v + 5)]
  | .mul u v => [.constOne, .constOne, .constOne, .constOne, .mul (6 * u + 4) (6 * v + 4),
      .mul (6 * u + 5) (6 * v + 5)]
  | .div u v => [.constOne, .constOne, .constOne, .constOne, .mul (6 * u + 4) (6 * v + 5),
      .mul (6 * u + 5) (6 * v + 4)]

/-- Compile a `DivIntSLPGate` list starting at index `i` into a `6 * gs.length`-gate division-free
`IntSLPGate` list. -/
def compileDivGates6 : Nat → List DivIntSLPGate → List IntSLPGate
  | _, [] => []
  | i, g :: gs => compileDivGate6 i g ++ compileDivGates6 (i + 1) gs

private theorem compileDivGate6_length (i : Nat) (g : DivIntSLPGate) :
    (compileDivGate6 i g).length = 6 := by cases g <;> rfl

private theorem compileDivGates6_length (i : Nat) (gs : List DivIntSLPGate) :
    (compileDivGates6 i gs).length = 6 * gs.length := by
  induction gs generalizing i with
  | nil => simp [compileDivGates6]
  | cons g gs ih =>
    simp only [compileDivGates6, List.length_append, compileDivGate6_length, ih, List.length_cons]
    omega

private theorem compileDivGates6_valid (i : Nat) (gs : List DivIntSLPGate)
    (hval : divIntSLPGatesValid i gs = true) :
    intSLPGatesValid (6 * i) (compileDivGates6 i gs) = true := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    simp only [divIntSLPGatesValid, Bool.and_eq_true] at hval
    simp only [compileDivGates6, intSLPGatesValid_append, compileDivGate6_length, Bool.and_eq_true]
    refine ⟨?_, by rw [show 6 * i + 6 = 6 * (i + 1) by omega]; exact ih (i + 1) hval.2⟩
    cases g with
    | constOne => simp [compileDivGate6, intSLPGatesValid, IntSLPGate.valid]
    | neg u =>
      simp only [DivIntSLPGate.valid, decide_eq_true_eq] at hval
      simp only [compileDivGate6, intSLPGatesValid, IntSLPGate.valid, Bool.and_eq_true,
        Bool.true_and, Bool.and_true, decide_eq_true_eq]
      refine ⟨by omega, by omega, by omega⟩
    | add u v | sub u v | mul u v | div u v =>
      simp only [DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      simp only [compileDivGate6, intSLPGatesValid, IntSLPGate.valid, Bool.and_eq_true,
        Bool.true_and, Bool.and_true, decide_eq_true_eq]
      repeat first | apply And.intro | omega

private theorem evalIntSLPGates_six (accZ : List Int) (i : Nat) (hlen : accZ.length = 6 * i)
    (g0 g1 g2 g3 g4 g5 : IntSLPGate) :
    let w0 := evalIntSLPGate accZ g0
    let w1 := evalIntSLPGate (accZ ++ [w0]) g1
    let w2 := evalIntSLPGate (accZ ++ [w0, w1]) g2
    let w3 := evalIntSLPGate (accZ ++ [w0, w1, w2]) g3
    let w4 := evalIntSLPGate (accZ ++ [w0, w1, w2, w3]) g4
    let w5 := evalIntSLPGate (accZ ++ [w0, w1, w2, w3, w4]) g5
    (evalIntSLPGates accZ [g0, g1, g2, g3, g4, g5]).getD (6 * i + 4) 0 = w4 ∧
    (evalIntSLPGates accZ [g0, g1, g2, g3, g4, g5]).getD (6 * i + 5) 0 = w5 := by
  simp only [evalIntSLPGates, List.append_assoc, List.cons_append, List.nil_append]
  constructor
  · rw [getD_append_right accZ _ (6 * i + 4) 0 (by omega), hlen,
      show 6 * i + 4 - 6 * i = 4 by omega]; rfl
  · rw [getD_append_right accZ _ (6 * i + 5) 0 (by omega), hlen,
      show 6 * i + 5 - 6 * i = 5 by omega]; rfl

private theorem compileDivGates6_eval_invariant :
    ∀ (gs : List DivIntSLPGate) (accQ : List ℚ) (accZ : List Int),
      accZ.length = 6 * accQ.length →
      divIntSLPGatesValid accQ.length gs = true →
      divIntSLPGatesNonzeroDiv accQ gs →
      (∀ k < accQ.length,
        accZ.getD (6 * k + 5) 0 ≠ 0 ∧
        accQ.getD k 0 = (accZ.getD (6 * k + 4) 0 : ℚ) / (accZ.getD (6 * k + 5) 0 : ℚ)) →
      ∀ k < (evalDivIntSLPGates accQ gs).length,
        (evalIntSLPGates accZ (compileDivGates6 accQ.length gs)).getD (6 * k + 5) 0 ≠ 0 ∧
        (evalDivIntSLPGates accQ gs).getD k 0 =
          ((evalIntSLPGates accZ (compileDivGates6 accQ.length gs)).getD (6 * k + 4) 0 : ℚ) /
          ((evalIntSLPGates accZ (compileDivGates6 accQ.length gs)).getD (6 * k + 5) 0 : ℚ) := by
  intro gs; induction gs with
  | nil => intro accQ accZ _ _ _ hinv k hk; exact hinv k hk
  | cons g gs ih =>
    intro accQ accZ hlen hval hnz hinv
    simp only [divIntSLPGatesValid, Bool.and_eq_true] at hval
    simp only [divIntSLPGatesNonzeroDiv] at hnz
    set i := accQ.length
    set vNew := evalDivIntSLPGate accQ g
    set accQ' := accQ ++ [vNew]
    set accZ' := evalIntSLPGates accZ (compileDivGate6 i g)
    have hQ'Len : accQ'.length = i + 1 := by simp [accQ', i]
    have hZ'Len : accZ'.length = 6 * accQ'.length := by
      simp only [accZ', evalIntSLPGates_length, compileDivGate6_length, hlen, hQ'Len, i]; omega
    have hstepInv : ∀ k < accQ'.length,
        accZ'.getD (6 * k + 5) 0 ≠ 0 ∧
        accQ'.getD k 0 = (accZ'.getD (6 * k + 4) 0 : ℚ) / (accZ'.getD (6 * k + 5) 0 : ℚ) := by
      intro k hk
      by_cases hki : k < i
      · rw [getD_append_left accQ [vNew] k 0 hki,
          evalIntSLPGates_prefix_getD accZ _ _ (by omega),
          evalIntSLPGates_prefix_getD accZ _ _ (by omega)]
        exact hinv k hki
      · have hkeq : k = i := by omega
        subst k
        rw [getD_append_right accQ [vNew] i 0 (by simp [i]), show i - accQ.length = 0 by omega,
          List.getD_cons_zero]
        cases g with
        | constOne =>
          have ⟨h4, h5⟩ := evalIntSLPGates_six accZ i hlen
            .constOne .constOne .constOne .constOne .constOne .constOne
          dsimp only [accZ', compileDivGate6]; rw [h4, h5]
          simp [vNew, evalDivIntSLPGate, evalIntSLPGate]
        | neg u =>
          simp only [DivIntSLPGate.valid, decide_eq_true_eq] at hval
          have ⟨h4, h5⟩ := evalIntSLPGates_six accZ i hlen .constOne .constOne .constOne .constOne
            (.neg (6 * u + 4)) (.mul (6 * u + 5) (6 * i))
          dsimp only [accZ', compileDivGate6]; rw [h4, h5]
          have ⟨hdenU, heqU⟩ := hinv u hval.1
          simp only [evalIntSLPGate,
            getD_append_left accZ _ (6 * u + 4) 0 (by omega),
            getD_append_left accZ _ (6 * u + 5) 0 (by omega),
            getD_append_right accZ _ (6 * i) 0 (by omega), hlen, Nat.sub_self,
            List.getD_cons_zero, mul_one]
          exact ⟨hdenU, by simp only [vNew, evalDivIntSLPGate, heqU]; push_cast; ring⟩
        | add u v =>
          simp only [DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hu := hval.1.1; have hv := hval.1.2
          have ⟨hdenU, heqU⟩ := hinv u hu; have ⟨hdenV, heqV⟩ := hinv v hv
          have hcuQ : (accZ.getD (6 * u + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenU
          have hcvQ : (accZ.getD (6 * v + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenV
          have ⟨h4, h5⟩ := evalIntSLPGates_six accZ i hlen (.mul (6 * u + 4) (6 * v + 5))
            (.mul (6 * v + 4) (6 * u + 5)) .constOne .constOne
            (.add (6 * i) (6 * i + 1)) (.mul (6 * u + 5) (6 * v + 5))
          dsimp only [accZ', compileDivGate6]; rw [h4, h5]
          simp only [evalIntSLPGate, getD_append_left accZ _ (6 * u + 5) 0 (by omega),
            getD_append_left accZ _ (6 * v + 4) 0 (by omega),
            getD_append_left accZ _ (6 * v + 5) 0 (by omega),
            getD_append_right accZ _ (6 * i) 0 (by omega),
            getD_append_right accZ _ (6 * i + 1) 0 (by omega), hlen, Nat.sub_self,
            show 6 * i + 1 - 6 * i = 1 by omega, List.getD_cons_succ, List.getD_cons_zero]
          exact ⟨mul_ne_zero hdenU hdenV,
            by simp only [vNew, evalDivIntSLPGate, heqU, heqV]; push_cast; field_simp⟩
        | sub u v =>
          simp only [DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hu := hval.1.1; have hv := hval.1.2
          have ⟨hdenU, heqU⟩ := hinv u hu; have ⟨hdenV, heqV⟩ := hinv v hv
          have hcuQ : (accZ.getD (6 * u + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenU
          have hcvQ : (accZ.getD (6 * v + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenV
          have ⟨h4, h5⟩ := evalIntSLPGates_six accZ i hlen (.mul (6 * u + 4) (6 * v + 5))
            (.mul (6 * v + 4) (6 * u + 5)) .constOne .constOne
            (.sub (6 * i) (6 * i + 1)) (.mul (6 * u + 5) (6 * v + 5))
          dsimp only [accZ', compileDivGate6]; rw [h4, h5]
          simp only [evalIntSLPGate, getD_append_left accZ _ (6 * u + 5) 0 (by omega),
            getD_append_left accZ _ (6 * v + 4) 0 (by omega),
            getD_append_left accZ _ (6 * v + 5) 0 (by omega),
            getD_append_right accZ _ (6 * i) 0 (by omega),
            getD_append_right accZ _ (6 * i + 1) 0 (by omega), hlen, Nat.sub_self,
            show 6 * i + 1 - 6 * i = 1 by omega, List.getD_cons_succ, List.getD_cons_zero]
          exact ⟨mul_ne_zero hdenU hdenV,
            by simp only [vNew, evalDivIntSLPGate, heqU, heqV]; push_cast; field_simp⟩
        | mul u v =>
          simp only [DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hu := hval.1.1; have hv := hval.1.2
          have ⟨h4, h5⟩ := evalIntSLPGates_six accZ i hlen .constOne .constOne .constOne .constOne
            (.mul (6 * u + 4) (6 * v + 4)) (.mul (6 * u + 5) (6 * v + 5))
          dsimp only [accZ', compileDivGate6]; rw [h4, h5]
          have ⟨hdenU, heqU⟩ := hinv u hu; have ⟨hdenV, heqV⟩ := hinv v hv
          simp only [evalIntSLPGate, getD_append_left accZ _ (6 * u + 4) 0 (by omega),
            getD_append_left accZ _ (6 * u + 5) 0 (by omega),
            getD_append_left accZ _ (6 * v + 4) 0 (by omega),
            getD_append_left accZ _ (6 * v + 5) 0 (by omega)]
          have hcuQ : (accZ.getD (6 * u + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenU
          have hcvQ : (accZ.getD (6 * v + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenV
          exact ⟨mul_ne_zero hdenU hdenV,
            by simp only [vNew, evalDivIntSLPGate, heqU, heqV]; push_cast; field_simp⟩
        | div u v =>
          simp only [DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          have hu := hval.1.1; have hv := hval.1.2
          have ⟨h4, h5⟩ := evalIntSLPGates_six accZ i hlen .constOne .constOne .constOne .constOne
            (.mul (6 * u + 4) (6 * v + 5)) (.mul (6 * u + 5) (6 * v + 4))
          dsimp only [accZ', compileDivGate6]; rw [h4, h5]
          have ⟨hdenU, heqU⟩ := hinv u hu; have ⟨hdenV, heqV⟩ := hinv v hv
          have hbvNe : accZ.getD (6 * v + 4) 0 ≠ 0 := fun h0 => hnz.1 (by rw [heqV, h0]; simp)
          simp only [evalIntSLPGate, getD_append_left accZ _ (6 * u + 4) 0 (by omega),
            getD_append_left accZ _ (6 * u + 5) 0 (by omega),
            getD_append_left accZ _ (6 * v + 4) 0 (by omega),
            getD_append_left accZ _ (6 * v + 5) 0 (by omega)]
          have hcuQ : (accZ.getD (6 * u + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenU
          have hcvQ : (accZ.getD (6 * v + 5) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenV
          have hbvQ : (accZ.getD (6 * v + 4) 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbvNe
          exact ⟨mul_ne_zero hdenU hbvNe,
            by simp only [vNew, evalDivIntSLPGate, heqU, heqV]; push_cast; field_simp⟩
    have hrec := ih accQ' accZ' hZ'Len (by rw [hQ'Len]; exact hval.2) hnz.2 hstepInv
    simpa [evalDivIntSLPGates, compileDivGates6, evalIntSLPGates_append, accQ', accZ', i,
      hQ'Len] using hrec

/-- **DJPS '21 Proposition 58 (Division-SLP Elimination into `6 * n`-Gate Division-Free `IntSLP`):**
Any well-formed `DivIntSLP` `P` of length `n` compiles into a single division-free gate sequence
`Q` of exact length `6 * n` with numerator wire `6 * P.out + 4` and nonzero denominator wire
`6 * P.out + 5` such that `P.eval = (num : ℚ) / (den : ℚ)`. -/
theorem djps21_proposition58_div_slp_to_pair (P : DivIntSLP) (hWF : P.WellFormed) :
    ∃ (Q : List IntSLPGate) (numOut denOut : Nat),
      Q.length = 6 * P.size ∧ intSLPGatesValid 0 Q = true ∧
      numOut < Q.length ∧ denOut < Q.length ∧
      (evalIntSLPGates [] Q).getD denOut 0 ≠ 0 ∧
      P.eval = (((evalIntSLPGates [] Q).getD numOut 0 : Int) : ℚ) /
        (((evalIntSLPGates [] Q).getD denOut 0 : Int) : ℚ) := by
  obtain ⟨hval, hout, hnz⟩ := hWF
  refine ⟨compileDivGates6 0 P.gates, 6 * P.out + 4, 6 * P.out + 5,
    compileDivGates6_length 0 P.gates, compileDivGates6_valid 0 P.gates hval,
    by rw [compileDivGates6_length]; omega, by rw [compileDivGates6_length]; omega, ?_⟩
  exact compileDivGates6_eval_invariant P.gates [] [] rfl hval hnz
    (fun k hk => by simp at hk) P.out (by rw [evalDivIntSLPGates_length]; simpa using hout)

/-- **DJPS '21 Lemma 59 (Repaired Sign-Safe Rational Comparison via One `PosSLP` Query):**
Given two well-formed `DivIntSLP`s `P1`, `P2` computing `a / b` and `p / q` in `ℚ`, there is a
**single** well-formed division-free `IntSLP` `Pcmp` of size `6 * P1.size + 6 * P2.size + 5`
computing `(a * q - p * b) * (b * q)` such that `isPosSLP Pcmp ↔ P2.eval < P1.eval`
(valid for ALL signs, repairing the paper's `|a||q| - |p||b|` sign slip). -/
theorem djps21_lemma59_rational_cmp_posslp (P1 P2 : DivIntSLP)
    (hWF1 : P1.WellFormed) (hWF2 : P2.WellFormed) :
    ∃ Pcmp : IntSLP, Pcmp.WellFormed = true ∧ Pcmp.size = 6 * P1.size + 6 * P2.size + 5 ∧
      (isPosSLP Pcmp ↔ P2.eval < P1.eval) := by
  obtain ⟨Q1, n1, d1, hlen1, hval1, hn1, hd1, hden1, hev1⟩ :=
    djps21_proposition58_div_slp_to_pair P1 hWF1
  obtain ⟨Q2, n2, d2, hlen2, hval2, hn2, hd2, hden2, hev2⟩ :=
    djps21_proposition58_div_slp_to_pair P2 hWF2
  let sh := Q1.length; let L := sh + Q2.length
  let tail : List IntSLPGate :=
    [.mul n1 (d2 + sh), .mul (n2 + sh) d1, .sub L (L + 1), .mul d1 (d2 + sh), .mul (L + 2) (L + 3)]
  let Pcmp : IntSLP := { gates := Q1 ++ Q2.map (shiftIntSLPGate sh) ++ tail, out := L + 4 }
  set v1 := evalIntSLPGates [] Q1
  have hv1L : v1.length = sh := by rw [evalIntSLPGates_length]; simp [sh]
  refine ⟨Pcmp, ?_, by simp [Pcmp, IntSLP.size, tail, sh, hlen1, hlen2]; omega, ?_⟩
  · simp only [Pcmp, IntSLP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, intSLPGatesValid_append,
      hval1, Bool.true_and, Nat.zero_add, List.length_append, List.length_map]
    refine ⟨⟨by simpa [sh] using shiftIntSLPGates_valid sh 0 Q2 hval2, ?_⟩, by simp [tail, L, sh]⟩
    simp only [tail, intSLPGatesValid, IntSLPGate.valid, Bool.and_eq_true, Bool.and_true,
      decide_eq_true_eq]
    repeat first | apply And.intro | omega
  · unfold isPosSLP IntSLP.eval; dsimp only [Pcmp]
    rw [evalIntSLPGates_append, evalIntSLPGates_append]
    have hsp := shiftIntSLPGates_eval v1 [] Q2; simp only [List.append_nil, hv1L] at hsp
    change 0 < (evalIntSLPGates (evalIntSLPGates v1 (Q2.map (shiftIntSLPGate sh))) tail).getD
      (L + 4) 0 ↔ _
    rw [hsp]
    set v2 := evalIntSLPGates [] Q2
    have hv2L : v2.length = Q2.length := by rw [evalIntSLPGates_length]; simp
    set v12 := v1 ++ v2
    have hv12L : v12.length = L := by simp [v12, hv1L, hv2L, L]
    set a := v1.getD n1 0; set b := v1.getD d1 0; set p := v2.getD n2 0; set q := v2.getD d2 0
    have htailVal : (evalIntSLPGates v12 tail).getD (L + 4) 0 = (a * q - p * b) * (b * q) := by
      simp only [tail, evalIntSLPGates, evalIntSLPGate, List.append_assoc, List.cons_append, List.nil_append]
      rw [getD_append_right v12 _ (L + 4) 0 (by omega), hv12L, show L + 4 - L = 4 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
        getD_append_right v12 _ (L + 2) 0 (by omega), hv12L, show L + 2 - L = 2 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
        getD_append_right v12 _ (L + 3) 0 (by omega), hv12L, show L + 3 - L = 3 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
        getD_append_right v12 _ L 0 (by omega), hv12L, Nat.sub_self, List.getD_cons_zero,
        getD_append_right v12 _ (L + 1) 0 (by omega), hv12L, show L + 1 - L = 1 by omega,
        List.getD_cons_succ, List.getD_cons_zero, getD_append_left v12 _ (n2 + sh) 0 (by omega),
        getD_append_left v12 _ d1 0 (by omega), getD_append_left v12 _ d1 0 (by omega),
        getD_append_left v12 _ (d2 + sh) 0 (by omega), getD_append_left v1 v2 n1 0 (by omega),
        getD_append_left v1 v2 d1 0 (by omega), getD_append_right v1 v2 (n2 + sh) 0 (by omega),
        getD_append_right v1 v2 (d2 + sh) 0 (by omega), hv1L, Nat.add_sub_cancel, Nat.add_sub_cancel]
    rw [htailVal, hev1, hev2]
    have hbqPos : (0 : ℚ) < ((b : ℚ) * (q : ℚ)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hden1) (Int.cast_ne_zero.mpr hden2))
    have hdiff : ((a : ℚ) / (b : ℚ)) - ((p : ℚ) / (q : ℚ)) =
        (((a * q - p * b) * (b * q) : Int) : ℚ) / (((b : ℚ) * (q : ℚ)) ^ 2) := by
      have hbNe : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden1
      have hqNe : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden2; push_cast; field_simp
    constructor
    · intro hpos
      have hposQ : (0 : ℚ) < (((a * q - p * b) * (b * q) : Int) : ℚ) := by exact_mod_cast hpos
      have : (0 : ℚ) < ((a : ℚ) / (b : ℚ)) - ((p : ℚ) / (q : ℚ)) := by rw [hdiff]; exact div_pos hposQ hbqPos
      linarith
    · intro hlt
      have hgt0 : (0 : ℚ) < ((a : ℚ) / (b : ℚ)) - ((p : ℚ) / (q : ℚ)) := by linarith
      rw [hdiff, div_pos_iff_of_pos_right hbqPos] at hgt0; exact_mod_cast hgt0

/-- The `ℓ_1` coefficient norm `∑_i |f_i|` of an integer polynomial `f : Polynomial ℤ`. -/
noncomputable def sumAbsCoeff (f : Polynomial Int) : Nat :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

private theorem sumAbsCoeff_eq_sum_of_subset (f : Polynomial Int) (s : Finset Nat)
    (hs : f.support ⊆ s) : sumAbsCoeff f = ∑ i ∈ s, (f.coeff i).natAbs := by
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [Polynomial.mem_support_iff, not_not] at hi; simp [hi]
private theorem sumAbsCoeff_add (f g : Polynomial Int) :
    sumAbsCoeff (f + g) ≤ sumAbsCoeff f + sumAbsCoeff g := by
  set s := f.support ∪ g.support
  rw [sumAbsCoeff_eq_sum_of_subset (f + g) s Polynomial.support_add,
    sumAbsCoeff_eq_sum_of_subset f s Finset.subset_union_left,
    sumAbsCoeff_eq_sum_of_subset g s Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact Int.natAbs_add_le _ _
private theorem sumAbsCoeff_sub (f g : Polynomial Int) :
    sumAbsCoeff (f - g) ≤ sumAbsCoeff f + sumAbsCoeff g := by
  have hneg : sumAbsCoeff (-g) = sumAbsCoeff g := by
    simp [sumAbsCoeff, Polynomial.support_neg, Polynomial.coeff_neg, Int.natAbs_neg]
  rw [sub_eq_add_neg]; exact (sumAbsCoeff_add f (-g)).trans (by rw [hneg])
private theorem natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → Int) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem sumAbsCoeff_mul (f g : Polynomial Int) :
    sumAbsCoeff (f * g) ≤ sumAbsCoeff f * sumAbsCoeff g := by
  set N := f.natDegree + g.natDegree + 2
  have hdeg : (f * g).support ⊆ Finset.range N := fun i hi => Finset.mem_range.mpr (by
    have := Polynomial.le_natDegree_of_mem_supp i hi; have := Polynomial.natDegree_mul_le (p := f) (q := g); omega)
  have hfS : f.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  have hgS : g.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  rw [sumAbsCoeff_eq_sum_of_subset (f * g) _ hdeg, sumAbsCoeff_eq_sum_of_subset f _ hfS,
    sumAbsCoeff_eq_sum_of_subset g _ hgS, Finset.sum_mul_sum]
  have hbound : ∑ i ∈ Finset.range N, ((f * g).coeff i).natAbs ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
        (f.coeff j).natAbs * (g.coeff (i - j)).natAbs := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b)]
    exact (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun j _ => by rw [Int.natAbs_mul])
  refine hbound.trans ?_
  let S1 := (Finset.range N).sigma fun i => Finset.range (i + 1)
  have hsig : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (i + 1),
      (f.coeff j).natAbs * (g.coeff (i - j)).natAbs) =
      ∑ x ∈ S1, (f.coeff x.2).natAbs * (g.coeff (x.1 - x.2)).natAbs := by
    rw [Finset.sum_sigma]
  rw [hsig]
  let inj : (Σ _ : Nat, Nat) → Nat × Nat := fun x => (x.2, x.1 - x.2)
  have hinj : ∀ x ∈ S1, ∀ y ∈ S1, inj x = inj y → x = y := by
    rintro ⟨i1, j1⟩ hx ⟨i2, j2⟩ hy hEq
    simp only [S1, Finset.mem_sigma, Finset.mem_range] at hx hy
    simp only [inj, Prod.mk.injEq] at hEq
    have hi : i1 = i2 := by omega
    have hj : j1 = j2 := hEq.1
    subst hi; subst hj; rfl
  have hmap : S1.image inj ⊆ Finset.range N ×ˢ Finset.range N := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨i, j⟩, hx, rfl⟩
    simp only [S1, Finset.mem_sigma, Finset.mem_range] at hx
    simp only [inj, Finset.mem_product, Finset.mem_range]; omega
  calc ∑ x ∈ S1, (f.coeff x.2).natAbs * (g.coeff (x.1 - x.2)).natAbs
      = ∑ p ∈ S1.image inj, (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
        rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h)]
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, (f.coeff p.1).natAbs * (g.coeff p.2).natAbs :=
        Finset.sum_le_sum_of_subset hmap
    _ = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (f.coeff a).natAbs * (g.coeff b).natAbs :=
        Finset.sum_product ..

/-- Doubly-exponential `ℓ_1` coefficient bound for any constant-free `ArithCircuit ℤ 1`:
`sumAbsCoeff (circuitToPoly C) ≤ 2 ^ (2 ^ C.size)`. -/
theorem sumAbsCoeff_constFree_circuit_le (C : ArithCircuit Int 1)
    (hWF : C.WellFormed = true) (hCF : circuitIsConstFree C) :
    sumAbsCoeff (circuitToPoly C) ≤ 2 ^ (2 ^ C.size) := by
  simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
  have hpowStep : ∀ (k u v : Nat), u < k → v < k →
      2 ^ (2 ^ u) + 2 ^ (2 ^ v) ≤ 2 ^ (2 ^ k) ∧
      2 ^ (2 ^ u) * 2 ^ (2 ^ v) ≤ 2 ^ (2 ^ k) := by
    intro k u v hu hv
    have hpu : 2 ^ (2 ^ u) ≤ 2 ^ (2 ^ (k - 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpv : 2 ^ (2 ^ v) ≤ 2 ^ (2 ^ (k - 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2le : 2 ≤ 2 ^ (2 ^ (k - 1)) := by
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
      exact Nat.pow_le_pow_right (by decide : 0 < 2) this
    have hsq : 2 ^ (2 ^ (k - 1)) * 2 ^ (2 ^ (k - 1)) = 2 ^ (2 ^ k) := by
      rw [← pow_add, ← two_mul, ← pow_succ', show k - 1 + 1 = k by omega]
    refine ⟨?_, (Nat.mul_le_mul hpu hpv).trans hsq.le⟩
    calc 2 ^ (2 ^ u) + 2 ^ (2 ^ v)
        ≤ 2 ^ (2 ^ (k - 1)) + 2 ^ (2 ^ (k - 1)) := Nat.add_le_add hpu hpv
      _ = 2 * 2 ^ (2 ^ (k - 1)) := (two_mul _).symm
      _ ≤ 2 ^ (2 ^ (k - 1)) * 2 ^ (2 ^ (k - 1)) := Nat.mul_le_mul_right _ h2le
      _ = 2 ^ (2 ^ k) := hsq
  have hinv : ∀ (gs : List (ArithGate Int 1)) (acc : List (Polynomial Int)),
      arithGatesValid acc.length gs = true → arithGatesConstFree gs →
      (∀ k < acc.length, sumAbsCoeff (acc.getD k 0) ≤ 2 ^ (2 ^ k)) →
      ∀ k < (evalArithGates Polynomial.C (fun _ => Polynomial.X) acc gs).length,
        sumAbsCoeff ((evalArithGates Polynomial.C (fun _ => Polynomial.X) acc gs).getD k 0) ≤
          2 ^ (2 ^ k) := by
    intro gs; induction gs with
    | nil => intro acc _ _ h k hk; exact h k hk
    | cons g gs ih =>
      intro acc hval hcf hacc; simp only [arithGatesValid, Bool.and_eq_true] at hval
      have hgcf := hcf g (List.mem_cons_self ..)
      have hgscf : arithGatesConstFree gs := fun g' hg' => hcf g' (List.mem_cons_of_mem _ hg')
      set pNew := evalArithGate Polynomial.C (fun _ => Polynomial.X) acc g
      have hnew : sumAbsCoeff pNew ≤ 2 ^ (2 ^ acc.length) := by
        cases g with
        | const c =>
          have hle1 : sumAbsCoeff (Polynomial.C c) ≤ 1 := by
            have hsub : (Polynomial.C c).support ⊆ {0} := fun i hi => by
              rw [Polynomial.mem_support_iff, Polynomial.coeff_C] at hi; simp only [Finset.mem_singleton]
              by_contra hne; exact hi (ite_eq_right_iff.mpr fun h => absurd h hne)
            rw [sumAbsCoeff_eq_sum_of_subset _ _ hsub, Finset.sum_singleton, Polynomial.coeff_C_zero]
            rcases hgcf with rfl | rfl | rfl <;> decide
          exact hle1.trans (Nat.one_le_pow _ _ (by decide))
        | var _ =>
          have hsub : (Polynomial.X : Polynomial Int).support ⊆ {1} := fun i hi => by
            rw [Polynomial.mem_support_iff, Polynomial.coeff_X] at hi; simp only [Finset.mem_singleton]
            by_contra hne; exact hi (ite_eq_right_iff.mpr fun h => absurd h.symm hne)
          have hX : sumAbsCoeff (Polynomial.X : Polynomial Int) = 1 := by
            rw [sumAbsCoeff_eq_sum_of_subset _ _ hsub]; simp
          simpa [pNew, evalArithGate, hX] using Nat.one_le_pow (2 ^ acc.length) 2 (by decide)
        | add u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          exact (sumAbsCoeff_add _ _).trans ((Nat.add_le_add (hacc u hval.1.1) (hacc v hval.1.2)).trans
            (hpowStep acc.length u v hval.1.1 hval.1.2).1)
        | sub u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          exact (sumAbsCoeff_sub _ _).trans ((Nat.add_le_add (hacc u hval.1.1) (hacc v hval.1.2)).trans
            (hpowStep acc.length u v hval.1.1 hval.1.2).1)
        | mul u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
          exact (sumAbsCoeff_mul _ _).trans ((Nat.mul_le_mul (hacc u hval.1.1) (hacc v hval.1.2)).trans
            (hpowStep acc.length u v hval.1.1 hval.1.2).2)
      have hacc' : ∀ k < (acc ++ [pNew]).length, sumAbsCoeff ((acc ++ [pNew]).getD k 0) ≤ 2 ^ (2 ^ k) := by
        intro k hk; simp only [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < acc.length
        · rw [getD_append_left acc [pNew] k 0 hlt]; exact hacc k hlt
        · have hkeq : k = acc.length := by omega
          subst k; rw [getD_append_right acc [pNew] acc.length 0 le_rfl, Nat.sub_self,
            List.getD_cons_zero]; exact hnew
      simpa [evalArithGates] using ih (acc ++ [pNew]) (by simp; exact hval.2) hgscf hacc'
  have h0 := hinv C.gates [] hWF.1 hCF (fun k hk => by simp at hk) C.out
    (by rw [evalArithGates_length]; simpa using hWF.2)
  rw [circuitToPoly_eq_evalRing]
  exact h0.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hWF.2)))

/-- **DJPS '21 Theorem 60 `m = 0` Slip Witness:**
For `f = 1 + X`, `d = 2`, `M = 9`: `4 * sumAbsCoeff f = 8 < 9`, `f.coeff 0 = 1 ≠ 0` (least nonzero
index is `m = 0`, not positive), `¬ (X^2 ∣ f)`, and `|f(1 / 9)| = 10 / 9 ≥ 1 / (4 * 9)`. -/
theorem djps21_theorem60_m0_witness :
    let f : Polynomial Int := 1 + Polynomial.X
    4 * sumAbsCoeff f < 9 ∧ f.coeff 0 = 1 ∧ ¬ (Polynomial.X ^ 2 ∣ f) ∧
    (1 : ℚ) / (4 * (9 : ℚ) ^ (2 - 1)) ≤ |(f.map (Int.castRingHom ℚ)).eval (1 / (9 : ℚ))| := by
  dsimp only
  have h1 : sumAbsCoeff (1 + Polynomial.X : Polynomial Int) = 2 := by
    rw [sumAbsCoeff_eq_sum_of_subset _ {0, 1} (fun i hi => by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne; push Not at hne; simp [hne.1, Ne.symm hne.2] at hi),
      Finset.sum_pair (by decide : (0 : Nat) ≠ 1)]
    simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  refine ⟨by omega, by simp, ?_, ?_⟩
  · intro ⟨q, hq⟩
    have h0 := congrArg (fun p : Polynomial Int => p.coeff 0) hq; simp at h0
  · rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X]; norm_num

/-- **DJPS '21 Theorem 60 (Repaired Evaluation Threshold Criterion for `x^d ∣ f`):**
For any integer polynomial `f : Polynomial ℤ`, `d ≥ 1`, and `M ≥ 1` with `4 * sumAbsCoeff f < M`,
`Polynomial.X ^ d ∣ f ↔ |(f.map (Int.castRingHom ℚ)).eval (1 / M)| < 1 / (4 * M ^ (d - 1))`. -/
theorem djps21_theorem60_xd_divisibility_threshold (f : Polynomial Int) (d M : Nat)
    (hd : 1 ≤ d) (hM1 : 1 ≤ M) (hM : 4 * sumAbsCoeff f < M) :
    Polynomial.X ^ d ∣ f ↔
      |(f.map (Int.castRingHom ℚ)).eval (1 / (M : ℚ))| < 1 / (4 * (M : ℚ) ^ (d - 1)) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMge1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM1
  have hinvPos : (0 : ℚ) < 1 / (M : ℚ) := one_div_pos.mpr hMpos
  have hinvLe1 : 1 / (M : ℚ) ≤ 1 := (div_le_one hMpos).mpr hMge1
  have h4SumLt : 4 * (sumAbsCoeff f : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have habsCast : ∀ z : Int, |((z : Int) : ℚ)| = (z.natAbs : ℚ) := fun z => by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hevalSum : ∀ s : Finset Nat, f.support ⊆ s →
      (f.map (Int.castRingHom ℚ)).eval (1 / (M : ℚ)) =
        ∑ i ∈ s, ((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i := by
    intro s hs
    rw [Polynomial.eval_eq_sum_range' (n := s.sup id + 1)]
    · have hsub : s ⊆ Finset.range (s.sup id + 1) := fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      have hcongr : ∑ i ∈ Finset.range (s.sup id + 1),
            (f.map (Int.castRingHom ℚ)).coeff i * (1 / (M : ℚ)) ^ i =
          ∑ i ∈ Finset.range (s.sup id + 1),
            ((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i :=
        Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]; rfl
      rw [hcongr]; symm
      refine Finset.sum_subset hsub fun i _ hi => ?_
      have hni : i ∉ f.support := fun hm => hi (hs hm)
      rw [Polynomial.mem_support_iff, not_not] at hni; simp [hni]
    · by_cases hf0 : f = 0
      · subst hf0; simp
      · have hdeg := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := f)
        have hle : f.natDegree ≤ s.sup id :=
          Finset.le_sup (f := id) (hs (Polynomial.natDegree_mem_support_of_nonzero hf0))
        omega
  have htailBound : ∀ (t : Nat) (s : Finset Nat), (∀ i ∈ s, t ≤ i) →
      |∑ i ∈ s, ((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i| ≤
        (sumAbsCoeff f : ℚ) / (M : ℚ) ^ t := by
    intro t s ht
    calc |∑ i ∈ s, ((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i|
        ≤ ∑ i ∈ s, |((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, ((f.coeff i).natAbs : ℚ) * (1 / (M : ℚ)) ^ t := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hinvPos.le _), habsCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hinvPos.le hinvLe1 (ht i hi))
            (Nat.cast_nonneg _)
      _ = (∑ i ∈ s, ((f.coeff i).natAbs : ℚ)) * (1 / (M : ℚ)) ^ t := (Finset.sum_mul ..).symm
      _ ≤ (sumAbsCoeff f : ℚ) * (1 / (M : ℚ)) ^ t := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hinvPos.le _)
          have hsub : ∑ i ∈ s, ((f.coeff i).natAbs : ℚ) ≤
              ∑ i ∈ s ∪ f.support, ((f.coeff i).natAbs : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => Nat.cast_nonneg _)
          have heq : ∑ i ∈ s ∪ f.support, ((f.coeff i).natAbs : ℚ) = (sumAbsCoeff f : ℚ) := by
            rw [sumAbsCoeff_eq_sum_of_subset f (s ∪ f.support) Finset.subset_union_right]
            push_cast; rfl
          linarith
      _ = (sumAbsCoeff f : ℚ) / (M : ℚ) ^ t := by rw [one_div_pow, mul_one_div]
  constructor
  · intro hdvd
    have hsuppGe : ∀ i ∈ f.support, d ≤ i := by
      rcases hdvd with ⟨q, rfl⟩; intro i hi; by_contra hlt
      refine (Polynomial.mem_support_iff.mp hi) ?_
      rw [Polynomial.coeff_X_pow_mul']; simp [show ¬ d ≤ i by omega]
    rw [hevalSum f.support Finset.Subset.rfl]
    have hle := htailBound d f.support hsuppGe
    have hpow : (M : ℚ) ^ d = (M : ℚ) ^ (d - 1) * (M : ℚ) := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    have hlt : (sumAbsCoeff f : ℚ) / (M : ℚ) ^ d < 1 / (4 * (M : ℚ) ^ (d - 1)) := by
      rw [hpow, div_lt_div_iff₀ (mul_pos (pow_pos hMpos _) hMpos)
        (mul_pos (by norm_num) (pow_pos hMpos _))]
      have hposPow : (0 : ℚ) < (M : ℚ) ^ (d - 1) := pow_pos hMpos _; nlinarith
    exact lt_of_le_of_lt hle hlt
  · intro hlt; by_contra hndvd
    have hexNz : ∃ m < d, f.coeff m ≠ 0 := by
      by_contra hall; push Not at hall; exact hndvd (Polynomial.X_pow_dvd_iff.mpr hall)
    classical
    let m := Nat.find hexNz; have hmSpec := Nat.find_spec hexNz
    have hmMin : ∀ k < m, f.coeff k = 0 := fun k hk => by
      by_contra hknz; exact Nat.find_min hexNz hk ⟨by omega, hknz⟩
    have hmMem : m ∈ f.support := Polynomial.mem_support_iff.mpr hmSpec.2
    let rest := f.support.erase m
    have hrestGt : ∀ i ∈ rest, m + 1 ≤ i := fun i hi => by
      have hne := (Finset.mem_erase.mp hi).1; have hmem := (Finset.mem_erase.mp hi).2
      have hge : m ≤ i := by by_contra hlti; exact (Polynomial.mem_support_iff.mp hmem) (hmMin i (by omega))
      omega
    have hsplit : (f.map (Int.castRingHom ℚ)).eval (1 / (M : ℚ)) =
        ((f.coeff m : Int) : ℚ) * (1 / (M : ℚ)) ^ m +
          ∑ i ∈ rest, ((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i := by
      rw [hevalSum f.support Finset.Subset.rfl, ← Finset.add_sum_erase _ _ hmMem]
    have htail := htailBound (m + 1) rest hrestGt
    have htailLt : (sumAbsCoeff f : ℚ) / (M : ℚ) ^ (m + 1) < 1 / (4 * (M : ℚ) ^ m) := by
      rw [pow_succ, div_lt_div_iff₀ (mul_pos (pow_pos hMpos _) hMpos)
        (mul_pos (by norm_num) (pow_pos hMpos _))]
      have : (0 : ℚ) < (M : ℚ) ^ m := pow_pos hMpos _; nlinarith
    have hfmGe1 : (1 : ℚ) ≤ |((f.coeff m : Int) : ℚ)| := by
      rw [habsCast]; exact_mod_cast Int.natAbs_pos.mpr hmSpec.2
    have hleadGe : 1 / (M : ℚ) ^ m ≤ |((f.coeff m : Int) : ℚ) * (1 / (M : ℚ)) ^ m| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hinvPos.le _), one_div_pow]
      exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hfmGe1 (one_div_nonneg.mpr (pow_nonneg hMpos.le _)))
    have hrevTri : |((f.coeff m : Int) : ℚ) * (1 / (M : ℚ)) ^ m| -
        |∑ i ∈ rest, ((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i| ≤
        |(f.map (Int.castRingHom ℚ)).eval (1 / (M : ℚ))| := by
      rw [hsplit]
      simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub
        (((f.coeff m : Int) : ℚ) * (1 / (M : ℚ)) ^ m)
        (-(∑ i ∈ rest, ((f.coeff i : Int) : ℚ) * (1 / (M : ℚ)) ^ i))
    have h34 : 1 / (4 * (M : ℚ) ^ (d - 1)) ≤ 1 / (4 * (M : ℚ) ^ m) :=
      one_div_le_one_div_of_le (mul_pos (by norm_num) (pow_pos hMpos _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMge1 (by omega)) (by norm_num))
    have hdiff : 1 / (M : ℚ) ^ m - 1 / (4 * (M : ℚ) ^ m) = 3 * (1 / (4 * (M : ℚ) ^ m)) := by field_simp; ring
    have hpos : (0 : ℚ) < 1 / (4 * (M : ℚ) ^ m) := one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hMpos _))
    linarith

private theorem buildPowTwoPrefix_spec (k : Nat) :
    ∃ pref : List DivIntSLPGate, pref.length = k + 5 ∧ divIntSLPGatesValid 0 pref = true ∧
      divIntSLPGatesNonzeroDiv [] pref ∧ (evalDivIntSLPGates [] pref).getD 0 0 = 1 ∧
      (evalDivIntSLPGates [] pref).getD (k + 4) 0 = ((2 ^ (2 ^ k + 3) : Nat) : ℚ) := by
  have hcore : ∀ m : Nat, ∃ gs : List DivIntSLPGate, gs.length = m + 2 ∧
      divIntSLPGatesValid 0 gs = true ∧ divIntSLPGatesNonzeroDiv [] gs ∧
      (evalDivIntSLPGates [] gs).getD 0 0 = 1 ∧
      (evalDivIntSLPGates [] gs).getD (m + 1) 0 = ((2 ^ (2 ^ m) : Nat) : ℚ) := by
    intro m; induction m with
    | zero =>
      refine ⟨[.constOne, .add 0 0], rfl, by decide, ⟨trivial, trivial, trivial⟩, rfl,
        by simp [evalDivIntSLPGates, evalDivIntSLPGate]; norm_num⟩
    | succ m ih =>
      obtain ⟨gs, hlen, hval, hnz, h0, hlast⟩ := ih; set v := evalDivIntSLPGates [] gs
      have hvL : v.length = m + 2 := by rw [evalDivIntSLPGates_length]; simp [hlen]
      refine ⟨gs ++ [.mul (m + 1) (m + 1)], by simp [hlen],
        by rw [divIntSLPGatesValid_append, hval, Bool.true_and, Nat.zero_add, hlen]
           simp [divIntSLPGatesValid, DivIntSLPGate.valid],
        by rw [divIntSLPGatesNonzeroDiv_append]; exact ⟨hnz, trivial, trivial⟩,
        by rw [evalDivIntSLPGates_append,
            evalDivIntSLPGates_prefix_getD _ _ 0 (by rw [evalDivIntSLPGates_length]; simp [hlen])]; exact h0, ?_⟩
      rw [evalDivIntSLPGates_append, show m + 2 = v.length by omega, evalDivIntSLPGates_singleton]
      change v.getD (m + 1) 0 * v.getD (m + 1) 0 = _
      rw [hlast]; push_cast; rw [← pow_add, ← two_mul, ← pow_succ']
  obtain ⟨gs, hlen, hval, hnz, h0, hlast⟩ := hcore k
  have hdbl : ∀ (xs : List DivIntSLPGate) (z : ℚ), 1 ≤ xs.length →
      divIntSLPGatesValid 0 xs = true → divIntSLPGatesNonzeroDiv [] xs →
      (evalDivIntSLPGates [] xs).getD 0 0 = 1 → (evalDivIntSLPGates [] xs).getD (xs.length - 1) 0 = z →
      ∃ ys : List DivIntSLPGate, ys.length = xs.length + 1 ∧ divIntSLPGatesValid 0 ys = true ∧
        divIntSLPGatesNonzeroDiv [] ys ∧ (evalDivIntSLPGates [] ys).getD 0 0 = 1 ∧
        (evalDivIntSLPGates [] ys).getD xs.length 0 = 2 * z := by
    intro xs z h1 hv hn hz0 hzl; set vx := evalDivIntSLPGates [] xs
    have hvxL : vx.length = xs.length := by rw [evalDivIntSLPGates_length]; simp
    refine ⟨xs ++ [.add (xs.length - 1) (xs.length - 1)], by simp, ?_,
      by rw [divIntSLPGatesNonzeroDiv_append]; exact ⟨hn, trivial, trivial⟩,
      by rw [evalDivIntSLPGates_append,
          evalDivIntSLPGates_prefix_getD _ _ 0 (by rw [evalDivIntSLPGates_length]; simp; omega)]; exact hz0, ?_⟩
    · rw [divIntSLPGatesValid_append, hv, Bool.true_and, Nat.zero_add]
      simp only [divIntSLPGatesValid, DivIntSLPGate.valid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]; omega
    · rw [evalDivIntSLPGates_append, ← hvxL, evalDivIntSLPGates_singleton, hvxL]
      change vx.getD (xs.length - 1) 0 + vx.getD (xs.length - 1) 0 = _; rw [hzl]; ring
  obtain ⟨g1, hl1, hv1, hn1, hz1, he1⟩ := hdbl gs _ (by omega) hval hnz h0 (by simpa [hlen] using hlast)
  obtain ⟨g2, hl2, hv2, hn2, hz2, he2⟩ := hdbl g1 _ (by omega) hv1 hn1 hz1 (by simpa [hl1, hlen] using he1)
  obtain ⟨g3, hl3, hv3, hn3, hz3, he3⟩ := hdbl g2 _ (by omega) hv2 hn2 hz2 (by simpa [hl2, hl1, hlen] using he2)
  refine ⟨g3, by omega, hv3, hn3, hz3, ?_⟩
  rw [show k + 4 = g2.length by omega, he3]; push_cast; rw [pow_add]; norm_num; ring

/-- **DJPS '21 Theorem 60 (`x^d ∣ f` Is 1-Query Reducible to `PosSLP`, Hence in `P^{PosSLP}`):**
Given any well-formed constant-free univariate circuit `C : ArithCircuit ℤ 1` of size `s` and any
`d ≥ 1`, there exists a **single** well-formed division-free `IntSLP` `Ppos` of size
`≤ 18 * C.size + 12 * (Nat.log 2 (d - 1) + 1) + 119` such that
`Polynomial.X ^ d ∣ circuitToPoly C ↔ isPosSLP Ppos`. -/
theorem djps21_theorem60_xd_divisibility_posslp (C : ArithCircuit Int 1) (d : Nat)
    (hWF : C.WellFormed = true) (hCF : circuitIsConstFree C) (hd : 1 ≤ d) :
    ∃ Ppos : IntSLP, Ppos.WellFormed = true ∧
      Ppos.size ≤ 18 * C.size + 12 * (Nat.log 2 (d - 1) + 1) + 119 ∧
      (Polynomial.X ^ d ∣ circuitToPoly C ↔ isPosSLP Ppos) := by
  set s := C.size
  set M : Nat := 2 ^ (2 ^ s + 3)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have hMne : (M : ℚ) ≠ 0 := hMpos.ne'
  have h4Sum : 4 * sumAbsCoeff (circuitToPoly C) < M := by
    have hle : sumAbsCoeff (circuitToPoly C) ≤ 2 ^ (2 ^ s) :=
      sumAbsCoeff_constFree_circuit_le C hWF hCF
    have hpowPos : 1 ≤ 2 ^ (2 ^ s) := Nat.one_le_pow _ _ (by decide)
    have hMeq : M = 8 * 2 ^ (2 ^ s) := by dsimp only [M]; rw [pow_add]; ring
    omega
  obtain ⟨pref, hprefLen, hprefVal, hprefNz, hpref0, hprefM⟩ := buildPowTwoPrefix_spec s
  set vPref := evalDivIntSLPGates [] pref
  have hvPrefL : vPref.length = s + 5 := by rw [evalDivIntSLPGates_length]; simp [hprefLen]
  have hprefM' : vPref.getD (s + 4) 0 = (M : ℚ) := hprefM
  -- Build `P2` computing `((circuitToPoly C).map (Int.castRingHom ℚ)).eval (1 / M) ^ 2`.
  have hP2 : ∃ P2 : DivIntSLP, P2.WellFormed ∧ P2.size ≤ 2 * s + 9 ∧
      P2.eval = (((circuitToPoly C).map (Int.castRingHom ℚ)).eval (1 / (M : ℚ))) ^ 2 := by
    simp only [ArithCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hWF
    let sh := s + 8
    let mid : List DivIntSLPGate := [.div 0 (s + 4), .neg 0, .sub 0 0]
    let mapG : ArithGate Int 1 → DivIntSLPGate
      | .const c => if c = 1 then .add 0 (s + 7) else if c = -1 then .add (s + 6) (s + 7)
          else .add (s + 7) (s + 7)
      | .var _ => .add (s + 5) (s + 7)
      | .add u v => .add (u + sh) (v + sh)
      | .sub u v => .sub (u + sh) (v + sh)
      | .mul u v => .mul (u + sh) (v + sh)
    set vBase := evalDivIntSLPGates vPref mid
    have hvBaseL : vBase.length = sh := by simp [vBase, evalDivIntSLPGates_length, hvPrefL, mid, sh]
    have hvBase0 : vBase.getD 0 0 = 1 := by
      rw [evalDivIntSLPGates_prefix_getD _ _ 0 (by omega)]; exact hpref0
    have hvBase567 : vBase.getD (s + 5) 0 = 1 / (M : ℚ) ∧ vBase.getD (s + 6) 0 = -1 ∧
        vBase.getD (s + 7) 0 = 0 := by
      dsimp only [vBase, mid]; simp only [evalDivIntSLPGates, evalDivIntSLPGate, List.append_assoc,
        List.cons_append, List.nil_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [getD_append_right vPref _ (s + 5) 0 (by omega), hvPrefL, Nat.sub_self,
          List.getD_cons_zero, hpref0, hprefM']
      · rw [getD_append_right vPref _ (s + 6) 0 (by omega), hvPrefL, show s + 6 - (s + 5) = 1 by omega,
          List.getD_cons_succ, List.getD_cons_zero, getD_append_left vPref _ 0 0 (by omega), hpref0]
      · rw [getD_append_right vPref _ (s + 7) 0 (by omega), hvPrefL, show s + 7 - (s + 5) = 2 by omega,
          List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
          getD_append_left vPref _ 0 0 (by omega), sub_self]
    obtain ⟨hvBase5, hvBase6, hvBase7⟩ := hvBase567
    have hmv : ∀ (idx : Nat) (gs : List (ArithGate Int 1)),
        arithGatesValid idx gs = true → divIntSLPGatesValid (idx + sh) (gs.map mapG) = true := by
      intro idx gs; induction gs generalizing idx with
      | nil => intro _; rfl
      | cons g gs ih =>
        intro h; simp only [arithGatesValid, Bool.and_eq_true] at h
        simp only [List.map_cons, divIntSLPGatesValid, Bool.and_eq_true]
        refine ⟨?_, by rw [show idx + sh + 1 = idx + 1 + sh by omega]; exact ih _ h.2⟩
        cases g with
        | const c =>
          dsimp only [mapG]; by_cases h1 : c = 1
          · simp only [h1, ↓reduceIte, DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, by omega⟩
          · simp only [h1, ↓reduceIte]; by_cases h2 : c = -1 <;>
              (simp only [h2, ↓reduceIte, DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq];
                exact ⟨by omega, by omega⟩)
        | var _ =>
          simp only [mapG, DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩
        | add u v | sub u v | mul u v =>
          simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [mapG, DivIntSLPGate.valid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩
    have hmnz : ∀ (acc : List ℚ) (gs : List (ArithGate Int 1)),
        divIntSLPGatesNonzeroDiv acc (gs.map mapG) := by
      intro acc gs; induction gs generalizing acc with
      | nil => trivial
      | cons g gs ih =>
        simp only [List.map_cons, divIntSLPGatesNonzeroDiv]; refine ⟨?_, ih _⟩
        cases g with
        | const c =>
          dsimp only [mapG]; by_cases h1 : c = 1
          · simp [h1]
          · by_cases h2 : c = -1 <;> simp [h1, h2]
        | var _ | add _ _ | sub _ _ | mul _ _ => trivial
    have hmev : ∀ (acc : List ℚ) (gs : List (ArithGate Int 1)), arithGatesConstFree gs →
        evalDivIntSLPGates (vBase ++ acc) (gs.map mapG) =
          vBase ++ evalArithGates (Int.castRingHom ℚ) (fun _ => 1 / (M : ℚ)) acc gs := by
      intro acc gs; induction gs generalizing acc with
      | nil => intro _; rfl
      | cons g gs ih =>
        intro hcf
        have hgcf := hcf g (List.mem_cons_self ..)
        have hgscf : arithGatesConstFree gs := fun g' hg' => hcf g' (List.mem_cons_of_mem _ hg')
        simp only [List.map_cons, evalDivIntSLPGates, evalArithGates]
        have hg : evalDivIntSLPGate (vBase ++ acc) (mapG g) =
            evalArithGate (Int.castRingHom ℚ) (fun _ => 1 / (M : ℚ)) acc g := by
          cases g with
          | const c =>
            rcases hgcf with rfl | rfl | rfl
            · simp only [mapG, show (-1 : Int) ≠ 1 by decide, ↓reduceIte,
                evalDivIntSLPGate, evalArithGate,
                getD_append_left vBase acc (s + 6) 0 (by omega),
                getD_append_left vBase acc (s + 7) 0 (by omega), hvBase6, hvBase7, add_zero,
                map_neg, map_one]
            · simp only [mapG, show (0 : Int) ≠ 1 by decide, show (0 : Int) ≠ -1 by decide,
                ↓reduceIte, evalDivIntSLPGate, evalArithGate,
                getD_append_left vBase acc (s + 7) 0 (by omega), hvBase7, add_zero, map_zero]
            · simp only [mapG, ↓reduceIte, evalDivIntSLPGate, evalArithGate,
                getD_append_left vBase acc 0 0 (by omega),
                getD_append_left vBase acc (s + 7) 0 (by omega), hvBase0, hvBase7, add_zero,
                map_one]
          | var _ =>
            dsimp only [mapG, evalDivIntSLPGate, evalArithGate]
            rw [getD_append_left vBase acc (s + 5) 0 (by omega),
              getD_append_left vBase acc (s + 7) 0 (by omega), hvBase5, hvBase7, add_zero]
          | add u v | sub u v | mul u v =>
            simp only [mapG, evalDivIntSLPGate, evalArithGate,
              getD_append_right vBase acc (u + sh) 0 (by omega),
              getD_append_right vBase acc (v + sh) 0 (by omega), hvBaseL, Nat.add_sub_cancel]
        rw [hg, List.append_assoc]; exact ih _ hgscf
    let P2 : DivIntSLP :=
      { gates := pref ++ mid ++ C.gates.map mapG ++ [.mul (C.out + sh) (C.out + sh)]
        out := sh + C.gates.length }
    refine ⟨P2, ?_, by simp [P2, DivIntSLP.size, hprefLen, mid, s, ArithCircuit.size]; omega, ?_⟩
    · refine ⟨?_, by simp [P2, hprefLen, mid, sh]; omega, ?_⟩
      · simp only [P2, divIntSLPGatesValid_append, hprefVal, Bool.true_and, Nat.zero_add,
          List.length_append, List.length_map, hprefLen, Bool.and_eq_true]
        refine ⟨⟨?_, by simpa [mid, sh] using hmv 0 C.gates hWF.1⟩, ?_⟩
        · simp only [mid, divIntSLPGatesValid, DivIntSLPGate.valid, Bool.and_eq_true, Bool.and_true,
            decide_eq_true_eq]
          repeat first | apply And.intro | omega
        · simp only [mid, List.length_cons, List.length_nil, divIntSLPGatesValid,
            DivIntSLPGate.valid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]
          exact ⟨by omega, by omega⟩
      · simp only [P2, divIntSLPGatesNonzeroDiv_append]
        refine ⟨⟨⟨hprefNz, ?_⟩, hmnz _ C.gates⟩, trivial, trivial⟩
        refine ⟨?_, trivial, trivial, trivial⟩
        change vPref.getD (s + 4) 0 ≠ 0; rw [hprefM']; exact hMne
    · unfold DivIntSLP.eval; dsimp only [P2]
      rw [evalDivIntSLPGates_append, evalDivIntSLPGates_append, evalDivIntSLPGates_append]
      have hsp := hmev [] C.gates hCF; simp only [List.append_nil] at hsp
      change (evalDivIntSLPGates (evalDivIntSLPGates vBase (C.gates.map mapG))
        [.mul (C.out + sh) (C.out + sh)]).getD (sh + C.gates.length) 0 = _
      rw [hsp]
      set vC := evalArithGates (Int.castRingHom ℚ) (fun _ => 1 / (M : ℚ)) [] C.gates
      have hvL : (vBase ++ vC).length = sh + C.gates.length := by
        simp [vC, hvBaseL, evalArithGates_length]
      rw [← hvL, evalDivIntSLPGates_singleton]
      simp only [evalDivIntSLPGate, getD_append_right vBase vC (C.out + sh) 0 (by omega),
        hvBaseL, Nat.add_sub_cancel]
      have hmap := map_evalArithGates
        ((Polynomial.evalRingHom (1 / (M : ℚ))).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
        Polynomial.C (fun _ => Polynomial.X) [] C.gates
      simp only [List.map_nil] at hmap
      have hcomp : evalArithGates
          (fun c => ((Polynomial.evalRingHom (1 / (M : ℚ))).comp
            (Polynomial.mapRingHom (Int.castRingHom ℚ))) (Polynomial.C c))
          (fun _ => ((Polynomial.evalRingHom (1 / (M : ℚ))).comp
            (Polynomial.mapRingHom (Int.castRingHom ℚ))) Polynomial.X) [] C.gates = vC := by
        dsimp only [vC]; congr 1
        · funext c; simp
        · funext _; simp
      have hvCout : vC.getD C.out 0 =
          ((circuitToPoly C).map (Int.castRingHom ℚ)).eval (1 / (M : ℚ)) := by
        rw [← hcomp, ← hmap,
          list_map_getD_lt _ _ C.out 0 0 (by simp [evalArithGates_length]; exact hWF.2),
          circuitToPoly_eq_evalRing]; rfl
      rw [hvCout, sq]
  -- Build `P1` computing `(1 / (4 * M ^ (d - 1))) ^ 2`.
  have hP1 : ∃ P1 : DivIntSLP, P1.WellFormed ∧ P1.size ≤ s + 2 * (Nat.log 2 (d - 1) + 1) + 10 ∧
      P1.eval = (1 / (4 * (M : ℚ) ^ (d - 1))) ^ 2 := by
    have hpowExt : ∀ e : Nat, ∃ (ext : List DivIntSLPGate) (w : Nat),
        ext.length ≤ 2 * (Nat.log 2 e + 1) ∧ divIntSLPGatesValid (s + 5) ext = true ∧
        divIntSLPGatesNonzeroDiv vPref ext ∧ w < s + 5 + ext.length ∧
        (evalDivIntSLPGates vPref ext).getD w 0 = (M : ℚ) ^ e := by
      intro e; induction e using Nat.strong_induction_on with
      | h e ih =>
        by_cases he0 : e = 0
        · subst he0; exact ⟨[], 0, by simp, rfl, trivial, by simp, by simpa [evalDivIntSLPGates] using hpref0⟩
        · by_cases he1 : e = 1
          · subst he1; exact ⟨[], s + 4, by simp, rfl, trivial, by simp, by simpa [evalDivIntSLPGates] using hprefM'⟩
          · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by decide)
            have hlog : Nat.log 2 (e / 2) + 1 ≤ Nat.log 2 e := by
              have := Nat.pow_log_le_self 2 (show e / 2 ≠ 0 by omega)
              exact Nat.le_log_of_pow_le (by decide) (by rw [pow_succ]; omega)
            obtain ⟨ext0, w0, hlen0, hval0, hnz0, hw0, hev0⟩ := ih (e / 2) hlt
            set v0 := evalDivIntSLPGates vPref ext0
            have hv0L : v0.length = s + 5 + ext0.length := by rw [evalDivIntSLPGates_length, hvPrefL]
            by_cases heven : e % 2 = 0
            · refine ⟨ext0 ++ [.mul w0 w0], s + 5 + ext0.length, by simp; omega,
                by rw [divIntSLPGatesValid_append, hval0, Bool.true_and]
                   simp [divIntSLPGatesValid, DivIntSLPGate.valid, hw0],
                by rw [divIntSLPGatesNonzeroDiv_append]; exact ⟨hnz0, trivial, trivial⟩, by simp, ?_⟩
              rw [evalDivIntSLPGates_append, ← hv0L, evalDivIntSLPGates_singleton]
              change v0.getD w0 0 * v0.getD w0 0 = _; rw [hev0, ← pow_add, show e / 2 + e / 2 = e by omega]
            · refine ⟨ext0 ++ [.mul w0 w0, .mul (s + 5 + ext0.length) (s + 4)],
                s + 5 + ext0.length + 1, by simp; omega, ?_,
                by rw [divIntSLPGatesNonzeroDiv_append]; exact ⟨hnz0, trivial, trivial, trivial⟩,
                by simp; omega, ?_⟩
              · rw [divIntSLPGatesValid_append, hval0, Bool.true_and]
                simp only [divIntSLPGatesValid, DivIntSLPGate.valid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]
                repeat first | apply And.intro | omega
              · rw [evalDivIntSLPGates_append]
                simp only [evalDivIntSLPGates, evalDivIntSLPGate, List.append_assoc, List.cons_append, List.nil_append]
                rw [getD_append_right v0 _ (s + 5 + ext0.length + 1) 0 (by omega), hv0L,
                  show s + 5 + ext0.length + 1 - (s + 5 + ext0.length) = 1 by omega, List.getD_cons_succ,
                  List.getD_cons_zero, getD_append_right v0 _ (s + 5 + ext0.length) 0 (by omega), hv0L,
                  Nat.sub_self, List.getD_cons_zero, getD_append_left v0 _ (s + 4) 0 (by omega),
                  evalDivIntSLPGates_prefix_getD _ _ (s + 4) (by omega), hprefM', hev0, ← pow_add,
                  ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]
    obtain ⟨ext, wPow, hlenE, hvalE, hnzE, hwPow, hevPow⟩ := hpowExt (d - 1)
    let L := s + 5 + ext.length
    let tail : List DivIntSLPGate :=
      [.add 0 0, .add L L, .mul (L + 1) wPow, .mul (L + 2) (L + 2), .div 0 (L + 3)]
    let P1 : DivIntSLP := { gates := pref ++ ext ++ tail, out := L + 4 }
    set v1 := evalDivIntSLPGates vPref ext
    have hv1L : v1.length = L := by rw [evalDivIntSLPGates_length, hvPrefL]
    have hv10 : v1.getD 0 0 = 1 := by
      rw [evalDivIntSLPGates_prefix_getD _ _ 0 (by omega)]; exact hpref0
    have h4Mne : (4 * (M : ℚ) ^ (d - 1)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hMne))
    have hv1Tail3 : (evalDivIntSLPGates v1 [.add 0 0, .add L L, .mul (L + 1) wPow,
        .mul (L + 2) (L + 2)]).getD (L + 3) 0 = (4 * (M : ℚ) ^ (d - 1)) ^ 2 := by
      simp only [evalDivIntSLPGates, evalDivIntSLPGate, List.append_assoc, List.cons_append, List.nil_append]
      rw [getD_append_right v1 _ (L + 3) 0 (by omega), hv1L, show L + 3 - L = 3 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
        getD_append_right v1 _ (L + 2) 0 (by omega), hv1L, show L + 2 - L = 2 by omega,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
        getD_append_right v1 _ (L + 1) 0 (by omega), hv1L, show L + 1 - L = 1 by omega,
        List.getD_cons_succ, List.getD_cons_zero, getD_append_right v1 _ L 0 (by omega), hv1L,
        Nat.sub_self, List.getD_cons_zero, getD_append_left v1 _ wPow 0 (by omega), hv10, hevPow]; ring
    have htailSplit : tail = [.add 0 0, .add L L, .mul (L + 1) wPow, .mul (L + 2) (L + 2)] ++
        [.div 0 (L + 3)] := rfl
    refine ⟨P1, ?_, by simp [P1, DivIntSLP.size, hprefLen, tail]; omega, ?_⟩
    · refine ⟨?_, by simp [P1, hprefLen, tail, L]; omega, ?_⟩
      · simp only [P1, divIntSLPGatesValid_append, hprefVal, Bool.true_and, Nat.zero_add,
          List.length_append, hprefLen, Bool.and_eq_true]
        refine ⟨hvalE, ?_⟩
        simp only [tail, divIntSLPGatesValid, DivIntSLPGate.valid, Bool.and_eq_true, Bool.and_true,
          decide_eq_true_eq]
        repeat first | apply And.intro | omega
      · simp only [P1, divIntSLPGatesNonzeroDiv_append, evalDivIntSLPGates_append]
        refine ⟨⟨hprefNz, hnzE⟩, ?_⟩
        rw [htailSplit, divIntSLPGatesNonzeroDiv_append]
        refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ?_, trivial⟩
        change (evalDivIntSLPGates v1 _).getD (L + 3) 0 ≠ 0; rw [hv1Tail3]; exact h4Mne
    · unfold DivIntSLP.eval; dsimp only [P1]
      rw [evalDivIntSLPGates_append, evalDivIntSLPGates_append]
      change (evalDivIntSLPGates v1 tail).getD (L + 4) 0 = _
      rw [htailSplit, evalDivIntSLPGates_append]
      set v1b := evalDivIntSLPGates v1 [.add 0 0, .add L L, .mul (L + 1) wPow, .mul (L + 2) (L + 2)]
      have hv1bL : v1b.length = L + 4 := by simp [v1b, evalDivIntSLPGates_length, hv1L]
      rw [← hv1bL, evalDivIntSLPGates_singleton]; simp only [evalDivIntSLPGate]
      rw [evalDivIntSLPGates_prefix_getD _ _ 0 (by omega), hv10, hv1Tail3]; ring
  obtain ⟨P1, hWF1, hsz1, hev1⟩ := hP1
  obtain ⟨P2, hWF2, hsz2, hev2⟩ := hP2
  obtain ⟨Pcmp, hWFcmp, hszcmp, hiffcmp⟩ := djps21_lemma59_rational_cmp_posslp P1 P2 hWF1 hWF2
  refine ⟨Pcmp, hWFcmp, by omega, ?_⟩
  rw [djps21_theorem60_xd_divisibility_threshold (circuitToPoly C) d M hd hM1 h4Sum,
    hiffcmp, hev1, hev2]
  set r := ((circuitToPoly C).map (Int.castRingHom ℚ)).eval (1 / (M : ℚ))
  set b := 1 / (4 * (M : ℚ) ^ (d - 1))
  have hbPos : 0 < b := one_div_pos.mpr (mul_pos (by norm_num) (pow_pos hMpos _))
  rw [sq_lt_sq, abs_of_pos hbPos]

end PNP.DJPS21BorderDivisionCore
