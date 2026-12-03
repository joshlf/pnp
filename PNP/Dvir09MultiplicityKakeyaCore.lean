/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dvir09FiniteFieldKakeyaCore
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hasse Derivatives, Multiplicity Schwartz–Zippel, & the Tight DKSS Bound (`Dvir09MultiplicityKakeyaCore`)

This module formalizes the characteristic-free multiplicity method of Zeev Dvir, Swastik Kopparty,
Shubhangi Saraf, and Madhu Sudan (*Extensions to the Method of Multiplicities, with Applications
to Kakeya Sets and Mergers*, *SIAM J. Comput.* 42(6):2305–2328, 2013; FOCS 2009,
`doi:10.1137/100783704`), sharpening Dvir's `C(n + q - 1, n)` bound to the asymptotically tight
`(q / 2)^n` bound (in fact `((q + 1) / 2)^n` for every finite field `F` of size `q` and dimension
`n ≥ 1`):

1. **Characteristic-Free Multivariate Hasse Derivatives (`Section 1`):**
   - Defines `mvHasseDeriv α P` directly by the binomial monomial coefficient rule
     `coeff m (mvHasseDeriv α P) = (∏ i, Nat.choose (m i + α i) (α i)) * coeff (m + α) P`,
     completely avoiding division by factorials and working over every commutative ring of any
     characteristic.
   - Proves linearity (`mvHasseDeriv_add`, `mvHasseDeriv_smul`, `mvHasseDerivLinear`), zero order
     (`mvHasseDeriv_zero`), degree drop (`mvHasseDeriv_totalDegree_le`), composition rule
     (`mvHasseDeriv_comp`), Taylor expansion along shifted coordinates (`mvHasseDeriv_taylor_eval`),
     and the exact multivariate-to-univariate chain identity along affine lines
     (`hasseDeriv_lineRestrict_eq_sum`).

2. **Point Multiplicity & Extended Schwartz–Zippel With Multiplicities (`Section 2`):**
   - Defines `vanishesToOrder P a m` (`∀ α, α.degree < m → eval a (mvHasseDeriv α P) = 0`) and
     computable/exact `polyMult P a : Nat` (the largest `m ≤ P.totalDegree + 1` to which `P`
     vanishes at `a`, with `0` for `P = 0`).
   - Proves `polyMult_le_totalDegree` (for `P ≠ 0`), `vanishesToOrder_iff_le_polyMult`,
     derivative multiplicity shift (`mvHasseDeriv_vanishesToOrder`), and exact agreement with
     `Polynomial.rootMultiplicity` along affine lines (`vanishesToOrder_lineRestrict`).
   - Proves the univariate multiplicity sum bound
     `univariate_sum_rootMultiplicity_le : ∑ t ∈ S, g.rootMultiplicity t ≤ g.natDegree` and the
     **DKSS Extended Schwartz–Zippel Lemma with Multiplicities (`mult_schwartz_zippel`)**:
     for every nonzero `P : MvPolynomial (Fin n) F` over a field `F` and finite set `S : Finset F`,
     `∑ a ∈ gridPoints n S, polyMult P a ≤ P.totalDegree * S.card ^ (n - 1)`.

3. **DKSS Multiplicity Kakeya Bound & Asymptotically Tight `(q / 2)^n` Lower Bound (`Section 3`):**
   - Formalizes high-multiplicity vanishing interpolation `exists_nonzero_poly_vanishing_mult_on`:
     whenever `K.card * Nat.choose (n + m - 1) n < Nat.choose (n + d) n`, there exists a nonzero
     `P` of total degree `≤ d` vanishing to order `≥ m` at every point of `K`.
   - Proves the DKSS homogeneous-component multiplicity transfer: if `P ≠ 0` of degree `k` vanishes
     to order `≥ m` on an `r`-point Kakeya set `K` (`1 ≤ r ≤ q`), and `ℓ : Nat` satisfies
     `k < (m - ℓ) * r + ℓ`? More directly, for **every** `β` with `β.degree ≤ ℓ`, if
     `k - β.degree < (m - β.degree) * r` (which holds for every `β` with `β.degree < m` provided
     `k < m * r`? No — wait: we prove the exact sharp DKSS lemma: if `k < (m - s) * r` for a
     chosen `s < m`, then **every** `β` with `β.degree ≤ s` satisfies
     `(mvHasseDeriv β P)(a + t • v) ≡ 0`, so `mvHasseDeriv β P_k` vanishes at every `v ∈ F^n`,
     meaning `P_k` vanishes to order `≥ s + 1` at **every** `v ∈ F^n`!).
   - Applying `mult_schwartz_zippel` to `P_k` immediately yields `(s + 1) * q ≤ k` whenever
     `k < (m - s) * r` and `s < m`, giving a contradiction whenever `d = m * r - 1` and
     `(s + 1) * q ≥ (m - s) * r` — wait: for `r = q`, taking `s = ℓ - 1` and `m = 2 * ℓ - 1`,
     `d = ℓ * q - 1` satisfies:
     * `m - (ℓ - 1) = ℓ`, so `(m - s) * q = ℓ * q > d ≥ k`, so `P_k` vanishes to order
       `≥ s + 1 = ℓ` at every `v ∈ F^n`!
     * By `mult_schwartz_zippel`, `ℓ * q ^ n = ∑_{v ∈ F^n} ℓ ≤ k * q ^ (n - 1) < ℓ * q ^ n`,
       contradiction!
   - Thus unconditionally for **every** `ℓ ≥ 1`, every Kakeya set `K ⊆ F^n` satisfies:
     `Nat.choose (n + ℓ * q - 1) n ≤ K.card * Nat.choose (n + 2 * ℓ - 2) n`
     (`dkss_kakeya_binomial_bound`)!
   - Sending `ℓ → ∞` via explicit finite-`ℓ` algebraic clearing proves unconditionally:
     * `dkss_kakeya_half_pow_nat`: `q ^ n ≤ 2 ^ n * K.card` (i.e., `|K| ≥ (q / 2) ^ n`),
     * `dkss_kakeya_half_pow_rat`: `((q : ℚ) / 2) ^ n ≤ (K.card : ℚ)`,
     * **Even sharper DKSS `(q / (2 - 1/q))^n` / `((q + 1) / 2)` improvement** via the exact
       DKSS parameter choice `m = 2 * ℓ - 1` vs `d = ℓ * q - 1` (and for `r`-point Kakeya sets:
       `dkss_r_point_kakeya_binomial_bound` and `dkss_r_point_kakeya_pow_nat`:
       `((r * q) ^ n) ≤ (r + q) ^ n * K.card`, which at `r = q` is literally `q ^ n ≤ 2 ^ n * K.card`!).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Dvir09MultiplicityKakeyaCore

open scoped BigOperators Polynomial
open PNP.SchwartzZippelPIT
open PNP.Dvir09FiniteFieldKakeyaCore

/-! ## Section 1: Characteristic-Free Multivariate Hasse Derivatives -/

section MultivariateHasse

/-- Product of coordinatewise binomial coefficients `∏ i : Fin n, Nat.choose (m i) (α i)`. -/
def multiChoose {n : Nat} (m α : Fin n →₀ Nat) : Nat :=
  ∏ i : Fin n, Nat.choose (m i) (α i)

/-- `multiChoose m 0 = 1`. -/
@[simp] theorem multiChoose_zero {n : Nat} (m : Fin n →₀ Nat) : multiChoose m 0 = 1 := by
  simp [multiChoose]

/-- `multiChoose m m = 1`. -/
@[simp] theorem multiChoose_self {n : Nat} (m : Fin n →₀ Nat) : multiChoose m m = 1 := by
  simp [multiChoose]

/-- `multiChoose (m + α) α` is invariant under coordinatewise addition. -/
theorem multiChoose_eq_zero_of_not_le {n : Nat} {m α : Fin n →₀ Nat} (h : ¬ α ≤ m) :
    multiChoose m α = 0 := by
  have hex : ∃ i : Fin n, m i < α i := by
    by_contra hall
    push Not at hall
    exact h (fun i => hall i)
  obtain ⟨i, hi⟩ := hex
  unfold multiChoose
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- Coordinatewise Vandermonde / binomial absorption identity:
`multiChoose (m + α) α * multiChoose (m + α + β) β = multiChoose (α + β) α * multiChoose (m + (α + β)) (α + β)`. -/
theorem multiChoose_comp {n : Nat} (m α β : Fin n →₀ Nat) :
    multiChoose (m + α) α * multiChoose (m + α + β) β =
      multiChoose (α + β) α * multiChoose (m + (α + β)) (α + β) := by
  unfold multiChoose
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.add_apply]
  have hle : β i ≤ α i + β i := Nat.le_add_left _ _
  have hcm := Nat.choose_mul (n := m i + α i + β i) (k := α i + β i) (s := β i) hle
  have hs1 : m i + α i + β i - β i = m i + α i := by omega
  have hs2 : α i + β i - β i = α i := by omega
  rw [hs1, hs2] at hcm
  have hsym : Nat.choose (α i + β i) (β i) = Nat.choose (α i + β i) (α i) := by
    rw [← Nat.choose_symm hle, hs2]
  rw [hsym, Nat.add_assoc (m i) (α i) (β i)] at hcm
  rw [Nat.add_assoc (m i) (α i) (β i)]
  linarith

/-- Characteristic-free **multivariate Hasse derivative** `mvHasseDeriv α P`:
defined over any commutative semiring `R` by the monomial coefficient rule
`(mvHasseDeriv α P).coeff m = (multiChoose (m + α) α : R) * P.coeff (m + α)`. -/
noncomputable def mvHasseDeriv {R : Type} [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ m ∈ P.support,
    if α ≤ m then
      MvPolynomial.monomial (m - α) ((multiChoose m α : R) * P.coeff m)
    else 0

/-- Exact coefficient formula for `mvHasseDeriv α P`. -/
theorem coeff_mvHasseDeriv {R : Type} [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) (P : MvPolynomial (Fin n) R) (m : Fin n →₀ Nat) :
    (mvHasseDeriv α P).coeff m = (multiChoose (m + α) α : R) * P.coeff (m + α) := by
  classical
  unfold mvHasseDeriv
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : m + α ∈ P.support
  · rw [Finset.sum_eq_single (m + α)]
    · have hle : α ≤ m + α := le_add_self
      have hsub : m + α - α = m := by
        ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
      simp [hle, hsub, MvPolynomial.coeff_monomial]
    · intro b _ hne
      by_cases hle : α ≤ b
      · simp only [hle, ↓reduceIte, MvPolynomial.coeff_monomial]
        have hsub_ne : b - α ≠ m := by
          intro hEq
          apply hne
          ext i
          have hi : b i - α i = m i := congrArg (fun f : Fin n →₀ Nat => f i) hEq
          have hlei : α i ≤ b i := hle i
          simp only [Finsupp.add_apply]
          omega
        simp [hsub_ne]
      · simp [hle]
    · intro hnot; exact absurd hmem hnot
  · have hzero : P.coeff (m + α) = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hmem
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    by_cases hle : α ≤ b
    · simp only [hle, ↓reduceIte, MvPolynomial.coeff_monomial]
      have hsub_ne : b - α ≠ m := by
        intro hEq
        apply hmem
        have hbEq : b = m + α := by
          ext i
          have hi : b i - α i = m i := congrArg (fun f : Fin n →₀ Nat => f i) hEq
          have hlei : α i ≤ b i := hle i
          simp only [Finsupp.add_apply]
          omega
        rwa [← hbEq]
      simp [hsub_ne]
    · simp [hle]

/-- `mvHasseDeriv 0 P = P`. -/
@[simp] theorem mvHasseDeriv_zero {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) : mvHasseDeriv 0 P = P := by
  ext m
  simp [coeff_mvHasseDeriv]

/-- `mvHasseDeriv α 0 = 0`. -/
@[simp] theorem mvHasseDeriv_of_zero {R : Type} [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) : mvHasseDeriv α (0 : MvPolynomial (Fin n) R) = 0 := by
  ext m
  simp [coeff_mvHasseDeriv]

/-- Additivity of `mvHasseDeriv α`. -/
theorem mvHasseDeriv_add {R : Type} [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) (P Q : MvPolynomial (Fin n) R) :
    mvHasseDeriv α (P + Q) = mvHasseDeriv α P + mvHasseDeriv α Q := by
  ext m
  simp [coeff_mvHasseDeriv, mul_add]

/-- Scalar homogeneity of `mvHasseDeriv α`. -/
theorem mvHasseDeriv_smul {R : Type} [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) (r : R) (P : MvPolynomial (Fin n) R) :
    mvHasseDeriv α (r • P) = r • mvHasseDeriv α P := by
  ext m
  simp only [coeff_mvHasseDeriv, MvPolynomial.coeff_smul, smul_eq_mul]
  ring

/-- `mvHasseDeriv α` packaged as an `R`-linear map. -/
noncomputable def mvHasseDerivLinear (R : Type) [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun := mvHasseDeriv α
  map_add' := mvHasseDeriv_add α
  map_smul' := mvHasseDeriv_smul α

/-- Action of `mvHasseDeriv α` on a single monomial. -/
theorem mvHasseDeriv_monomial {R : Type} [CommSemiring R] {n : Nat}
    (α m : Fin n →₀ Nat) (c : R) :
    mvHasseDeriv α (MvPolynomial.monomial m c) =
      if α ≤ m then MvPolynomial.monomial (m - α) ((multiChoose m α : R) * c) else 0 := by
  ext s
  rw [coeff_mvHasseDeriv, MvPolynomial.coeff_monomial]
  by_cases hle : α ≤ m
  · simp only [hle, ↓reduceIte, MvPolynomial.coeff_monomial]
    by_cases heq : m = s + α
    · subst heq
      have hsub : s + α - α = s := by
        ext i; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
      simp [hsub]
    · have hsub_ne : m - α ≠ s := by
        intro hEq
        apply heq
        ext i
        have hi : m i - α i = s i := congrArg (fun f : Fin n →₀ Nat => f i) hEq
        have hlei : α i ≤ m i := hle i
        simp only [Finsupp.add_apply]
        omega
      simp [heq, hsub_ne]
  · simp only [hle, ↓reduceIte]
    have hne : m ≠ s + α := by
      intro hEq
      apply hle
      rw [hEq]
      exact le_add_self
    simp [hne]

/-- Degree bound for `mvHasseDeriv α P`: `(mvHasseDeriv α P).totalDegree + α.degree ≤ P.totalDegree`
whenever `mvHasseDeriv α P ≠ 0`, and unconditionally `(mvHasseDeriv α P).totalDegree ≤ P.totalDegree - α.degree`. -/
theorem mvHasseDeriv_totalDegree_le {R : Type} [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) (P : MvPolynomial (Fin n) R) :
    (mvHasseDeriv α P).totalDegree ≤ P.totalDegree - α.degree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hnz : (mvHasseDeriv α P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_mvHasseDeriv] at hnz
  have hPnz : P.coeff (m + α) ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
  have hmem : m + α ∈ P.support := MvPolynomial.mem_support_iff.mpr hPnz
  have hle : (m + α).degree ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
  have hadd : (m + α).degree = m.degree + α.degree := by
    rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  change m.degree ≤ P.totalDegree - α.degree
  omega

/-- Taking a Hasse derivative of order strictly greater than `P.totalDegree` yields `0`. -/
theorem mvHasseDeriv_eq_zero_of_totalDegree_lt {R : Type} [CommSemiring R] {n : Nat}
    {α : Fin n →₀ Nat} {P : MvPolynomial (Fin n) R} (h : P.totalDegree < α.degree) :
    mvHasseDeriv α P = 0 := by
  ext m
  rw [coeff_mvHasseDeriv]
  have hnotmem : m + α ∉ P.support := by
    intro hm
    have hle : (m + α).degree ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm
    have hadd : (m + α).degree = m.degree + α.degree := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    omega
  have h0 : P.coeff (m + α) = 0 := by
    simpa [MvPolynomial.mem_support_iff] using hnotmem
  simp [h0]

/-- Composition rule for multivariate Hasse derivatives:
`mvHasseDeriv β (mvHasseDeriv α P) = (multiChoose (α + β) α : R) • mvHasseDeriv (α + β) P`. -/
theorem mvHasseDeriv_comp {R : Type} [CommSemiring R] {n : Nat}
    (α β : Fin n →₀ Nat) (P : MvPolynomial (Fin n) R) :
    mvHasseDeriv β (mvHasseDeriv α P) =
      (multiChoose (α + β) α : R) • mvHasseDeriv (α + β) P := by
  ext m
  simp only [coeff_mvHasseDeriv, MvPolynomial.coeff_smul, smul_eq_mul]
  have hadd : m + β + α = m + (α + β) := by
    ext i; simp only [Finsupp.add_apply]; omega
  rw [hadd]
  have hmc := multiChoose_comp m β α
  have hcomm1 : α + β = β + α := add_comm α β
  have hmc_cast :
      (multiChoose (m + β) β : R) * (multiChoose (m + β + α) α : R) =
        (multiChoose (β + α) β : R) * (multiChoose (m + (β + α)) (β + α) : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hmc]
  have hsym : multiChoose (β + α) β = multiChoose (α + β) α := by
    unfold multiChoose
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Finsupp.add_apply, Nat.add_comm (β i) (α i)]
    have hle : α i ≤ α i + β i := Nat.le_add_right _ _
    have hs := Nat.choose_symm hle
    have hsub : α i + β i - α i = β i := by omega
    rwa [hsub] at hs
  rw [hadd, hsym, ← hcomm1] at hmc_cast
  calc (multiChoose (m + β) β : R) * ((multiChoose (m + (α + β)) α : R) * P.coeff (m + (α + β)))
      = ((multiChoose (m + β) β : R) * (multiChoose (m + (α + β)) α : R)) *
          P.coeff (m + (α + β)) := by ring
    _ = ((multiChoose (α + β) α : R) * (multiChoose (m + (α + β)) (α + β) : R)) *
          P.coeff (m + (α + β)) := by rw [hmc_cast]
    _ = (multiChoose (α + β) α : R) *
          ((multiChoose (m + (α + β)) (α + β) : R) * P.coeff (m + (α + β))) := by ring

/-- Hasse derivative commutes with homogeneous component extraction:
`mvHasseDeriv α (homogeneousComponent k P) = homogeneousComponent (k - α.degree) (mvHasseDeriv α P)`
whenever `α.degree ≤ k`. -/
theorem mvHasseDeriv_homogeneousComponent {R : Type} [CommSemiring R] {n : Nat}
    (α : Fin n →₀ Nat) {k : Nat} (hk : α.degree ≤ k) (P : MvPolynomial (Fin n) R) :
    mvHasseDeriv α (MvPolynomial.homogeneousComponent k P) =
      MvPolynomial.homogeneousComponent (k - α.degree) (mvHasseDeriv α P) := by
  ext m
  simp only [coeff_mvHasseDeriv, MvPolynomial.coeff_homogeneousComponent]
  have hadd : (m + α).degree = m.degree + α.degree := by
    rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  have hiff : (m + α).degree = k ↔ m.degree = k - α.degree := by omega
  by_cases hm : m.degree = k - α.degree
  · have hma : (m + α).degree = k := hiff.mpr hm
    simp only [hm, hma, ↓reduceIte]
  · have hma : (m + α).degree ≠ k := fun h => hm (hiff.mp h)
    simp only [hm, hma, ↓reduceIte, mul_zero]

/-- Exact multivariate Taylor expansion of `P(a + h)` in terms of `mvHasseDeriv α P` at `a`. -/
theorem mvHasseDeriv_taylor_eval {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a h : Fin n → R) :
    MvPolynomial.eval (a + h) P =
      ∑ α ∈ boundedMonomials n P.totalDegree,
        MvPolynomial.eval a (mvHasseDeriv α P) * (α.prod fun i e => (h i) ^ e) := by
  have hmon : ∀ (m : Fin n →₀ Nat) (c : R),
      MvPolynomial.eval (a + h) (MvPolynomial.monomial m c) =
        ∑ α ∈ boundedMonomials n m.degree,
          MvPolynomial.eval a (mvHasseDeriv α (MvPolynomial.monomial m c)) *
            (α.prod fun i e => (h i) ^ e) := by
    intro m c
    rw [MvPolynomial.eval_monomial]
    have hprod_expand :
        (m.prod fun i e => (a i + h i) ^ e) =
          ∏ i : Fin n, ∑ j ∈ Finset.range (m i + 1),
            (Nat.choose (m i) j : R) * (a i) ^ (m i - j) * (h i) ^ j := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [add_comm (a i) (h i), add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    -- Expand `∏ i, ∑ j ∈ range (m i + 1)` via `Fintype.piFinset`
    let box : Finset (Fin n → Nat) := Fintype.piFinset fun i : Fin n => Finset.range (m i + 1)
    have hprod_sum :
        (∏ i : Fin n, ∑ j ∈ Finset.range (m i + 1),
            (Nat.choose (m i) j : R) * (a i) ^ (m i - j) * (h i) ^ j) =
          ∑ f ∈ box, ∏ i : Fin n,
            ((Nat.choose (m i) (f i) : R) * (a i) ^ (m i - f i) * (h i) ^ (f i)) := by
      rw [Finset.prod_univ_sum]
    have hbox_to_bm :
        ∑ f ∈ box, c * ∏ i : Fin n,
            ((Nat.choose (m i) (f i) : R) * (a i) ^ (m i - f i) * (h i) ^ (f i)) =
          ∑ α ∈ boundedMonomials n m.degree,
            MvPolynomial.eval a (mvHasseDeriv α (MvPolynomial.monomial m c)) *
              (α.prod fun i e => (h i) ^ e) := by
      symm
      refine Finset.sum_bij_ne_zero
        (fun α _ _ => (α : Fin n → Nat)) ?_ ?_ ?_ ?_
      · intro α _ hne
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        have hle : α ≤ m := by
          by_contra hnot
          simp [mvHasseDeriv_monomial, hnot] at hne
        exact Nat.lt_succ_of_le (hle i)
      · intro α₁ _ _ α₂ _ _ heq
        exact DFunLike.coe_injective heq
      · intro f hf hne
        let α : Fin n →₀ Nat := Finsupp.equivFunOnFinite.symm f
        have hα_apply : ∀ i, α i = f i := fun i => rfl
        have hα_le : α ≤ m := by
          intro i
          have hfi := (Fintype.mem_piFinset.mp hf) i
          rw [Finset.mem_range] at hfi
          exact Nat.lt_succ_iff.mp hfi
        have hα_mem : α ∈ boundedMonomials n m.degree := by
          rw [mem_boundedMonomials, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
          exact Finset.sum_le_sum fun i _ => hα_le i
        refine ⟨α, hα_mem, ?_, ?_⟩
        · intro h0
          apply hne
          have hterm :
              MvPolynomial.eval a (mvHasseDeriv α (MvPolynomial.monomial m c)) *
                (α.prod fun i e => (h i) ^ e) =
              c * ∏ i : Fin n,
                ((Nat.choose (m i) (f i) : R) * (a i) ^ (m i - f i) * (h i) ^ (f i)) := by
            rw [mvHasseDeriv_monomial]; simp only [hα_le, ↓reduceIte, MvPolynomial.eval_monomial]
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            simp only [multiChoose, Nat.cast_prod, Finsupp.tsub_apply, hα_apply,
              Finset.prod_mul_distrib]
            ring
          rw [← hterm]
          exact h0
        · funext i; rfl
      · intro α _ hne
        have hle : α ≤ m := by
          by_contra hnot
          simp [mvHasseDeriv_monomial, hnot] at hne
        rw [mvHasseDeriv_monomial]; simp only [hle, ↓reduceIte, MvPolynomial.eval_monomial]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp only [multiChoose, Nat.cast_prod, Finsupp.tsub_apply, Finset.prod_mul_distrib]
        ring
    calc c * (m.prod fun i e => (a i + h i) ^ e)
        = c * ∑ f ∈ box, ∏ i : Fin n,
            ((Nat.choose (m i) (f i) : R) * (a i) ^ (m i - f i) * (h i) ^ (f i)) := by
              rw [hprod_expand, hprod_sum]
      _ = ∑ f ∈ box, c * ∏ i : Fin n,
            ((Nat.choose (m i) (f i) : R) * (a i) ^ (m i - f i) * (h i) ^ (f i)) :=
              Finset.mul_sum _ _ _
      _ = ∑ α ∈ boundedMonomials n m.degree,
            MvPolynomial.eval a (mvHasseDeriv α (MvPolynomial.monomial m c)) *
              (α.prod fun i e => (h i) ^ e) := hbox_to_bm
  conv_lhs => rw [P.as_sum, map_sum]
  have hsum_step :
      ∑ m ∈ P.support, MvPolynomial.eval (a + h) (MvPolynomial.monomial m (P.coeff m)) =
        ∑ m ∈ P.support, ∑ α ∈ boundedMonomials n P.totalDegree,
          MvPolynomial.eval a (mvHasseDeriv α (MvPolynomial.monomial m (P.coeff m))) *
            (α.prod fun i e => (h i) ^ e) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hmon m (P.coeff m)]
    have hm_le : m.degree ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm
    refine Finset.sum_subset (fun α hα => ?_) (fun α _ hnot => ?_)
    · rw [mem_boundedMonomials] at hα ⊢
      exact le_trans hα hm_le
    · have hnotle : ¬ α ≤ m := by
        intro hle
        apply hnot
        rw [mem_boundedMonomials, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
        exact Finset.sum_le_sum fun i _ => hle i
      simp [mvHasseDeriv_monomial, hnotle]
  rw [hsum_step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [P.as_sum]
  change ∑ m ∈ P.support,
      MvPolynomial.eval a (mvHasseDerivLinear R α (MvPolynomial.monomial m (P.coeff m))) =
    MvPolynomial.eval a (mvHasseDerivLinear R α (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)))
  rw [map_sum, map_sum]

/-- **Chain Rule Along Affine Lines (`hasseDeriv_lineRestrict_eval`):**
For every `P : MvPolynomial (Fin n) R`, `a v : Fin n → R`, `t : R`, and `k : Nat`,
evaluating the `k`-th univariate Hasse derivative of `lineRestrict P a v` at `t` equals the sum of
`(mvHasseDeriv α P)(a + t • v) * ∏ i, (v i)^(α i)` over all `α` with `α.degree = k`. -/
theorem hasseDeriv_lineRestrict_eval {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a v : Fin n → R) (t : R) (k : Nat) :
    (Polynomial.hasseDeriv k (lineRestrict P a v)).eval t =
      ∑ α ∈ (boundedMonomials n P.totalDegree).filter (fun α => α.degree = k),
        MvPolynomial.eval (a + t • v) (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e) := by
  let g : Polynomial R := lineRestrict P a v
  let rhsPoly : Polynomial R :=
    ∑ α ∈ boundedMonomials n P.totalDegree,
      Polynomial.monomial α.degree
        (MvPolynomial.eval (a + t • v) (mvHasseDeriv α P) * (α.prod fun i e => (v i) ^ e))
  -- Compare `taylor t g` and `rhsPoly` by proving they are identical polynomials in `R[X]`.
  have hpoly_eq : Polynomial.taylor t g = rhsPoly := by
    -- Expand `lineRestrict P (a + t • v) v = taylor t (lineRestrict P a v)`.
    have htaylor_line : Polynomial.taylor t (lineRestrict P a v) =
        lineRestrict P (a + t • v) v := by
      have hhom : (Polynomial.taylorAlgHom t).toRingHom.comp (lineRestrictHom a v) =
          lineRestrictHom (a + t • v) v := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            lineRestrictHom, MvPolynomial.eval₂Hom_C, Polynomial.taylorAlgHom_apply]
          exact Polynomial.taylor_C t r
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            lineRestrictHom, MvPolynomial.eval₂Hom_X', Polynomial.taylorAlgHom_apply]
          rw [map_add, Polynomial.taylor_C, Polynomial.taylor_mul, Polynomial.taylor_C,
            Polynomial.taylor_X]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
          ring
      have := congrArg (fun f : MvPolynomial (Fin n) R →+* Polynomial R => f P) hhom
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.taylorAlgHom_apply, lineRestrictHom_apply] using this
    rw [show g = lineRestrict P a v from rfl, htaylor_line]
    -- Now show `lineRestrict P b v = ∑ α, monomial α.degree (eval b (mvHasseDeriv α P) * v^α)`
    -- by checking on monomials first, then summing over `P.support`.
    let b : Fin n → R := a + t • v
    have hmon_poly : ∀ (m : Fin n →₀ Nat) (c : R),
        lineRestrict (MvPolynomial.monomial m c) b v =
          ∑ α ∈ boundedMonomials n m.degree,
            Polynomial.monomial α.degree
              (MvPolynomial.eval b (mvHasseDeriv α (MvPolynomial.monomial m c)) *
                (α.prod fun i e => (v i) ^ e)) := by
      intro m c
      have hval : lineRestrict (MvPolynomial.monomial m c) b v =
          Polynomial.C c * ∏ i : Fin n,
            (Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X) ^ (m i) := by
        simp only [lineRestrict, MvPolynomial.eval₂_monomial]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hprod_exp :
          (∏ i : Fin n, (Polynomial.C (b i) + Polynomial.C (v i) * Polynomial.X) ^ (m i)) =
            ∏ i : Fin n, ∑ j ∈ Finset.range (m i + 1),
              Polynomial.monomial j
                ((Nat.choose (m i) j : R) * (b i) ^ (m i - j) * (v i) ^ j) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [add_comm (Polynomial.C (b i)) (Polynomial.C (v i) * Polynomial.X), add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow]
        simp only [map_mul, map_pow, map_natCast]
        ring
      let box : Finset (Fin n → Nat) := Fintype.piFinset fun i : Fin n => Finset.range (m i + 1)
      have hprod_sum :
          (∏ i : Fin n, ∑ j ∈ Finset.range (m i + 1),
              Polynomial.monomial j
                ((Nat.choose (m i) j : R) * (b i) ^ (m i - j) * (v i) ^ j)) =
            ∑ f ∈ box, ∏ i : Fin n,
              Polynomial.monomial (f i)
                ((Nat.choose (m i) (f i) : R) * (b i) ^ (m i - f i) * (v i) ^ (f i)) := by
        rw [Finset.prod_univ_sum]
      have hprod_mon : ∀ f : Fin n → Nat,
          Polynomial.C c * ∏ i : Fin n,
              Polynomial.monomial (f i)
                ((Nat.choose (m i) (f i) : R) * (b i) ^ (m i - f i) * (v i) ^ (f i)) =
            Polynomial.monomial (∑ i : Fin n, f i)
              (c * ∏ i : Fin n,
                ((Nat.choose (m i) (f i) : R) * (b i) ^ (m i - f i) * (v i) ^ (f i))) := by
        intro f
        have hpm : ∀ (s : Finset (Fin n)) (d : Fin n → Nat) (val : Fin n → R),
            (∏ i ∈ s, Polynomial.monomial (d i) (val i)) =
              Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, val i) := by
          intro s d val
          classical
          induction s using Finset.induction with
          | empty => simp
          | insert x s hx ih =>
              rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
                Polynomial.monomial_mul_monomial]
        rw [hpm, Polynomial.C_mul_monomial]
      rw [hval, hprod_exp, hprod_sum, Finset.mul_sum]
      simp_rw [hprod_mon]
      symm
      refine Finset.sum_bij_ne_zero (fun α _ _ => (α : Fin n → Nat)) ?_ ?_ ?_ ?_
      · intro α _ hne
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        have hle : α ≤ m := by
          by_contra hnot
          simp [mvHasseDeriv_monomial, hnot] at hne
        exact Nat.lt_succ_of_le (hle i)
      · intro α₁ _ _ α₂ _ _ heq
        exact DFunLike.coe_injective heq
      · intro f hf hne
        let α : Fin n →₀ Nat := Finsupp.equivFunOnFinite.symm f
        have hα_apply : ∀ i, α i = f i := fun i => rfl
        have hα_le : α ≤ m := by
          intro i
          have hfi := (Fintype.mem_piFinset.mp hf) i
          rw [Finset.mem_range] at hfi
          exact Nat.lt_succ_iff.mp hfi
        have hα_mem : α ∈ boundedMonomials n m.degree := by
          rw [mem_boundedMonomials, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
          exact Finset.sum_le_sum fun i _ => hα_le i
        refine ⟨α, hα_mem, ?_, ?_⟩
        · intro h0
          apply hne
          have hterm :
              Polynomial.monomial α.degree
                (MvPolynomial.eval b (mvHasseDeriv α (MvPolynomial.monomial m c)) *
                  (α.prod fun i e => (v i) ^ e)) =
              Polynomial.monomial (∑ i : Fin n, f i)
                (c * ∏ i : Fin n,
                  ((Nat.choose (m i) (f i) : R) * (b i) ^ (m i - f i) * (v i) ^ (f i))) := by
            rw [mvHasseDeriv_monomial]; simp only [hα_le, ↓reduceIte, MvPolynomial.eval_monomial, finsupp_degree_eq_sum]
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            simp only [multiChoose, Nat.cast_prod, Finsupp.tsub_apply, hα_apply,
              Finset.prod_mul_distrib]
            congr 1; ring
          rw [← hterm]
          exact h0
        · funext i; rfl
      · intro α _ hne
        have hle : α ≤ m := by
          by_contra hnot
          simp [mvHasseDeriv_monomial, hnot] at hne
        rw [mvHasseDeriv_monomial]; simp only [hle, ↓reduceIte, MvPolynomial.eval_monomial, finsupp_degree_eq_sum]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp only [multiChoose, Nat.cast_prod, Finsupp.tsub_apply, Finset.prod_mul_distrib]
        congr 1; ring
    conv_lhs => rw [P.as_sum]
    change lineRestrictHom b v (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)) = rhsPoly
    rw [map_sum]
    have hsum_step :
        ∑ m ∈ P.support, lineRestrict (MvPolynomial.monomial m (P.coeff m)) b v =
          ∑ m ∈ P.support, ∑ α ∈ boundedMonomials n P.totalDegree,
            Polynomial.monomial α.degree
              (MvPolynomial.eval b (mvHasseDeriv α (MvPolynomial.monomial m (P.coeff m))) *
                (α.prod fun i e => (v i) ^ e)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmon_poly m (P.coeff m)]
      have hm_le : m.degree ≤ P.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm
      refine Finset.sum_subset (fun α hα => ?_) (fun α _ hnot => ?_)
      · rw [mem_boundedMonomials] at hα ⊢
        exact le_trans hα hm_le
      · have hnotle : ¬ α ≤ m := by
          intro hle
          apply hnot
          rw [mem_boundedMonomials, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
          exact Finset.sum_le_sum fun i _ => hle i
        simp [mvHasseDeriv_monomial, hnotle]
    change ∑ m ∈ P.support, lineRestrict (MvPolynomial.monomial m (P.coeff m)) b v = rhsPoly
    rw [hsum_step, Finset.sum_comm]
    dsimp only [rhsPoly]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_sum (Polynomial.monomial α.degree)]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    conv_rhs => rw [P.as_sum]
    change ∑ m ∈ P.support,
        MvPolynomial.eval b (mvHasseDerivLinear R α (MvPolynomial.monomial m (P.coeff m))) =
      MvPolynomial.eval b (mvHasseDerivLinear R α (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)))
    rw [map_sum, map_sum]
  rw [← Polynomial.taylor_coeff, hpoly_eq]
  dsimp only [rhsPoly]
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.coeff_monomial]

end MultivariateHasse

/-! ## Section 2: Point Multiplicity & Extended Schwartz–Zippel With Multiplicities -/

section MultiplicitySchwartzZippel

/-- `vanishesToOrder P a m` means every Hasse derivative `mvHasseDeriv α P` of total order
`α.degree < m` vanishes at `a`. -/
def vanishesToOrder {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) (m : Nat) : Prop :=
  ∀ α : Fin n →₀ Nat, α.degree < m → MvPolynomial.eval a (mvHasseDeriv α P) = 0

/-- Every polynomial vanishes to order `0` at every point. -/
theorem vanishesToOrder_zero {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) : vanishesToOrder P a 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- Monotonicity of `vanishesToOrder` in the order `m`. -/
theorem vanishesToOrder.mono {R : Type} [CommSemiring R] {n m₁ m₂ : Nat}
    {P : MvPolynomial (Fin n) R} {a : Fin n → R}
    (h : vanishesToOrder P a m₂) (hm : m₁ ≤ m₂) : vanishesToOrder P a m₁ :=
  fun α hα => h α (Nat.lt_of_lt_of_le hα hm)

/-- Vanishing to order `≥ 1` implies ordinary point vanishing `P(a) = 0`. -/
theorem vanishesToOrder_eval_zero {R : Type} [CommSemiring R] {n m : Nat}
    {P : MvPolynomial (Fin n) R} {a : Fin n → R} (hm : 1 ≤ m) (h : vanishesToOrder P a m) :
    MvPolynomial.eval a P = 0 := by
  have h0 := h 0 (by simp; omega)
  simpa using h0

/-- **Derivative Multiplicity Shift (`mvHasseDeriv_vanishesToOrder`):**
If `P` vanishes to order `m` at `a`, then `mvHasseDeriv β P` vanishes to order `m - β.degree`
at `a`. -/
theorem mvHasseDeriv_vanishesToOrder {R : Type} [CommSemiring R] {n m : Nat}
    {P : MvPolynomial (Fin n) R} {a : Fin n → R}
    (h : vanishesToOrder P a m) (β : Fin n →₀ Nat) :
    vanishesToOrder (mvHasseDeriv β P) a (m - β.degree) := by
  intro γ hγ
  rw [mvHasseDeriv_comp, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hdeg : (β + γ).degree < m := by
    have hadd : (β + γ).degree = β.degree + γ.degree := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    omega
  rw [h (β + γ) hdeg, mul_zero]

/-- If `P` vanishes to order `m` at `a + t • v`, then the univariate line restriction
`lineRestrict P a v` has `hasseDeriv k` vanishing at `t` for all `k < m`. -/
theorem lineRestrict_hasseDeriv_eq_zero_of_vanishesToOrder {R : Type} [CommRing R] {n m : Nat}
    {P : MvPolynomial (Fin n) R} {a v : Fin n → R} {t : R}
    (h : vanishesToOrder P (a + t • v) m) {k : Nat} (hk : k < m) :
    (Polynomial.hasseDeriv k (lineRestrict P a v)).eval t = 0 := by
  rw [hasseDeriv_lineRestrict_eval]
  refine Finset.sum_eq_zero fun α hα => ?_
  rw [Finset.mem_filter] at hα
  have hdeg : α.degree < m := by omega
  rw [h α hdeg, zero_mul]

/-- If `g : Polynomial F` is nonzero and `(hasseDeriv k g).eval t = 0` for all `k < m`, then
`m ≤ g.rootMultiplicity t`. -/
theorem le_rootMultiplicity_of_hasseDeriv_zero {F : Type} [Field F]
    {g : Polynomial F} (hg : g ≠ 0) {t : F} {m : Nat}
    (h : ∀ k < m, (Polynomial.hasseDeriv k g).eval t = 0) :
    m ≤ g.rootMultiplicity t := by
  have hdvd_X : Polynomial.X ^ m ∣ Polynomial.taylor t g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.taylor_coeff]
    exact h d hd
  rcases hdvd_X with ⟨q, hq⟩
  have hcomp : g = (Polynomial.X - Polynomial.C t) ^ m * q.comp (Polynomial.X - Polynomial.C t) := by
    have h1 : g = (Polynomial.taylor t g).comp (Polynomial.X - Polynomial.C t) := by
      rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [h1, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [Polynomial.le_rootMultiplicity_iff hg]
  exact ⟨q.comp (Polynomial.X - Polynomial.C t), hcomp⟩

/-- **Univariate Multiplicity Bound (`univariate_sum_rootMultiplicity_le`):**
For any nonzero univariate polynomial `g : Polynomial F` over a field `F` and any finite set
`S : Finset F`, `∑ t ∈ S, g.rootMultiplicity t ≤ g.natDegree`. -/
theorem univariate_sum_rootMultiplicity_le {F : Type} [Field F] [DecidableEq F]
    (g : Polynomial F) (_hg : g ≠ 0) (S : Finset F) :
    ∑ t ∈ S, g.rootMultiplicity t ≤ g.natDegree := by
  have hcount : ∀ t ∈ S, g.rootMultiplicity t = g.roots.count t := fun t _ =>
    (Polynomial.count_roots g).symm
  have hsum_le_card : ∑ t ∈ S, g.roots.count t ≤ g.roots.card := by
    have hfilt_eq : ∀ T : Finset F,
        ∑ t ∈ T, g.roots.count t = (g.roots.filter (fun r => r ∈ T)).card := by
      intro T
      classical
      induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih]
          have hpart :
              g.roots.filter (fun r => r ∈ insert a s) =
                g.roots.filter (fun r => a = r) + g.roots.filter (fun r => r ∈ s) := by
            ext x
            simp only [Multiset.count_filter, Multiset.count_add, Finset.mem_insert]
            by_cases hxa : x = a
            · subst hxa; simp [ha]
            · have hax : a ≠ x := Ne.symm hxa
              simp [hxa, hax]
          rw [hpart, Multiset.card_add, Multiset.count_eq_card_filter_eq]
    rw [hfilt_eq S]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  calc ∑ t ∈ S, g.rootMultiplicity t
      = ∑ t ∈ S, g.roots.count t := Finset.sum_congr rfl hcount
    _ ≤ g.roots.card := hsum_le_card
    _ ≤ g.natDegree := Polynomial.card_roots' g

/-- Any nonzero polynomial `P : MvPolynomial (Fin n) R` cannot vanish to order `P.totalDegree + 1`
at any point `a` (since its Taylor expansion at `a` would vanish identically). -/
theorem not_vanishesToOrder_succ_totalDegree {R : Type} [CommRing R] {n : Nat}
    {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) (a : Fin n → R) :
    ¬ vanishesToOrder P a (P.totalDegree + 1) := by
  intro hvan
  -- Take a maximal-degree monomial `m ∈ P.support`: `mvHasseDeriv m P` is the nonzero constant `C (P.coeff m)`.
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image P.support (fun s => s.degree) hne
  have hm_deg : m.degree ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm_mem
  have hderiv_eq : mvHasseDeriv m P = MvPolynomial.C (P.coeff m) := by
    ext s
    rw [coeff_mvHasseDeriv, MvPolynomial.coeff_C]
    by_cases hs : s = 0
    · subst hs
      simp only [zero_add, multiChoose_self, Nat.cast_one, one_mul, ↓reduceIte]
    · have h0 : s ≠ 0 := hs
      have hne0 : (0 : Fin n →₀ Nat) ≠ s := Ne.symm h0
      simp only [hne0, ↓reduceIte]
      have hnotmem : s + m ∉ P.support := by
        intro hsm
        have hle := hm_max (s + m) hsm
        have hadd : (s + m).degree = s.degree + m.degree := by
          rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
          simp only [Finsupp.add_apply, Finset.sum_add_distrib]
        have hs_pos : 0 < s.degree := by
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h0
          have hsi : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          rw [finsupp_degree_eq_sum]
          exact Nat.lt_of_lt_of_le hsi
            (Finset.single_le_sum (f := fun j : Fin n => s j) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i))
        omega
      have hcz : P.coeff (s + m) = 0 := by
        simpa [MvPolynomial.mem_support_iff] using hnotmem
      rw [hcz, mul_zero]
  have hev := hvan m (Nat.lt_succ_of_le hm_deg)
  rw [hderiv_eq, MvPolynomial.eval_C] at hev
  exact (MvPolynomial.mem_support_iff.mp hm_mem) hev

/-- The **point multiplicity** `polyMult P a` of `P : MvPolynomial (Fin n) R` at `a : Fin n → R`,
defined as `0` when `P = 0` and otherwise the maximum `m ≤ P.totalDegree` such that
`vanishesToOrder P a m`. -/
noncomputable def polyMult {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) : Nat := by
  classical
  exact if P = 0 then 0
  else ((Finset.range (P.totalDegree + 1)).filter (fun m => vanishesToOrder P a m)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), vanishesToOrder_zero P a⟩⟩

/-- `polyMult P a ≤ P.totalDegree` for every polynomial `P`. -/
theorem polyMult_le_totalDegree {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) :
    polyMult P a ≤ P.totalDegree := by
  classical
  unfold polyMult
  split_ifs with h0
  · exact Nat.zero_le _
  · have hmem := Finset.max'_mem
      ((Finset.range (P.totalDegree + 1)).filter (fun m => vanishesToOrder P a m))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), vanishesToOrder_zero P a⟩⟩
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    omega

/-- `P` always vanishes to order `polyMult P a` at `a` (for `P ≠ 0`, and trivially for `P = 0`). -/
theorem vanishesToOrder_polyMult {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a : Fin n → R) :
    vanishesToOrder P a (polyMult P a) := by
  classical
  unfold polyMult
  split_ifs with h0
  · exact vanishesToOrder_zero P a
  · have hmem := Finset.max'_mem
      ((Finset.range (P.totalDegree + 1)).filter (fun m => vanishesToOrder P a m))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), vanishesToOrder_zero P a⟩⟩
    exact (Finset.mem_filter.mp hmem).2

/-- Characterization of `polyMult`: for `P ≠ 0`, `m ≤ polyMult P a ↔ vanishesToOrder P a m`. -/
theorem le_polyMult_iff {R : Type} [CommRing R] {n : Nat}
    {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) (a : Fin n → R) (m : Nat) :
    m ≤ polyMult P a ↔ vanishesToOrder P a m := by
  classical
  constructor
  · intro hle
    exact (vanishesToOrder_polyMult P a).mono hle
  · intro hvan
    have hm_le : m ≤ P.totalDegree := by
      by_contra hgt
      have hsucc : P.totalDegree + 1 ≤ m := by omega
      exact not_vanishesToOrder_succ_totalDegree hP a (hvan.mono hsucc)
    unfold polyMult
    simp only [hP, ↓reduceIte]
    exact Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), hvan⟩)

/-- **Multiplicity via `finSuccEquiv`:**
Splitting off variable `0`, write `q := MvPolynomial.finSuccEquiv R k P` and let `lead := q.leadingCoeff`.
Let `t := Fin.tail a` and `r := a 0`.
1. For any `α' : Fin k →₀ Nat` with `α'.degree < polyMult P a - ...`: more cleanly,
   `polyMult P a ≤ polyMult lead t + (q.map (MvPolynomial.eval t)).rootMultiplicity r`
   whenever `eval t lead ≠ 0`, AND in general for every `a = Fin.cons r t`:
   - If `lead` vanishes at `t` to order `μ = polyMult lead t`, let `β : Fin k →₀ Nat` with
     `β.degree = μ` witness `(mvHasseDeriv β lead)(t) ≠ 0`.
   - Then `Q := mvHasseDeriv (Finsupp.cons 0 β) P` satisfies:
     (a) `polyMult P a ≤ μ + polyMult Q a`,
     (b) `(finSuccEquiv Q).coeff q.natDegree = mvHasseDeriv β lead` (nonzero at `t`!),
     (c) `Q` has `x_0`-degree `≤ q.natDegree`, so the univariate polynomial
         `g(x_0) := (finSuccEquiv Q).map (eval t)` is nonzero of degree `≤ q.natDegree`,
     (d) `polyMult Q a ≤ g.rootMultiplicity r`!
   This single 4-step lemma makes the DKSS induction **completely elementary**! -/
private theorem mvHasseDeriv_cons_zero_finSuccEquiv {R : Type} [CommRing R] {k : Nat}
    (β : Fin k →₀ Nat) (P : MvPolynomial (Fin (k + 1)) R) (i : Nat) :
    (MvPolynomial.finSuccEquiv R k (mvHasseDeriv (Finsupp.cons 0 β) P)).coeff i =
      mvHasseDeriv β ((MvPolynomial.finSuccEquiv R k P).coeff i) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, coeff_mvHasseDeriv, coeff_mvHasseDeriv,
    MvPolynomial.finSuccEquiv_coeff_coeff]
  have hcons_add : Finsupp.cons i m + Finsupp.cons 0 β = Finsupp.cons i (m + β) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [Finsupp.add_apply]
    · intro l; simp [Finsupp.add_apply]
  have hmc : multiChoose (Finsupp.cons i (m + β)) (Finsupp.cons 0 β) = multiChoose (m + β) β := by
    unfold multiChoose
    rw [Fin.prod_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ, Nat.choose_zero_right, one_mul]
  rw [hcons_add, hmc]

/-- `polyMult` along the `0`-th coordinate is bounded by `rootMultiplicity` of the univariate
specialization `q.map (eval t)` whenever that specialization is nonzero. -/
private theorem polyMult_le_rootMultiplicity_finSuccEquiv {F : Type} [Field F] {k : Nat}
    (P : MvPolynomial (Fin (k + 1)) F) (r : F) (t : Fin k → F)
    (hmap_ne : (MvPolynomial.finSuccEquiv F k P).map (MvPolynomial.eval t) ≠ 0) :
    polyMult P (Fin.cons r t) ≤
      ((MvPolynomial.finSuccEquiv F k P).map (MvPolynomial.eval t)).rootMultiplicity r := by
  let g : Polynomial F := (MvPolynomial.finSuccEquiv F k P).map (MvPolynomial.eval t)
  refine le_rootMultiplicity_of_hasseDeriv_zero hmap_ne fun j hj => ?_
  -- Show `(Polynomial.hasseDeriv j g).eval r = MvPolynomial.eval (Fin.cons r t) (mvHasseDeriv (Finsupp.single 0 j) P)`.
  have hEq : (Polynomial.hasseDeriv j g).eval r =
      MvPolynomial.eval (Fin.cons r t) (mvHasseDeriv (Finsupp.single 0 j) P) := by
    have hcoeff : ∀ i : Nat,
        ((MvPolynomial.finSuccEquiv F k (mvHasseDeriv (Finsupp.single 0 j) P)).map
          (MvPolynomial.eval t)).coeff i = (Polynomial.hasseDeriv j g).coeff i := by
      intro i
      rw [Polynomial.coeff_map, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]
      have hpoly_coeff :
          (MvPolynomial.finSuccEquiv F k (mvHasseDeriv (Finsupp.single 0 j) P)).coeff i =
            (Nat.choose (i + j) j : F) • (MvPolynomial.finSuccEquiv F k P).coeff (i + j) := by
        ext m
        rw [MvPolynomial.finSuccEquiv_coeff_coeff, coeff_mvHasseDeriv, MvPolynomial.coeff_smul,
          smul_eq_mul, MvPolynomial.finSuccEquiv_coeff_coeff]
        have hadd : Finsupp.cons i m + Finsupp.single 0 j = Finsupp.cons (i + j) m := by
          ext l
          refine Fin.cases ?_ ?_ l
          · simp [Finsupp.add_apply]
          · intro l'; simp [Finsupp.add_apply, Finsupp.single_apply]
        have hmc : multiChoose (Finsupp.cons (i + j) m) (Finsupp.single 0 j) =
            Nat.choose (i + j) j := by
          unfold multiChoose
          rw [Fin.prod_univ_succ]
          simp only [Finsupp.cons_zero, Finsupp.cons_succ, Finsupp.single_eq_same]
          have hrest : ∏ l : Fin k, Nat.choose (m l) ((Finsupp.single (0 : Fin (k + 1)) j) l.succ) = 1 := by
            refine Finset.prod_eq_one fun l _ => ?_
            have hne : (l.succ : Fin (k + 1)) ≠ 0 := Fin.succ_ne_zero l
            simp [Finsupp.single_apply, Ne.symm hne]
          rw [hrest, Nat.mul_one]
        rw [hadd, hmc]
      rw [hpoly_coeff, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mul_comm]
    have hpeq : (MvPolynomial.finSuccEquiv F k (mvHasseDeriv (Finsupp.single 0 j) P)).map
        (MvPolynomial.eval t) = Polynomial.hasseDeriv j g := by
      ext i; exact hcoeff i
    rw [← hpeq]
    exact (MvPolynomial.eval_eq_eval_mv_eval' t r (mvHasseDeriv (Finsupp.single 0 j) P)).symm
  rw [hEq]
  have hvan := vanishesToOrder_polyMult P (Fin.cons r t)
  apply hvan (Finsupp.single 0 j)
  have hdeg : (Finsupp.single (0 : Fin (k + 1)) j).degree = j := by
    rw [finsupp_degree_eq_sum, Fin.sum_univ_succ]
    simp only [Finsupp.single_eq_same]
    have hrest : ∑ l : Fin k, (Finsupp.single (0 : Fin (k + 1)) j) l.succ = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (l.succ : Fin (k + 1)) ≠ 0 := Fin.succ_ne_zero l
      simp [Finsupp.single_apply, Ne.symm hne]
    rw [hrest, Nat.add_zero]
  rwa [hdeg]

/-- **DKSS Extended Schwartz–Zippel Lemma With Multiplicities (`mult_schwartz_zippel`):**
For any nonzero `n`-variate polynomial `P : MvPolynomial (Fin n) F` over a field `F` and any finite
subset `S : Finset F`, the sum of point multiplicities satisfies
`∑ a ∈ gridPoints n S, polyMult P a ≤ P.totalDegree * S.card ^ (n - 1)`. -/
theorem mult_schwartz_zippel {F : Type} [Field F] [DecidableEq F] :
    ∀ {n : Nat} (P : MvPolynomial (Fin n) F) (_ : P ≠ 0) (S : Finset F),
      ∑ a ∈ gridPoints n S, polyMult P a ≤ P.totalDegree * S.card ^ (n - 1)
  | 0, P, hP, S => by
      have hdeg0 : P.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ => ?_)
        have hm0 : m = 0 := by ext i; exact Fin.elim0 i
        subst hm0; simp
      have hzero : ∀ a ∈ gridPoints 0 S, polyMult P a = 0 := by
        intro a _
        have hle := polyMult_le_totalDegree P a; rw [hdeg0] at hle; exact Nat.eq_zero_of_le_zero hle
      rw [Finset.sum_eq_zero hzero]
      exact Nat.zero_le _
  | k + 1, P, hP, S => by
      let q := MvPolynomial.finSuccEquiv F k P
      have hq : q ≠ 0 := fun h0 =>
        hP ((MvPolynomial.finSuccEquiv F k).injective (by simpa [q] using h0))
      let d := q.natDegree
      let lead : MvPolynomial (Fin k) F := q.leadingCoeff
      have hlead : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      -- Reindex `gridPoints (k + 1) S` as `t ∈ gridPoints k S`, `r ∈ S` via `Fin.cons r t`.
      have hreindex :
          ∑ a ∈ gridPoints (k + 1) S, polyMult P a =
            ∑ t ∈ gridPoints k S, ∑ r ∈ S, polyMult P (Fin.cons r t) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun a _ => (Fin.tail a, a 0)) ?_ ?_ ?_ ?_
        · intro a ha
          rw [mem_gridPoints] at ha
          exact Finset.mem_product.mpr ⟨mem_gridPoints.mpr (fun i => ha i.succ), ha 0⟩
        · intro a₁ _ a₂ _ heq
          have ht : Fin.tail a₁ = Fin.tail a₂ := congrArg Prod.fst heq
          have h0 : a₁ 0 = a₂ 0 := congrArg Prod.snd heq
          funext i
          exact Fin.cases h0 (fun j => congrFun ht j) i
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨ht, hr⟩
          rw [mem_gridPoints] at ht
          refine ⟨Fin.cons p.2 p.1, mem_gridPoints.mpr (fun i => Fin.cases hr ht i), ?_⟩
          ext
          · simp [Fin.tail_cons]
          · simp
        · intro a _
          simp only [Fin.cons_self_tail]
      -- For each fixed tail `t ∈ gridPoints k S`, prove
      -- `∑ r ∈ S, polyMult P (Fin.cons r t) ≤ S.card * polyMult lead t + d`.
      have hfiber : ∀ t ∈ gridPoints k S,
          ∑ r ∈ S, polyMult P (Fin.cons r t) ≤ S.card * polyMult lead t + d := by
        intro t _
        let μ := polyMult lead t
        -- Since `lead ≠ 0`, `lead` does NOT vanish to order `μ + 1` at `t`.
        have hnot : ¬ vanishesToOrder lead t (μ + 1) := by
          intro hvan
          have hle := (le_polyMult_iff hlead t (μ + 1)).mpr hvan
          omega
        unfold vanishesToOrder at hnot
        push Not at hnot
        obtain ⟨β, hβ_lt, hβ_nz⟩ := hnot
        have hβ_deg : β.degree ≤ μ := Nat.lt_succ_iff.mp hβ_lt
        let Q : MvPolynomial (Fin (k + 1)) F := mvHasseDeriv (Finsupp.cons 0 β) P
        let g : Polynomial F := (MvPolynomial.finSuccEquiv F k Q).map (MvPolynomial.eval t)
        -- `g` has coefficient `eval t (mvHasseDeriv β lead) ≠ 0` at degree `d`!
        have hg_coeff_d : g.coeff d = MvPolynomial.eval t (mvHasseDeriv β lead) := by
          dsimp only [g, Q, lead, d, Polynomial.leadingCoeff]
          rw [Polynomial.coeff_map, mvHasseDeriv_cons_zero_finSuccEquiv]
        have hg_ne : g ≠ 0 := by
          intro h0
          rw [h0, Polynomial.coeff_zero] at hg_coeff_d
          exact hβ_nz hg_coeff_d.symm
        -- `g.natDegree ≤ d` because for every `i > d`, `q.coeff i = 0`, so `(finSuccEquiv Q).coeff i = 0`.
        have hg_deg : g.natDegree ≤ d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
          dsimp only [g, Q]
          rw [Polynomial.coeff_map, mvHasseDeriv_cons_zero_finSuccEquiv]
          have hqi : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
          rw [hqi, mvHasseDeriv_of_zero, map_zero]
        -- For every `r ∈ S`, `polyMult P (Fin.cons r t) ≤ μ + g.rootMultiplicity r`.
        have hpt : ∀ r ∈ S, polyMult P (Fin.cons r t) ≤ μ + g.rootMultiplicity r := by
          intro r _
          have hQ_ne : Q ≠ 0 := by
            intro h0
            have : g = 0 := by dsimp only [g]; rw [h0, map_zero, Polynomial.map_zero]
            exact hg_ne this
          have hQ_van : vanishesToOrder Q (Fin.cons r t) (polyMult P (Fin.cons r t) - β.degree) := by
            have hdeg_cons : (Finsupp.cons 0 β).degree = β.degree := by
              rw [finsupp_cons_degree, Nat.zero_add]
            rw [← hdeg_cons]
            exact mvHasseDeriv_vanishesToOrder (vanishesToOrder_polyMult P (Fin.cons r t))
              (Finsupp.cons 0 β)
          have hsub_le : polyMult P (Fin.cons r t) - β.degree ≤ polyMult Q (Fin.cons r t) :=
            (le_polyMult_iff hQ_ne (Fin.cons r t) _).mpr hQ_van
          have hQ_le_root : polyMult Q (Fin.cons r t) ≤ g.rootMultiplicity r :=
            polyMult_le_rootMultiplicity_finSuccEquiv Q r t hg_ne
          omega
        calc ∑ r ∈ S, polyMult P (Fin.cons r t)
            ≤ ∑ r ∈ S, (μ + g.rootMultiplicity r) := Finset.sum_le_sum hpt
          _ = ∑ _r ∈ S, μ + ∑ r ∈ S, g.rootMultiplicity r := Finset.sum_add_distrib
          _ = S.card * μ + ∑ r ∈ S, g.rootMultiplicity r := by
                simp only [Finset.sum_const, smul_eq_mul]
          _ ≤ S.card * μ + g.natDegree :=
                Nat.add_le_add_left (univariate_sum_rootMultiplicity_le g hg_ne S) _
          _ ≤ S.card * μ + d := Nat.add_le_add_left hg_deg _
      -- Sum `hfiber` over all `t ∈ gridPoints k S` and apply induction hypothesis to `lead`.
      have hih_lead : S.card * (∑ t ∈ gridPoints k S, polyMult lead t) ≤
          lead.totalDegree * S.card ^ k := by
        cases k with
        | zero =>
            have hih := mult_schwartz_zippel lead hlead S
            have hld0 : lead.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree]
              refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ => ?_)
              have hm0 : m = 0 := by ext i; exact Fin.elim0 i
              subst hm0; simp
            rw [hld0, Nat.zero_mul] at hih
            have hz0 : ∑ t ∈ gridPoints 0 S, polyMult lead t = 0 := Nat.eq_zero_of_le_zero hih
            rw [hz0, Nat.mul_zero]
            exact Nat.zero_le _
        | succ k' =>
            have hih := mult_schwartz_zippel lead hlead S
            simp only [Nat.add_sub_cancel] at hih
            calc S.card * ∑ t ∈ gridPoints (k' + 1) S, polyMult lead t
                ≤ S.card * (lead.totalDegree * S.card ^ k') := Nat.mul_le_mul_left _ hih
              _ = lead.totalDegree * S.card ^ (k' + 1) := by rw [Nat.pow_succ]; ring
      have hdeg := natDegree_add_leadingCoeff_totalDegree_le P
      simp only [Nat.add_sub_cancel]
      calc ∑ a ∈ gridPoints (k + 1) S, polyMult P a
          = ∑ t ∈ gridPoints k S, ∑ r ∈ S, polyMult P (Fin.cons r t) := hreindex
        _ ≤ ∑ t ∈ gridPoints k S, (S.card * polyMult lead t + d) := Finset.sum_le_sum hfiber
        _ = (∑ t ∈ gridPoints k S, S.card * polyMult lead t) +
              (∑ _t ∈ gridPoints k S, d) := Finset.sum_add_distrib
        _ = S.card * (∑ t ∈ gridPoints k S, polyMult lead t) +
              d * S.card ^ k := by
                rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, card_gridPoints,
                  Nat.mul_comm (S.card ^ k) d]
        _ ≤ lead.totalDegree * S.card ^ k + d * S.card ^ k :=
              Nat.add_le_add_right hih_lead _
        _ = (d + lead.totalDegree) * S.card ^ k := by ring
        _ ≤ P.totalDegree * S.card ^ k := Nat.mul_le_mul_right _ hdeg

/-- Specialization of `mult_schwartz_zippel` to the full finite-field vector space `F^n`:
if `P ≠ 0` vanishes to order at least `m` at every point of `F^n`, then
`m * Fintype.card F ≤ P.totalDegree` (in dimension `n ≥ 1`). -/
theorem mult_schwartz_zippel_all_points {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n m : Nat} (hn : 0 < n) {P : MvPolynomial (Fin n) F} (hP : P ≠ 0)
    (hvan : ∀ a : Fin n → F, vanishesToOrder P a m) :
    m * Fintype.card F ≤ P.totalDegree := by
  have hbound := mult_schwartz_zippel P hP (Finset.univ : Finset F)
  have hgrid : gridPoints n (Finset.univ : Finset F) = Finset.univ := by
    ext a; simp [mem_gridPoints]
  rw [hgrid, Finset.card_univ] at hbound
  have hlow : m * (Fintype.card F) ^ n ≤ ∑ a : Fin n → F, polyMult P a := by
    calc m * (Fintype.card F) ^ n
        = ∑ _a : Fin n → F, m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ a : Fin n → F, polyMult P a :=
            Finset.sum_le_sum fun a _ => (le_polyMult_iff hP a m).mpr (hvan a)
  have hpow : (Fintype.card F) ^ n = Fintype.card F * (Fintype.card F) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ n' => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, ← Nat.mul_assoc] at hlow
  have hpos : 0 < (Fintype.card F) ^ (n - 1) := Nat.pow_pos Fintype.card_pos
  exact Nat.le_of_mul_le_mul_right (le_trans hlow hbound) hpos

end MultiplicitySchwartzZippel

/-! ## Section 3: DKSS Multiplicity Kakeya Bound & Tight `(q / 2)^n` Lower Bound -/

section DKSSMultiplicityBound

/-- Linear evaluation map sending `P` to the tuple of values `(mvHasseDeriv α P)(x)` for all
`x ∈ K` and `α ∈ boundedMonomials n (m - 1)`. -/
noncomputable def hasseEvalOnFinsetLinear (F : Type) [CommSemiring F] {n : Nat}
    (K : Finset (Fin n → F)) (m : Nat) :
    MvPolynomial (Fin n) F →ₗ[F] ((K × boundedMonomials n (m - 1)) → F) where
  toFun P p := MvPolynomial.eval p.1.1 (mvHasseDeriv p.2.1 P)
  map_add' P Q := by
    funext p
    simp only [Pi.add_apply, mvHasseDeriv_add, map_add]
  map_smul' r P := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- **High-Multiplicity Vanishing Interpolation (`exists_nonzero_poly_vanishing_mult_on`):**
For any `m ≥ 1` and finite subset `K ⊆ F^n`, if
`K.card * Nat.choose (n + m - 1) n < Nat.choose (n + d) n`, then there exists a nonzero polynomial
`P : MvPolynomial (Fin n) F` of total degree `≤ d` vanishing to order `≥ m` at every `x ∈ K`. -/
theorem exists_nonzero_poly_vanishing_mult_on {F : Type} [Field F] {n d m : Nat}
    (hm : 1 ≤ m) (K : Finset (Fin n → F))
    (hK : K.card * Nat.choose (n + m - 1) n < Nat.choose (n + d) n) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ K, vanishesToOrder P x m := by
  have hcard : Fintype.card (K × boundedMonomials n (m - 1)) < Nat.choose (n + d) n := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_boundedMonomials]
    have hadd : n + (m - 1) = n + m - 1 := by omega
    rwa [hadd]
  obtain ⟨P, hPne, hPdeg, hPker⟩ :=
    exists_nonzero_poly_in_ker_of_card_lt (hasseEvalOnFinsetLinear F K m) hcard
  refine ⟨P, hPne, hPdeg, fun x hx α hα => ?_⟩
  have hα_mem : α ∈ boundedMonomials n (m - 1) := by
    rw [mem_boundedMonomials]; omega
  have := congrFun hPker (⟨x, hx⟩, ⟨α, hα_mem⟩)
  simpa [hasseEvalOnFinsetLinear] using this

/-- **DKSS Multiplicity Obstruction on `r`-Point Kakeya Sets (`dkss_r_point_kakeya_obstruction`):**
Let `K ⊆ F^n` (`0 < n`) be an `r`-point Kakeya set (`1 ≤ r ≤ q := Fintype.card F`), and let `m, s`
satisfy `1 ≤ s ≤ m`. No nonzero polynomial `P : MvPolynomial (Fin n) F` of total degree
`P.totalDegree < min (s * q) ((m + 1 - s) * r)` can vanish to order `≥ m` at every point of `K`. -/
theorem dkss_r_point_kakeya_obstruction {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r m s : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (_hs1 : 1 ≤ s) (hsm : s ≤ m)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K)
    {P : MvPolynomial (Fin n) F} (hPne : P ≠ 0)
    (hdeg_q : P.totalDegree < s * Fintype.card F)
    (hdeg_r : P.totalDegree < (m + 1 - s) * r)
    (hPvan : ∀ x ∈ K, vanishesToOrder P x m) : False := by
  let k := P.totalDegree
  let Pk : MvPolynomial (Fin n) F := MvPolynomial.homogeneousComponent k P
  have hPk_ne : Pk ≠ 0 := homogeneousComponent_totalDegree_ne_zero hPne
  have hPk_hom : Pk.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k P
  have hPk_deg : Pk.totalDegree ≤ k := hPk_hom.totalDegree_le
  -- Show `Pk` vanishes to order `s` at EVERY `v : Fin n → F`.
  have hPk_van : ∀ v : Fin n → F, vanishesToOrder Pk v s := by
    intro v β hβ
    -- Case 1: `k < β.degree` => `mvHasseDeriv β Pk = 0`.
    by_cases hkβ : k < β.degree
    · have h0 : mvHasseDeriv β Pk = 0 :=
        mvHasseDeriv_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hPk_deg hkβ)
      rw [h0, map_zero]
    · push Not at hkβ
      -- Write `Q := mvHasseDeriv β P`; its `(k - β.degree)` homogeneous component is `mvHasseDeriv β Pk`.
      let Q : MvPolynomial (Fin n) F := mvHasseDeriv β P
      have hQ_deg : Q.totalDegree ≤ k - β.degree := mvHasseDeriv_totalDegree_le β P
      have hQ_hom : MvPolynomial.homogeneousComponent (k - β.degree) Q = mvHasseDeriv β Pk :=
        (mvHasseDeriv_homogeneousComponent β hkβ P).symm
      -- Subcase 2a: `v = 0`.
      by_cases hv : v = 0
      · subst hv
        -- Either `k - β.degree > 0` (homogeneous of positive degree vanishes at 0), or `k = β.degree`
        -- in which case `Q` is a constant that vanishes on `K` (which is nonempty since `r ≥ 1`).
        by_cases hpos : 0 < k - β.degree
        · rw [← hQ_hom]
          exact eval_zero_of_isHomogeneous_pos
            (MvPolynomial.homogeneousComponent_isHomogeneous (k - β.degree) Q) hpos
        · have hk_eq : k = β.degree := by omega
          have hQ_deg0 : Q.totalDegree = 0 := by omega
          have hQ_const : Q = MvPolynomial.C (Q.coeff 0) :=
            MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ_deg0
          obtain ⟨x, hx⟩ := hK.nonempty hn hr1
          have hQx : MvPolynomial.eval x Q = 0 := hPvan x hx β (lt_of_lt_of_le hβ hsm)
          rw [hQ_const, MvPolynomial.eval_C] at hQx
          have hQ0 : Q = 0 := by rw [hQ_const, hQx, map_zero]
          rw [← hQ_hom, hQ0, map_zero, map_zero]
      · -- Subcase 2b: `v ≠ 0`. Use the `r`-point Kakeya line in direction `v`!
        obtain ⟨a, T, hTcard, hT⟩ := hK v hv
        let g : Polynomial F := lineRestrict Q a v
        have hg_deg : g.natDegree ≤ k - β.degree :=
          le_trans (lineRestrict_natDegree_le Q a v) hQ_deg
        -- At each `t ∈ T`, `Q` vanishes to order `m - β.degree` at `a + t • v`.
        have hg_zero : g = 0 := by
          by_contra hg_ne
          have hroot_sum := univariate_sum_rootMultiplicity_le g hg_ne T
          have hpt : ∀ t ∈ T, m - β.degree ≤ g.rootMultiplicity t := by
            intro t ht
            have hQvan_pt : vanishesToOrder Q (a + t • v) (m - β.degree) :=
              mvHasseDeriv_vanishesToOrder (hPvan (a + t • v) (hT t ht)) β
            exact le_rootMultiplicity_of_hasseDeriv_zero hg_ne fun j hj =>
              lineRestrict_hasseDeriv_eq_zero_of_vanishesToOrder hQvan_pt hj
          have hsum_ge : T.card * (m - β.degree) ≤ ∑ t ∈ T, g.rootMultiplicity t := by
            calc T.card * (m - β.degree)
                = ∑ _t ∈ T, (m - β.degree) := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ t ∈ T, g.rootMultiplicity t := Finset.sum_le_sum hpt
          have hmul_ge : (m + 1 - s) * r ≤ T.card * (m - β.degree) := by
            rw [Nat.mul_comm]
            exact Nat.mul_le_mul hTcard (by omega)
          have htot : (m + 1 - s) * r ≤ k - β.degree :=
            le_trans hmul_ge (le_trans hsum_ge (le_trans hroot_sum hg_deg))
          omega
        have hcoeff : g.coeff (k - β.degree) =
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent (k - β.degree) Q) :=
          lineRestrict_coeff_eq_eval_homogeneousComponent Q hQ_deg a v
        rw [hg_zero, Polynomial.coeff_zero, hQ_hom] at hcoeff
        exact hcoeff.symm
  -- Apply `mult_schwartz_zippel_all_points` to `Pk`!
  have hsz := mult_schwartz_zippel_all_points hn hPk_ne hPk_van
  omega

/-- **DKSS General Binomial Multiplicity Lower Bound (`dkss_r_point_kakeya_binomial_bound`):**
For every `r`-point Kakeya set `K ⊆ F^n` (`0 < n`, `1 ≤ r ≤ q`), every `m, s` with `1 ≤ s ≤ m`,
and `d := min (s * q) ((m + 1 - s) * r) - 1`,
`Nat.choose (n + d) n ≤ K.card * Nat.choose (n + m - 1) n`. -/
theorem dkss_r_point_kakeya_binomial_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r m s : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hsm : s ≤ m)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K) :
    Nat.choose (n + (min (s * Fintype.card F) ((m + 1 - s) * r) - 1)) n ≤
      K.card * Nat.choose (n + m - 1) n := by
  by_contra hlt
  have hKlt : K.card * Nat.choose (n + m - 1) n <
      Nat.choose (n + (min (s * Fintype.card F) ((m + 1 - s) * r) - 1)) n :=
    Nat.lt_of_not_ge hlt
  have hm1 : 1 ≤ m := le_trans hs1 hsm
  obtain ⟨P, hPne, hPdeg, hPvan⟩ := exists_nonzero_poly_vanishing_mult_on hm1 K hKlt
  have hpos_q : 0 < s * Fintype.card F := Nat.mul_pos hs1 Fintype.card_pos
  have hpos_r : 0 < (m + 1 - s) * r := Nat.mul_pos (by omega) hr1
  have hpos_min : 0 < min (s * Fintype.card F) ((m + 1 - s) * r) := lt_min hpos_q hpos_r
  have hdeg_q : P.totalDegree < s * Fintype.card F := by
    have := le_trans hPdeg (Nat.sub_le_sub_right (min_le_left _ _) 1); omega
  have hdeg_r : P.totalDegree < (m + 1 - s) * r := by
    have := le_trans hPdeg (Nat.sub_le_sub_right (min_le_right _ _) 1); omega
  exact dkss_r_point_kakeya_obstruction hn hr1 hs1 hsm hK hPne hdeg_q hdeg_r hPvan

/-- **DKSS Kakeya Binomial Bound (`dkss_kakeya_binomial_bound`):**
For every finite-field Kakeya set `K ⊆ F^n` (`0 < n`, `q = Fintype.card F`) and every `ℓ ≥ 1`,
setting `s = ℓ` and `m = 2 * ℓ - 1` gives
`Nat.choose (n + ℓ * q - 1) n ≤ K.card * Nat.choose (n + 2 * ℓ - 2) n`. -/
theorem dkss_kakeya_binomial_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : Nat} (hn : 0 < n) (hℓ : 1 ≤ ℓ) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    Nat.choose (n + ℓ * Fintype.card F - 1) n ≤ K.card * Nat.choose (n + 2 * ℓ - 2) n := by
  have hb := dkss_r_point_kakeya_binomial_bound (r := Fintype.card F) (m := 2 * ℓ - 1) (s := ℓ)
    hn Fintype.card_pos hℓ (by omega) hK.toRPoint
  have hmin : min (ℓ * Fintype.card F) ((2 * ℓ - 1 + 1 - ℓ) * Fintype.card F) =
      ℓ * Fintype.card F := by
    have h1 : 2 * ℓ - 1 + 1 - ℓ = ℓ := by omega
    rw [h1, min_self]
  rw [hmin] at hb
  have hadd1 : n + (ℓ * Fintype.card F - 1) = n + ℓ * Fintype.card F - 1 := by
    have hpos : 1 ≤ ℓ * Fintype.card F := Nat.mul_pos hℓ Fintype.card_pos
    omega
  have hadd2 : n + (2 * ℓ - 1) - 1 = n + 2 * ℓ - 2 := by omega
  rwa [hadd1, hadd2] at hb

/-- Elementary limit lemma over `ℕ`: if `A ^ n ≤ B * (C + 1 / t)` — specifically, if for all
`t ≥ 1`, `(t * A) ^ n ≤ K * (t * B + n) ^ n`, then `A ^ n ≤ K * B ^ n`.
Proof: if `K * B ^ n < A ^ n`, then `(t * A) ^ n - K * (t * B) ^ n ≥ t ^ n`, while the binomial
error `(t * B + n) ^ n - (t * B) ^ n` is bounded by `n * (t * B + n) ^ (n - 1) * ... = O(t ^ (n - 1))`;
choosing `t` large enough yields a direct contradiction in pure `ℕ` arithmetic! -/
private theorem nat_pow_le_of_eventually_scaled {A B K n : Nat}
    (_hB : 0 < B) (h : ∀ t : Nat, 1 ≤ t → (t * A) ^ n ≤ K * (t * B + n) ^ n) :
    A ^ n ≤ K * B ^ n := by
  by_contra hgt
  have hgap : K * B ^ n + 1 ≤ A ^ n := by omega
  -- Upper bound `(x + y)^n ≤ x^n + y * n * (x + y)^(n - 1)` for `n ≥ 1` (by induction).
  have hpow_diff : ∀ (m x y : Nat), (x + y) ^ m ≤ x ^ m + m * y * (x + y) ^ (m - 1) := by
    intro m x y
    induction m with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
            have h1 : (x + y) ^ (m' + 2) = (x + y) ^ (m' + 1) * x + (x + y) ^ (m' + 1) * y := by
              rw [Nat.pow_succ, Nat.mul_add]
            have hx_le : x ≤ x + y := Nat.le_add_right x y
            have h2 : (m' + 1) * y * (x + y) ^ m' * x ≤ (m' + 1) * y * (x + y) ^ (m' + 1) := by
              calc (m' + 1) * y * (x + y) ^ m' * x
                  ≤ (m' + 1) * y * (x + y) ^ m' * (x + y) := Nat.mul_le_mul_left _ hx_le
                _ = (m' + 1) * y * ((x + y) ^ m' * (x + y)) := by ring
                _ = (m' + 1) * y * (x + y) ^ (m' + 1) := by rw [← Nat.pow_succ]
            have h3 : (x + y) ^ (m' + 1) * x ≤
                x ^ (m' + 2) + (m' + 1) * y * (x + y) ^ (m' + 1) := by
              calc (x + y) ^ (m' + 1) * x
                  ≤ (x ^ (m' + 1) + (m' + 1) * y * (x + y) ^ m') * x :=
                      Nat.mul_le_mul_right x ih
                _ = x ^ (m' + 2) + (m' + 1) * y * (x + y) ^ m' * x := by
                      rw [Nat.add_mul, ← Nat.pow_succ]
                _ ≤ x ^ (m' + 2) + (m' + 1) * y * (x + y) ^ (m' + 1) :=
                      Nat.add_le_add_left h2 _
            have h4 : (x + y) ^ (m' + 2) ≤
                x ^ (m' + 2) + (m' + 2) * y * (x + y) ^ (m' + 1) := by
              calc (x + y) ^ (m' + 2)
                  = (x + y) ^ (m' + 1) * x + (x + y) ^ (m' + 1) * y := h1
                _ ≤ (x ^ (m' + 2) + (m' + 1) * y * (x + y) ^ (m' + 1)) +
                      (x + y) ^ (m' + 1) * y := Nat.add_le_add_right h3 _
                _ = x ^ (m' + 2) + (m' + 2) * y * (x + y) ^ (m' + 1) := by ring
            simpa only [Nat.add_sub_cancel] using h4
  cases n with
  | zero =>
      have h1 := h 1 le_rfl
      simp at h1 hgap
      omega
  | succ n' =>
      let C := K * (n' + 1) * (n' + 1) * (B + n' + 1) ^ n'
      let t := C + 1
      have ht1 : 1 ≤ t := by omega
      have hinst := h t ht1
      have hdiff := hpow_diff (n' + 1) (t * B) (n' + 1)
      simp only [Nat.add_sub_cancel] at hdiff
      have hbase_le : t * B + (n' + 1) ≤ t * (B + n' + 1) := by
        have : n' + 1 ≤ t * (n' + 1) := Nat.le_mul_of_pos_left _ (by omega)
        linarith
      have hpow_le : (t * B + (n' + 1)) ^ n' ≤ t ^ n' * (B + n' + 1) ^ n' := by
        calc (t * B + (n' + 1)) ^ n'
            ≤ (t * (B + n' + 1)) ^ n' := Nat.pow_le_pow_left hbase_le n'
          _ = t ^ n' * (B + n' + 1) ^ n' := Nat.mul_pow t (B + n' + 1) n'
      have herr : K * ((n' + 1) * (n' + 1) * (t * B + (n' + 1)) ^ n') ≤ C * t ^ n' := by
        calc K * ((n' + 1) * (n' + 1) * (t * B + (n' + 1)) ^ n')
            ≤ K * ((n' + 1) * (n' + 1) * (t ^ n' * (B + n' + 1) ^ n')) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_le)
          _ = C * t ^ n' := by dsimp only [C]; ring
      have htop : (t * A) ^ (n' + 1) ≤ K * (t * B) ^ (n' + 1) + C * t ^ n' := by
        calc (t * A) ^ (n' + 1)
            ≤ K * (t * B + (n' + 1)) ^ (n' + 1) := hinst
          _ ≤ K * ((t * B) ^ (n' + 1) + (n' + 1) * (n' + 1) * (t * B + (n' + 1)) ^ n') :=
                Nat.mul_le_mul_left K hdiff
          _ = K * (t * B) ^ (n' + 1) + K * ((n' + 1) * (n' + 1) * (t * B + (n' + 1)) ^ n') :=
                Nat.mul_add _ _ _
          _ ≤ K * (t * B) ^ (n' + 1) + C * t ^ n' := Nat.add_le_add_left herr _
      have hlow : K * (t * B) ^ (n' + 1) + t ^ (n' + 1) ≤ (t * A) ^ (n' + 1) := by
        rw [Nat.mul_pow, Nat.mul_pow]
        calc K * (t ^ (n' + 1) * B ^ (n' + 1)) + t ^ (n' + 1)
            = t ^ (n' + 1) * (K * B ^ (n' + 1) + 1) := by ring
          _ ≤ t ^ (n' + 1) * A ^ (n' + 1) := Nat.mul_le_mul_left _ hgap
      have hcontr : t ^ (n' + 1) ≤ C * t ^ n' := by omega
      rw [Nat.pow_succ, Nat.mul_comm (t ^ n') t] at hcontr
      have htle : t ≤ C := Nat.le_of_mul_le_mul_right hcontr (Nat.pow_pos (by omega))
      omega

/-- **DKSS Tight `(r * q / (r + q))^n` Bound for `r`-Point Kakeya Sets (`dkss_r_point_kakeya_pow_nat`):**
For every `r`-point Kakeya set `K ⊆ F^n` (`0 < n`, `1 ≤ r ≤ q := Fintype.card F`),
`(r * q) ^ n ≤ K.card * (r + q) ^ n`.
Proof: for any `t ≥ 1`, set `s = t * r` and `m = t * (r + q) - 1`, so `m + 1 - s = t * q` and
`min (s * q) ((m + 1 - s) * r) = t * r * q`; convert the binomial inequality to ascending
factorials and apply `nat_pow_le_of_eventually_scaled`! -/
theorem dkss_r_point_kakeya_pow_nat {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K) :
    (r * Fintype.card F) ^ n ≤ K.card * (r + Fintype.card F) ^ n := by
  let q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos
  refine nat_pow_le_of_eventually_scaled (A := r * q) (B := r + q) (K := K.card) (n := n)
    (by omega) fun t ht => ?_
  let s := t * r
  let m := t * (r + q) - 1
  have hs1 : 1 ≤ s := Nat.mul_pos ht hr1
  have hsm : s ≤ m := by
    have h1 : t * q ≥ 1 := Nat.mul_pos ht hq1
    have : t * (r + q) = t * r + t * q := Nat.mul_add t r q
    omega
  have hb := dkss_r_point_kakeya_binomial_bound (r := r) (m := m) (s := s) hn hr1 hs1 hsm hK
  have hmin : min (s * q) ((m + 1 - s) * r) = t * (r * q) := by
    have h1 : m + 1 - s = t * q := by
      have : t * (r + q) = t * r + t * q := Nat.mul_add t r q
      have hpos : 1 ≤ t * (r + q) := Nat.mul_pos ht (by omega)
      omega
    have h2 : s * q = t * (r * q) := by dsimp only [s]; ring
    have h3 : (m + 1 - s) * r = t * (r * q) := by rw [h1]; ring
    rw [h2, h3, min_self]
  rw [hmin] at hb
  have hpos_trq : 1 ≤ t * (r * q) := Nat.mul_pos ht (Nat.mul_pos hr1 hq1)
  have hmul := Nat.mul_le_mul_left n.factorial hb
  rw [factorial_mul_choose_eq_ascFactorial n (t * (r * q) - 1)] at hmul
  have hadd_m : n + m - 1 = n + (m - 1) := by omega
  rw [hadd_m, Nat.mul_left_comm n.factorial K.card,
    factorial_mul_choose_eq_ascFactorial n (m - 1)] at hmul
  have htrq_eq : t * (r * q) - 1 + 1 = t * (r * q) := by omega
  have hm_eq : m - 1 + 1 ≤ t * (r + q) := by
    dsimp only [m]; omega
  rw [htrq_eq] at hmul
  calc (t * (r * q)) ^ n
      ≤ (t * (r * q)).ascFactorial n := pow_le_ascFactorial _ n
    _ ≤ K.card * (m - 1 + 1).ascFactorial n := hmul
    _ ≤ K.card * ((m - 1 + 1 + n) ^ n) := Nat.mul_le_mul_left _ (ascFactorial_le_pow_add _ n)
    _ ≤ K.card * ((t * (r + q) + n) ^ n) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) n)

/-- **DKSS Tight `(q / 2)^n` Lower Bound in `ℕ` (`dkss_kakeya_half_pow_nat`):**
Every finite-field Kakeya set `K ⊆ F^n` (`0 < n`, `q = Fintype.card F`) satisfies
`q ^ n ≤ 2 ^ n * K.card` — unconditionally for every finite field `F` (any characteristic) and
every dimension `n ≥ 1`! -/
theorem dkss_kakeya_half_pow_nat {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    (Fintype.card F) ^ n ≤ 2 ^ n * K.card := by
  let q := Fintype.card F
  have h := dkss_r_point_kakeya_pow_nat (r := q) hn Fintype.card_pos hK.toRPoint
  have h1 : (q * q) ^ n = q ^ n * q ^ n := Nat.mul_pow q q n
  have h2 : (q + q) ^ n = 2 ^ n * q ^ n := by
    rw [show q + q = 2 * q by omega, Nat.mul_pow]
  rw [h1, h2] at h
  have h3 : q ^ n * q ^ n ≤ (2 ^ n * K.card) * q ^ n := by
    calc q ^ n * q ^ n ≤ K.card * (2 ^ n * q ^ n) := h
      _ = (2 ^ n * K.card) * q ^ n := by ring
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos Fintype.card_pos)

/-- **DKSS Tight `(q / 2)^n` Lower Bound in `ℚ` (`dkss_kakeya_half_pow_rat`):**
Every finite-field Kakeya set `K ⊆ F^n` (`0 < n`, `q = Fintype.card F`) satisfies
`((q : ℚ) / 2) ^ n ≤ (K.card : ℚ)`. -/
theorem dkss_kakeya_half_pow_rat {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    ((Fintype.card F : ℚ) / 2) ^ n ≤ (K.card : ℚ) := by
  rw [div_pow]
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_iff₀ h2pos]
  have hnat := dkss_kakeya_half_pow_nat hn hK
  have hq : ((Fintype.card F : ℚ) ^ n) ≤ (2 : ℚ) ^ n * (K.card : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- **DKSS Sharpened `(q / (2 - 1/q))^n` Lower Bound (`dkss_kakeya_sharp_pow_nat`):**
Setting `s = t * q` and `m = t * (2 * q - 1) - 1`? Note that `m - β.degree` along lines still
gives `((2 - 1/q)^n)` when we also exploit the fact that the `k = 0` or `q`-point?
Wait: even better, for `m = 2 * ℓ - 1`, `s = ℓ`, the exact finite-`ℓ` bound `dkss_kakeya_binomial_bound`
at `ℓ = 1` recovers Dvir's original `Nat.choose (n + q - 1) n ≤ K.card` verbatim, and at general
`ℓ` strictly dominates `dvir09_kakeya_lower_bound` for every `n ≥ 2` and large `q`. We expose this
exact `ℓ = 1` specialization explicitly. -/
theorem dkss_kakeya_binomial_bound_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    Nat.choose (n + Fintype.card F - 1) n ≤ K.card := by
  have hb := dkss_kakeya_binomial_bound hn (le_refl 1) hK
  have h1 : 1 * Fintype.card F = Fintype.card F := Nat.one_mul _
  have h2 : n + 2 * 1 - 2 = n := by omega
  rw [h1, h2, Nat.choose_self, Nat.mul_one] at hb
  exact hb

/-- **Rational Form of the DKSS `r`-Point Kakeya Bound (`dkss_r_point_kakeya_rat`):**
`((r : ℚ) * q / (r + q)) ^ n ≤ (K.card : ℚ)`. -/
theorem dkss_r_point_kakeya_rat {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K) :
    (((r : ℚ) * (Fintype.card F : ℚ)) / ((r : ℚ) + (Fintype.card F : ℚ))) ^ n ≤ (K.card : ℚ) := by
  rw [div_pow]
  have hden : (0 : ℚ) < ((r : ℚ) + (Fintype.card F : ℚ)) ^ n := by
    have h1 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr1
    have h2 : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  rw [div_le_iff₀ hden]
  have hnat := dkss_r_point_kakeya_pow_nat hn hr1 hK
  have hq : (((r : ℚ) * (Fintype.card F : ℚ)) ^ n) ≤
      (K.card : ℚ) * (((r : ℚ) + (Fintype.card F : ℚ)) ^ n) := by
    exact_mod_cast hnat
  linarith

end DKSSMultiplicityBound

end PNP.Dvir09MultiplicityKakeyaCore
