/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.ZMod.Basic
import PNP.MonicShiftAndMultiplicityElimCore
import PNP.KaltofenVPFactorClosureTheorem
import PNP.StrassenHomogenizationCore
import PNP.SchwartzZippelAndPITCore
import PNP.Jan10StandardABPAndValiantEigenCore

/-!
# Jansen `§4` Discrete Newton Circuit Root Extraction, Kaltofen–Singer `y`-Jets, & `VP` Root Closure

This module formalizes Section 4 (`Theorem 2`, `Theorem 4`, `Lemma 13`, and `Corollary 3`) of
Maurice Jansen (*"Extracting Roots of Arithmetic Circuits by Adapting Numerical Methods"*,
*ECCC* TR10-118 Rev. 2, `https://eccc.weizmann.ac.il/report/2010/118/`) over characteristic-zero
fields `[Field F] [CharZero F] [DecidableEq F]`:

1. **Maximal-Ideal Powers `⟨X_0, ..., X_{n-1}⟩^d` & Coordinate-Power Refutation (`Section 1`):**
   - Defines `maxIdealPow F n d := (Ideal.span (Set.range MvPolynomial.X)) ^ d` and proves the exact
     characterization `mem_maxIdealPow_iff_homogComp_zero`: `f ∈ maxIdealPow F n d` if and only if
     `∀ j < d, homogComp j f = 0`.
   - Proves `jan10_coord_power_ideal_refutation`: at `n = 2`, `X_0^2 * X_1 ∈ maxIdealPow F 2 3`
     while `X_0^2 * X_1 ∉ Ideal.span {X_0^3, X_1^3}`, refuting the naive coordinate-power ideal.

2. **Full Binomial Taylor Expansion, `Lemma 13` Discrete Newton Step, & Doubling (`Section 2`):**
   - Proves the exact full binomial Taylor expansion `jan10_full_binomial_taylor_expansion` and the
     quadratic remainder `jan10_taylor_mod_maxIdealPow` modulo `maxIdealPow F n (2 * k + 2)`.
   - Proves `jan10_lem13_discrete_newton_step`: for `F_y.eval p = 0` with `ξ₀ := (∂_y F_y)(p)(0) ≠ 0`,
     for every `k : Nat`,
     `homogComp (k + 1) p = - C ξ₀⁻¹ * homogComp (k + 1) (F_y.eval (truncLe k p))`.
   - Proves `jan10_quadratic_newton_doubling`: the linear Taylor residual at `truncLe k p` vanishes
     modulo `maxIdealPow F n (2 * k + 2)` at `truncLe (2 * k + 1) p`.

3. **Abstract `M(d)` Multiplication Gadget, Kaltofen–Singer `Theorem 4`, & Multiplicity Reduction
   (`Section 3`):**
   - Defines `UnivarMulGadget F d` parameterizing truncated polynomial multiplication in `M(d)` gates
     inside `AlgBuilder`, with unconditional schoolbook instantiation `schoolbookMulGadget F d`
     (`gateBound = 2 * (d + 1)^2`).
   - Compiles `∂_y^k C(y, X)` via `jan10DerivYCircuit` (`jan10_thm4_kaltofen_singer_y_deriv`) in
     `≤ C.numGates * (G.gateBound + k + 2) + n + 8` gates — completely independent of
     `C.formalDegree`!
   - Proves characteristic-zero multiplicity reduction and vector-shift non-vanishing
     (`jan10_multiplicity_reduction_and_shift`) plus the positive-characteristic Frobenius breakdown
     and multiplicity-2 simple-derivative failure witness (`jan10_pos_char_breakdown_witness`).

4. **`Theorem 2` Discrete Newton Circuit Root Compiler & `VP`/`VP_nb` Closure (`Section 4`):**
   - Compiles `p` from ANY circuit `C_f : AlgCircuit F (n + 1)` via `jan10_thm2_discrete_newton_circuit_root`
     in size `O(M(m) * M(deg p) * deg(p) * (C_f.numGates + n))` and `formalDegree ≤ p.totalDegree`,
     with unconditional schoolbook corollary `jan10_thm2_schoolbook`.
   - Proves both `jan10_cor3_algPolySize_root_in_vp` (polynomially bounded degree & multiplicity roots
     of `InAlgPolySize` circuits land in `InVP`) and `jan10_cor3_vp_closed_under_roots` (automatic
     closure of `InVP F` under arbitrary-multiplicity polynomial roots with zero external degree or
     multiplicity bounds).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Jan10DiscreteNewtonCircuitRootCore

open scoped BigOperators Polynomial
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AlgebraicNisanWigdersonHSG
open PNP.MonicShiftAndMultiplicityElimCore
open PNP.KaltofenVPFactorClosureTheorem
open PNP.StrassenHomogenizationCore

/-! ## Section 1: Maximal-Ideal Powers `⟨X_0, ..., X_{n-1}⟩^d` & Coordinate-Power Refutation -/

section MaximalIdealPowers

private theorem homogComp_coeff {R : Type} [CommRing R] {n : Nat} (k : Nat)
    (p : MvPolynomial (Fin n) R) (m : Fin n →₀ Nat) :
    (homogComp k p).coeff m = if m.sum (fun _ e => e) = k then p.coeff m else 0 :=
  MvPolynomial.coeff_homogeneousComponent k p m

private theorem coeff_zero_eq_eval_zero {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    p.coeff 0 = MvPolynomial.eval 0 p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add u v ihu ihv => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, ihu, ihv]
  | mul_X u i ih =>
      simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero]
      rw [MvPolynomial.coeff_mul_X']
      simp [show ¬ (Finsupp.single i (1 : Nat) ≤ 0) from fun h => by
        have := h i; simp at this]

/-- The `d`-th power `⟨X_0, ..., X_{n-1}⟩^d` of the homogeneous maximal ideal in `F[X_0..X_{n-1}]`. -/
noncomputable def maxIdealPow (F : Type) [CommRing F] (n d : Nat) :
    Ideal (MvPolynomial (Fin n) F) :=
  (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F))) ^ d

private noncomputable def homogGeIdeal (F : Type) [CommRing F] (n d : Nat) :
    Ideal (MvPolynomial (Fin n) F) where
  carrier := {f | ∀ j < d, homogComp j f = 0}
  zero_mem' j _ := homogComp_zero j
  add_mem' ha hb j hj := by rw [homogComp_add, ha j hj, hb j hj, add_zero]
  smul_mem' c f hf j hj := by
    change homogComp j (c * f) = 0
    rw [homogComp_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < j + 1 := Finset.mem_range.mp hi
    rw [hf (j - i) (by omega), mul_zero]

private theorem homogGeIdeal_mul_le (F : Type) [CommRing F] (n d₁ d₂ : Nat) :
    homogGeIdeal F n d₁ * homogGeIdeal F n d₂ ≤ homogGeIdeal F n (d₁ + d₂) := by
  rw [Ideal.mul_le]
  intro a ha b hb j hj
  rw [homogComp_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < j + 1 := Finset.mem_range.mp hi
  by_cases h1 : i < d₁
  · rw [ha i h1, zero_mul]
  · rw [hb (j - i) (by omega), mul_zero]

private theorem maxIdealPow_le_homogGeIdeal (F : Type) [CommRing F] (n : Nat) :
    ∀ d : Nat, maxIdealPow F n d ≤ homogGeIdeal F n d
  | 0 => by intro f _ j hj; omega
  | d + 1 => by
      have h1 : Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)) ≤
          homogGeIdeal F n 1 := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩ j hj
        have hj0 : j = 0 := by omega
        subst hj0; change homogComp 0 (MvPolynomial.X i) = 0
        rw [homogComp_X]; simp
      dsimp only [maxIdealPow] at *
      rw [pow_succ]
      exact le_trans (Ideal.mul_mono (maxIdealPow_le_homogGeIdeal F n d) h1)
        (homogGeIdeal_mul_le F n d 1)

/-- Every monomial `c * X^m` of degree `≥ d` belongs to `maxIdealPow F n d`. -/
theorem monomial_mem_maxIdealPow {F : Type} [CommRing F] {n d : Nat}
    (m : Fin n →₀ Nat) (c : F) (h : d ≤ m.sum fun _ e => e) :
    MvPolynomial.monomial m c ∈ maxIdealPow F n d := by
  let I : Ideal (MvPolynomial (Fin n) F) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F))
  have hprod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ m i) ∈
        I ^ (∑ i ∈ S, m i) := by
    intro S; induction S using Finset.cons_induction with
    | empty => simp [pow_zero]
    | cons a S ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, pow_add]
        have hXa : (MvPolynomial.X a : MvPolynomial (Fin n) F) ^ m a ∈ I ^ m a :=
          Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a :
            MvPolynomial.X a ∈ Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F))) (m a)
        exact Ideal.mul_mem_mul hXa ih
  have huniv := hprod Finset.univ
  rw [← Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] at huniv
  have hmono : MvPolynomial.monomial m c =
      MvPolynomial.C c * ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ m i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmono]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right h huniv)

/-- **Exact Homogeneous Characterization of `maxIdealPow` (`mem_maxIdealPow_iff_homogComp_zero`):**
`f ∈ ⟨X_0, ..., X_{n-1}⟩^d` if and only if every homogeneous component of degree `< d` vanishes. -/
theorem mem_maxIdealPow_iff_homogComp_zero {F : Type} [CommRing F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} :
    f ∈ maxIdealPow F n d ↔ ∀ j < d, homogComp j f = 0 := by
  constructor
  · intro hf; exact maxIdealPow_le_homogGeIdeal F n d hf
  · intro hzero
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : d ≤ m.sum fun _ e => e := by
      by_contra hlt
      have hj := hzero (m.sum fun _ e => e) (by omega)
      have hc := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff m) hj
      rw [homogComp_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      simp only [↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    exact monomial_mem_maxIdealPow m (f.coeff m) hdeg

/-- Difference `g - h` lies in `maxIdealPow F n d` iff `g` and `h` agree on all degrees `< d`. -/
theorem sub_mem_maxIdealPow_iff {F : Type} [CommRing F] {n d : Nat}
    {g h : MvPolynomial (Fin n) F} :
    g - h ∈ maxIdealPow F n d ↔ ∀ j < d, homogComp j g = homogComp j h := by
  rw [mem_maxIdealPow_iff_homogComp_zero]
  constructor
  · intro H j hj; have := H j hj; rw [homogComp_sub] at this; exact sub_eq_zero.mp this
  · intro H j hj; rw [homogComp_sub, H j hj, sub_self]

/-- **Coordinate-Power Ideal Refutation (`jan10_coord_power_ideal_refutation`):**
Over any field `F`, `X_0^2 * X_1` lies in `⟨X_0, X_1⟩^3` yet does NOT lie in the strictly smaller
coordinate-power ideal `⟨X_0^3, X_1^3⟩`, confirming that Jansen's `Lemma 13` requires the full
homogeneous maximal-ideal power `maxIdealPow F n (k + 2)`. -/
theorem jan10_coord_power_ideal_refutation (F : Type) [Field F] :
    let m₀ : MvPolynomial (Fin 2) F := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1
    m₀ ∈ maxIdealPow F 2 3 ∧
    m₀ ∉ Ideal.span ({MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 3} :
      Set (MvPolynomial (Fin 2) F)) := by
  intro m₀
  have hm₀_eq : m₀ = MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (1 : F) := by
    dsimp only [m₀]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp [pow_one]
  refine ⟨?_, ?_⟩
  · rw [hm₀_eq]
    refine monomial_mem_maxIdealPow _ 1 ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; simp
  · intro hmem
    rw [Ideal.mem_span_pair] at hmem
    rcases hmem with ⟨a, b, hab⟩
    let μ : Fin 2 →₀ Nat := Finsupp.single 0 2 + Finsupp.single 1 1
    have hμ0 : μ 0 = 2 := by simp [μ]
    have hμ1 : μ 1 = 1 := by simp [μ]
    have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff μ) hab
    have hXpow : ∀ (i : Fin 2) (k : Nat),
        (MvPolynomial.X i : MvPolynomial (Fin 2) F) ^ k =
          MvPolynomial.monomial (Finsupp.single i k) (1 : F) := fun i k => by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      fin_cases i <;> simp
    have ha0 : (a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) ^ 3).coeff μ = 0 := by
      rw [hXpow 0 3, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun xy hxy => ?_
      have hadd := Finset.mem_antidiagonal.mp hxy
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h2
      · exfalso
        have h0 := congrArg (fun f : Fin 2 →₀ Nat => f 0) hadd
        simp only [Finsupp.add_apply, ← h2, Finsupp.single_eq_same, hμ0] at h0; omega
      · rw [mul_zero]
    have hb0 : (b * (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ^ 3).coeff μ = 0 := by
      rw [hXpow 1 3, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun xy hxy => ?_
      have hadd := Finset.mem_antidiagonal.mp hxy
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h2
      · exfalso
        have h1 := congrArg (fun f : Fin 2 →₀ Nat => f 1) hadd
        simp only [Finsupp.add_apply, ← h2, Finsupp.single_eq_same, hμ1] at h1; omega
      · rw [mul_zero]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha0, hb0, add_zero, hm₀_eq,
      MvPolynomial.coeff_monomial] at hc
    dsimp only [μ] at hc; simp only [↓reduceIte] at hc
    exact zero_ne_one hc

end MaximalIdealPowers

/-! ## Section 2: Full Binomial Taylor Expansion, `Lemma 13`, & Quadratic Doubling -/

section DiscreteNewtonAlgebra

/-- Truncation `p_{≤ k} = ∑_{j=0}^k homogComp j p` of a multivariate polynomial. -/
noncomputable def truncLe {R : Type} [CommRing R] {n : Nat}
    (k : Nat) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ j ∈ Finset.range (k + 1), homogComp j p

/-- Homogeneous components of `truncLe k p` match `p` for `j ≤ k` and vanish for `j > k`. -/
theorem homogComp_truncLe {R : Type} [CommRing R] {n : Nat}
    (k j : Nat) (p : MvPolynomial (Fin n) R) :
    homogComp j (truncLe k p) = if j ≤ k then homogComp j p else 0 := by
  dsimp only [truncLe]
  have hsum : homogComp j (∑ i ∈ Finset.range (k + 1), homogComp i p) =
      ∑ i ∈ Finset.range (k + 1), homogComp j (homogComp i p) := by
    dsimp [homogComp]; exact map_sum _ _ _
  rw [hsum]
  have hdiag : ∀ i : Nat, homogComp j (homogComp i p) = if i = j then homogComp j p else 0 := fun i => by
    apply MvPolynomial.ext; intro m
    rw [homogComp_coeff]
    split_ifs with h1 h2 h3
    · subst h2; simp only [homogComp_coeff, h1, ↓reduceIte]
    · simp only [homogComp_coeff, show m.sum (fun _ e => e) ≠ i by omega, ↓reduceIte,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · subst h3; simp only [homogComp_coeff, h1, ↓reduceIte]
    · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  simp_rw [hdiag]
  by_cases hj : j ≤ k
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [show i ≠ j by omega]

/-- `p - truncLe k p` lies in `maxIdealPow F n (k + 1)`. -/
theorem sub_truncLe_mem_maxIdealPow {F : Type} [CommRing F] {n : Nat}
    (k : Nat) (p : MvPolynomial (Fin n) F) :
    p - truncLe k p ∈ maxIdealPow F n (k + 1) := by
  rw [sub_mem_maxIdealPow_iff]; intro j hj
  simp only [homogComp_truncLe, show j ≤ k by omega, ↓reduceIte]

/-- `truncLe (k + 1) p = truncLe k p + homogComp (k + 1) p`. -/
theorem truncLe_succ {R : Type} [CommRing R] {n : Nat}
    (k : Nat) (p : MvPolynomial (Fin n) R) :
    truncLe (k + 1) p = truncLe k p + homogComp (k + 1) p := by
  dsimp only [truncLe]; rw [Finset.sum_range_succ]

/-- **Full Binomial Taylor Expansion (`jan10_full_binomial_taylor_expansion`):**
Over any commutative ring `A`, for any `F_y : Polynomial A` and `a δ : A`,
`F_y.eval (a + δ)` expands identically as the full binomial sum over `0 ≤ j ≤ F_y.natDegree`,
whose `j = 0` term is `F_y.eval a`, `j = 1` term is `F_y.derivative.eval a * δ`, and `j ≥ 2`
terms factor out `δ^2`. -/
theorem jan10_full_binomial_taylor_expansion {A : Type} [CommRing A]
    (F_y : Polynomial A) (a δ : A) :
    F_y.eval (a + δ) =
      ∑ j ∈ Finset.range (F_y.natDegree + 1),
        (∑ m ∈ Finset.range (F_y.natDegree + 1),
          F_y.coeff m * ((m.choose j : A) * a ^ (m - j))) * δ ^ j ∧
    ∃ R : A, F_y.eval (a + δ) = F_y.eval a + F_y.derivative.eval a * δ + δ ^ 2 * R := by
  let D := F_y.natDegree
  have hbin : F_y.eval (a + δ) =
      ∑ j ∈ Finset.range (D + 1),
        (∑ m ∈ Finset.range (D + 1), F_y.coeff m * ((m.choose j : A) * a ^ (m - j))) * δ ^ j := by
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_self D)]
    have hexp : ∀ m ∈ Finset.range (D + 1),
        F_y.coeff m * (a + δ) ^ m =
          ∑ j ∈ Finset.range (D + 1), F_y.coeff m * ((m.choose j : A) * a ^ (m - j)) * δ ^ j := by
      intro m hm
      have hmD : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [add_comm a δ, add_pow, Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmD))]
      · refine Finset.sum_congr rfl fun j _ => by ring
      · intro j _ hnot
        have hgt : m < j := by simp only [Finset.mem_range] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  refine ⟨hbin, ?_⟩
  have hterm0 : (∑ m ∈ Finset.range (D + 1), F_y.coeff m * ((m.choose 0 : A) * a ^ (m - 0))) =
      F_y.eval a := by
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_self D)]
    refine Finset.sum_congr rfl fun m _ => by simp
  have hterm1 : (∑ m ∈ Finset.range (D + 1), F_y.coeff m * ((m.choose 1 : A) * a ^ (m - 1))) =
      F_y.derivative.eval a := by
    rw [Polynomial.eval_eq_sum_range' (n := D + 1)
      (Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_derivative_le F_y) (Nat.sub_le D 1)))]
    have hD1 : ∑ m ∈ Finset.range (D + 1), F_y.coeff m * ((m.choose 1 : A) * a ^ (m - 1)) =
        ∑ m ∈ Finset.range D, F_y.coeff (m + 1) * (((m + 1 : Nat) : A) * a ^ m) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ => by
        simp only [Nat.choose_one_right, Nat.add_sub_cancel]
    rw [hD1, Finset.sum_range_succ]
    have htop : F_y.derivative.coeff D = 0 := by
      rw [Polynomial.coeff_derivative,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self D), zero_mul]
    rw [htop, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ => by
      rw [Polynomial.coeff_derivative]; simp only [Nat.cast_add, Nat.cast_one]; ring
  cases hD : D with
  | zero =>
      refine ⟨0, ?_⟩
      rw [hbin, hD, Finset.sum_range_one, pow_zero, mul_one, mul_zero, add_zero]
      have h0 : F_y.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hD, Polynomial.derivative_C]
      rw [h0, Polynomial.eval_zero, zero_mul, add_zero]
      have := hterm0; simp only [hD, Finset.sum_range_one] at this; exact this
  | succ D' =>
      let c : Nat → A := fun j =>
        ∑ m ∈ Finset.range (D + 1), F_y.coeff m * ((m.choose j : A) * a ^ (m - j))
      refine ⟨∑ j ∈ Finset.range D', c (j + 2) * δ ^ j, ?_⟩
      rw [hbin]
      have hsplit : ∑ j ∈ Finset.range (D + 1), c j * δ ^ j =
          c 0 + c 1 * δ + δ ^ 2 * ∑ j ∈ Finset.range D', c (j + 2) * δ ^ j := by
        rw [hD, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, mul_one, pow_one,
          Finset.mul_sum]
        have hrest : ∑ x ∈ Finset.range D', c (x + 1 + 1) * δ ^ (x + 1 + 1) =
            ∑ x ∈ Finset.range D', δ ^ 2 * (c (x + 2) * δ ^ x) :=
          Finset.sum_congr rfl fun x _ => by
            rw [show x + 1 + 1 = x + 2 by omega, pow_add]; ring
        rw [hrest]; ring
      rw [hsplit]; dsimp only [c]; rw [hterm0, hterm1]

/-- **Quadratic Taylor Remainder Modulo `maxIdealPow` (`jan10_taylor_mod_maxIdealPow`):**
If `δ ∈ maxIdealPow F n (k + 1)`, then
`F_y.eval (a + δ) - (F_y.eval a + F_y.derivative.eval a * δ) ∈ maxIdealPow F n (2 * k + 2)`. -/
theorem jan10_taylor_mod_maxIdealPow {F : Type} [CommRing F] {n k : Nat}
    (F_y : Polynomial (MvPolynomial (Fin n) F)) (a δ : MvPolynomial (Fin n) F)
    (hδ : δ ∈ maxIdealPow F n (k + 1)) :
    F_y.eval (a + δ) - (F_y.eval a + F_y.derivative.eval a * δ) ∈
      maxIdealPow F n (2 * k + 2) := by
  obtain ⟨R, hT⟩ := (jan10_full_binomial_taylor_expansion F_y a δ).2
  have hsub : F_y.eval (a + δ) - (F_y.eval a + F_y.derivative.eval a * δ) = δ ^ 2 * R := by
    rw [hT]; ring
  rw [hsub]
  have hsq : δ ^ 2 ∈ maxIdealPow F n (2 * k + 2) := by
    rw [sq, show 2 * k + 2 = (k + 1) + (k + 1) by omega]
    dsimp only [maxIdealPow] at hδ ⊢
    rw [pow_add]; exact Ideal.mul_mem_mul hδ hδ
  exact Ideal.mul_mem_right R _ hsq

/-- **`Lemma 13` Discrete Newton Homogeneous Step (`jan10_lem13_discrete_newton_step`):**
If `F_y.eval p = 0` and `ξ₀ := (F_y.derivative.eval p)(0) ≠ 0`, then for every `k : Nat`:
1. `F_y.eval (truncLe k p) + homogComp (k + 1) p * F_y.derivative.eval (truncLe k p) ∈ maxIdealPow F n (k + 2)`;
2. `homogComp (k + 1) p = - C ξ₀⁻¹ * homogComp (k + 1) (F_y.eval (truncLe k p))`;
3. `truncLe (k + 1) p = truncLe k p - C ξ₀⁻¹ * homogComp (k + 1) (F_y.eval (truncLe k p))`. -/
theorem jan10_lem13_discrete_newton_step {F : Type} [Field F] {n : Nat}
    (F_y : Polynomial (MvPolynomial (Fin n) F)) (p : MvPolynomial (Fin n) F)
    (hroot : F_y.eval p = 0)
    (hξ₀ : MvPolynomial.eval 0 (F_y.derivative.eval p) ≠ 0) (k : Nat) :
    let ξ₀ := MvPolynomial.eval 0 (F_y.derivative.eval p)
    F_y.eval (truncLe k p) + homogComp (k + 1) p * F_y.derivative.eval (truncLe k p) ∈
      maxIdealPow F n (k + 2) ∧
    homogComp (k + 1) p =
      - MvPolynomial.C ξ₀⁻¹ * homogComp (k + 1) (F_y.eval (truncLe k p)) ∧
    truncLe (k + 1) p =
      truncLe k p - MvPolynomial.C ξ₀⁻¹ * homogComp (k + 1) (F_y.eval (truncLe k p)) := by
  intro ξ₀
  let a := truncLe k p
  let δ := p - a
  have hδ : δ ∈ maxIdealPow F n (k + 1) := sub_truncLe_mem_maxIdealPow k p
  have hT := jan10_taylor_mod_maxIdealPow F_y a δ hδ
  have hpa : a + δ = p := by dsimp only [δ]; ring
  rw [hpa, hroot, zero_sub] at hT
  have hT1 : F_y.eval a + F_y.derivative.eval a * δ ∈ maxIdealPow F n (k + 2) := by
    have hneg := Submodule.neg_mem _ hT
    rw [neg_neg] at hneg
    exact Ideal.pow_le_pow_right (by omega : k + 2 ≤ 2 * k + 2) hneg
  have hδ_tail : δ - homogComp (k + 1) p ∈ maxIdealPow F n (k + 2) := by
    rw [mem_maxIdealPow_iff_homogComp_zero]; intro j hj
    rw [homogComp_sub, homogComp_sub, homogComp_truncLe]
    have hhh : homogComp j (homogComp (k + 1) p) = if k + 1 = j then homogComp j p else 0 := by
      apply MvPolynomial.ext; intro m
      rw [homogComp_coeff]
      split_ifs with h1 h2 h3
      · subst h2; simp only [homogComp_coeff, h1, ↓reduceIte]
      · simp only [homogComp_coeff, show m.sum (fun _ e => e) ≠ k + 1 by omega, ↓reduceIte,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · subst h3; simp only [homogComp_coeff, h1, ↓reduceIte]
      · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [hhh]
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte, show k + 1 ≠ j by omega, sub_self, sub_zero]
    · have hj1 : j = k + 1 := by omega
      subst hj1; simp only [show ¬ (k + 1 ≤ k) by omega, ↓reduceIte, sub_zero, sub_self]
  have hstep1 : F_y.eval a + homogComp (k + 1) p * F_y.derivative.eval a ∈ maxIdealPow F n (k + 2) := by
    have hdiff : (F_y.eval a + F_y.derivative.eval a * δ) -
        (F_y.eval a + homogComp (k + 1) p * F_y.derivative.eval a) =
        F_y.derivative.eval a * (δ - homogComp (k + 1) p) := by ring
    have hmul : F_y.derivative.eval a * (δ - homogComp (k + 1) p) ∈ maxIdealPow F n (k + 2) :=
      Ideal.mul_mem_left _ _ hδ_tail
    have hres := Ideal.sub_mem _ hT1 hmul
    rw [show (F_y.eval a + F_y.derivative.eval a * δ) -
        F_y.derivative.eval a * (δ - homogComp (k + 1) p) =
        F_y.eval a + homogComp (k + 1) p * F_y.derivative.eval a by ring] at hres
    exact hres
  have hda0 : homogComp 0 (F_y.derivative.eval a) = MvPolynomial.C ξ₀ := by
    rw [homogComp_zero_eq_C_coeff_zero]
    have hda_eq : MvPolynomial.eval 0 (F_y.derivative.eval a) = ξ₀ := by
      have ha0 : MvPolynomial.eval 0 a = MvPolynomial.eval 0 p := by
        have h0 := (mem_maxIdealPow_iff_homogComp_zero.mp hδ) 0 (by omega)
        rw [homogComp_sub, homogComp_zero_eq_C_coeff_zero, homogComp_zero_eq_C_coeff_zero] at h0
        have hc := congrArg (fun u : MvPolynomial (Fin n) F => u.coeff 0) h0
        simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C, ↓reduceIte,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sub_eq_zero] at hc
        rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hc]
      have hev_eq : ∀ Q : Polynomial (MvPolynomial (Fin n) F),
          MvPolynomial.eval 0 (Q.eval a) = MvPolynomial.eval 0 (Q.eval p) := fun Q => by
        induction Q using Polynomial.induction_on with
        | C c => simp
        | add u v ihu ihv => simp only [Polynomial.eval_add, map_add, ihu, ihv]
        | monomial m c =>
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, map_mul, map_pow, ha0]
      exact hev_eq F_y.derivative
    rw [coeff_zero_eq_eval_zero, hda_eq]
  have hcomp : homogComp (k + 1) (F_y.eval a) + MvPolynomial.C ξ₀ * homogComp (k + 1) p = 0 := by
    have hz := (mem_maxIdealPow_iff_homogComp_zero.mp hstep1) (k + 1) (by omega)
    rw [homogComp_add, homogComp_mul, Finset.sum_eq_single (k + 1)] at hz
    · rw [Nat.sub_self, hda0, mul_comm] at hz
      have hself : homogComp (k + 1) (homogComp (k + 1) p) = homogComp (k + 1) p := by
        apply MvPolynomial.ext; intro m; rw [homogComp_coeff, homogComp_coeff]; split_ifs <;> rfl
      rw [hself] at hz; exact hz
    · intro i hi hne
      have hi' : i < k + 2 := Finset.mem_range.mp hi
      have hz0 : homogComp i (homogComp (k + 1) p) = 0 := by
        apply MvPolynomial.ext; intro m
        rw [homogComp_coeff, homogComp_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      rw [hz0, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hstep2 : homogComp (k + 1) p = - MvPolynomial.C ξ₀⁻¹ * homogComp (k + 1) (F_y.eval a) := by
    have hmul := congrArg (fun u => MvPolynomial.C ξ₀⁻¹ * u) hcomp
    rw [mul_zero, mul_add, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hξ₀, map_one, one_mul] at hmul
    linear_combination hmul
  refine ⟨hstep1, hstep2, ?_⟩
  rw [truncLe_succ, hstep2]; ring

/-- **Quadratic Newton Doubling Identity (`jan10_quadratic_newton_doubling`):**
Under `F_y.eval p = 0`, for every `k : Nat`, the linear Taylor approximation at `truncLe k p`
agrees with `0` modulo `maxIdealPow F n (2 * k + 2)` when evaluated at `truncLe (2 * k + 1) p`. -/
theorem jan10_quadratic_newton_doubling {F : Type} [CommRing F] {n : Nat}
    (F_y : Polynomial (MvPolynomial (Fin n) F)) (p : MvPolynomial (Fin n) F)
    (hroot : F_y.eval p = 0) (k : Nat) :
    F_y.eval (truncLe k p) +
        (truncLe (2 * k + 1) p - truncLe k p) * F_y.derivative.eval (truncLe k p) ∈
      maxIdealPow F n (2 * k + 2) := by
  let a := truncLe k p
  let δ := p - a
  have hT := jan10_taylor_mod_maxIdealPow F_y a δ (sub_truncLe_mem_maxIdealPow k p)
  have hpa : a + δ = p := by dsimp only [δ]; ring
  rw [hpa, hroot, zero_sub] at hT
  have hT1 : F_y.eval a + F_y.derivative.eval a * δ ∈ maxIdealPow F n (2 * k + 2) := by
    have hneg := Submodule.neg_mem _ hT; rw [neg_neg] at hneg; exact hneg
  have htail : p - truncLe (2 * k + 1) p ∈ maxIdealPow F n (2 * k + 2) :=
    sub_truncLe_mem_maxIdealPow (2 * k + 1) p
  have hres := Ideal.sub_mem _ hT1 (Ideal.mul_mem_left _ (F_y.derivative.eval a) htail)
  rw [show (F_y.eval a + F_y.derivative.eval a * δ) -
      F_y.derivative.eval a * (p - truncLe (2 * k + 1) p) =
      F_y.eval a + (truncLe (2 * k + 1) p - a) * F_y.derivative.eval a by dsimp [δ]; ring] at hres
  exact hres

end DiscreteNewtonAlgebra

/-! ## Section 3: `UnivarMulGadget`, Kaltofen–Singer `Thm 4`, & Multiplicity Reduction -/

section KaltofenSingerAndMultiplicity

/-- **Abstract Truncated Univariate Polynomial Multiplication Gadget `M(d)` (`UnivarMulGadget`):**
Emits at most `gateBound` straight-line `AlgBuilder` gates computing the degree-`≤ d` Cauchy
convolution `(A · B) mod t^{d + 1}` of two degree-`d` wire vectors, preserving homogeneous wire
degrees `wireDeg (out k) ≤ k`. -/
structure UnivarMulGadget (F : Type) [CommRing F] (d : Nat) where
  gateBound : Nat
  emit : ∀ {m : Nat}, AlgBuilder F m → (Fin (d + 1) → Nat) → (Fin (d + 1) → Nat) →
    AlgBuilder F m × (Fin (d + 1) → Nat)
  spec : ∀ {m : Nat} (b : AlgBuilder F m) (_ : b.Seeded)
      (v₁ v₂ : Fin (d + 1) → Nat)
      (_ : ∀ k, v₁ k < b.gates.length) (_ : ∀ k, v₂ k < b.gates.length),
      let res := emit b v₁ v₂
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + gateBound ∧
      (∀ k : Fin (d + 1), res.2 k < res.1.gates.length) ∧
      (∀ k : Fin (d + 1),
        res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 k) =
          ∑ r : Fin (k.val + 1),
            b.evalWire MvPolynomial.C MvPolynomial.X (v₁ ⟨r.val, by omega⟩) *
            b.evalWire MvPolynomial.C MvPolynomial.X (v₂ ⟨k.val - r.val, by omega⟩)) ∧
      (∀ k : Fin (d + 1),
        (∀ j : Fin (d + 1), b.wireDeg (v₁ j) ≤ j.val) →
        (∀ j : Fin (d + 1), b.wireDeg (v₂ j) ≤ j.val) →
        res.1.wireDeg (res.2 k) ≤ k.val)

private def emitConvProdList {F : Type} {m d : Nat}
    (v₁ v₂ : Fin (d + 1) → Nat) (k : Fin (d + 1)) (b : AlgBuilder F m) :
    List (Fin (k.val + 1)) → AlgBuilder F m × List Nat
  | [] => (b, [])
  | r :: rs =>
      let s1 := b.emitMul (v₁ ⟨r.val, by omega⟩) (v₂ ⟨k.val - r.val, by omega⟩)
      let rest := emitConvProdList v₁ v₂ k s1.1 rs
      (rest.1, s1.2 :: rest.2)

private theorem emitConvProdList_spec {F : Type} [CommRing F] {m d : Nat}
    (v₁ v₂ : Fin (d + 1) → Nat) (k : Fin (d + 1)) :
    ∀ (rs : List (Fin (k.val + 1))) (b : AlgBuilder F m),
      (∀ j, v₁ j < b.gates.length) → (∀ j, v₂ j < b.gates.length) →
      let res := emitConvProdList v₁ v₂ k b rs
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + rs.length ∧
      res.2.length = rs.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      res.2.map (res.1.evalWire MvPolynomial.C MvPolynomial.X) =
        rs.map (fun r =>
          b.evalWire MvPolynomial.C MvPolynomial.X (v₁ ⟨r.val, by omega⟩) *
          b.evalWire MvPolynomial.C MvPolynomial.X (v₂ ⟨k.val - r.val, by omega⟩)) ∧
      ((∀ j, b.wireDeg (v₁ j) ≤ j.val) → (∀ j, b.wireDeg (v₂ j) ≤ j.val) →
        ∀ w ∈ res.2, res.1.wireDeg w ≤ k.val)
  | [], b, _, _ => ⟨AlgBuilder.IsPrefix.refl b, by simp [emitConvProdList], rfl,
      fun _ h => by simp [emitConvProdList] at h, rfl,
      fun _ _ _ h => by simp [emitConvProdList] at h⟩
  | r :: rs, b, hv1, hv2 => by
      have hm := b.emitMul_spec (v₁ ⟨r.val, by omega⟩) (v₂ ⟨k.val - r.val, by omega⟩)
        MvPolynomial.C MvPolynomial.X
      set s1 := b.emitMul (v₁ ⟨r.val, by omega⟩) (v₂ ⟨k.val - r.val, by omega⟩)
      have hih := emitConvProdList_spec v₁ v₂ k rs s1.1
        (fun j => Nat.lt_of_lt_of_le (hv1 j) hm.1.length_le)
        (fun j => Nat.lt_of_lt_of_le (hv2 j) hm.1.length_le)
      dsimp only [emitConvProdList]
      refine ⟨hm.1.trans hih.1, by rw [hih.2.1, hm.2.1]; simp; omega,
        by show (s1.2 :: (emitConvProdList v₁ v₂ k s1.1 rs).2).length = (r :: rs).length
           rw [List.length_cons, List.length_cons, hih.2.2.1], ?_, ?_, ?_⟩
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le hm.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq hm.2.2.1, hm.2.2.2.1, hih.2.2.2.2.1]
        congr 1; refine List.map_congr_left fun r' _ => ?_
        rw [hm.1.evalWire_eq (hv1 _), hm.1.evalWire_eq (hv2 _)]
      · intro hd1 hd2 w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [hih.1.wireDeg_eq hm.2.2.1, hm.2.2.2.2]
          have h1 := hd1 ⟨r.val, by omega⟩; have h2 := hd2 ⟨k.val - r.val, by omega⟩
          dsimp only at h1 h2
          have hr : r.val ≤ k.val := Nat.lt_succ_iff.mp r.isLt; omega
        · exact hih.2.2.2.2.2 (fun j => by rw [hm.1.wireDeg_eq (hv1 j)]; exact hd1 j)
            (fun j => by rw [hm.1.wireDeg_eq (hv2 j)]; exact hd2 j) w hw'

private def emitSchoolbookRows {F : Type} {m d : Nat}
    (v₁ v₂ : Fin (d + 1) → Nat) (b : AlgBuilder F m) :
    List (Fin (d + 1)) → AlgBuilder F m × List Nat
  | [] => (b, [])
  | k :: ks =>
      let s1 := emitConvProdList v₁ v₂ k b (List.finRange (k.val + 1))
      let s2 := s1.1.emitSum s1.2
      let rest := emitSchoolbookRows v₁ v₂ s2.1 ks
      (rest.1, s2.2 :: rest.2)

private theorem emitSchoolbookRows_spec {F : Type} [CommRing F] {m d : Nat}
    (v₁ v₂ : Fin (d + 1) → Nat) :
    ∀ (ks : List (Fin (d + 1))) {b : AlgBuilder F m}, b.Seeded →
      (∀ j, v₁ j < b.gates.length) → (∀ j, v₂ j < b.gates.length) →
      let res := emitSchoolbookRows v₁ v₂ b ks
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + ks.length * (2 * (d + 1)) ∧
      res.2.length = ks.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ idx (hidx : idx < ks.length),
        let k := ks[idx]'hidx
        let w := res.2.getD idx 0
        res.1.evalWire MvPolynomial.C MvPolynomial.X w =
          ∑ r : Fin (k.val + 1),
            b.evalWire MvPolynomial.C MvPolynomial.X (v₁ ⟨r.val, by omega⟩) *
            b.evalWire MvPolynomial.C MvPolynomial.X (v₂ ⟨k.val - r.val, by omega⟩)) ∧
      ((∀ j, b.wireDeg (v₁ j) ≤ j.val) → (∀ j, b.wireDeg (v₂ j) ≤ j.val) →
        ∀ idx (hidx : idx < ks.length),
          res.1.wireDeg (res.2.getD idx 0) ≤ (ks[idx]'hidx).val)
  | [], b, _, _, _ => ⟨AlgBuilder.IsPrefix.refl b, by simp [emitSchoolbookRows], rfl,
      fun _ h => by simp [emitSchoolbookRows] at h, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k :: ks, b, hs, hv1, hv2 => by
      have h1 := emitConvProdList_spec v₁ v₂ k (List.finRange (k.val + 1)) b hv1 hv2
      set s1 := emitConvProdList v₁ v₂ k b (List.finRange (k.val + 1))
      have h2 := AlgBuilder.emitSum_spec s1.2 (hs.mono h1.1) h1.2.2.2.1 MvPolynomial.C MvPolynomial.X
      set s2 := s1.1.emitSum s1.2
      have hpre : b.IsPrefix s2.1 := h1.1.trans h2.1
      have hih := emitSchoolbookRows_spec v₁ v₂ ks (hs.mono hpre)
        (fun j => Nat.lt_of_lt_of_le (hv1 j) hpre.length_le)
        (fun j => Nat.lt_of_lt_of_le (hv2 j) hpre.length_le)
      have hdef : emitSchoolbookRows v₁ v₂ b (k :: ks) =
          let rest := emitSchoolbookRows v₁ v₂ s2.1 ks
          (rest.1, s2.2 :: rest.2) := rfl
      rw [hdef]; dsimp only
      refine ⟨hpre.trans hih.1, ?_,
        by rw [List.length_cons, List.length_cons, hih.2.2.1], ?_, ?_, ?_⟩
      · have ha : s1.1.gates.length = b.gates.length + (k.val + 1) := by simpa [s1] using h1.2.1
        have hb : s2.1.gates.length = s1.1.gates.length + s1.2.length := h2.2.1
        have hc : s1.2.length = k.val + 1 := by simpa [s1] using h1.2.2.1
        have hd : (emitSchoolbookRows v₁ v₂ s2.1 ks).1.gates.length ≤
            s2.1.gates.length + ks.length * (2 * (d + 1)) := hih.2.1
        have hkle : k.val + 1 ≤ d + 1 := k.isLt
        rw [List.length_cons, Nat.succ_mul]; omega
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le h2.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · intro idx hidx; cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            rw [hih.1.evalWire_eq h2.2.2.1, h2.2.2.2.1, h1.2.2.2.2.1, ← Fin.sum_univ_def]
        | succ t =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            rw [hih.2.2.2.2.1 t (Nat.lt_of_succ_lt_succ hidx)]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hpre.evalWire_eq (hv1 _), hpre.evalWire_eq (hv2 _)]
      · intro hd1 hd2 idx hidx; cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            rw [hih.1.wireDeg_eq h2.2.2.1]
            exact h2.2.2.2.2 k.val (h1.2.2.2.2.2 hd1 hd2)
        | succ t =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            exact hih.2.2.2.2.2
              (fun j => by rw [hpre.wireDeg_eq (hv1 j)]; exact hd1 j)
              (fun j => by rw [hpre.wireDeg_eq (hv2 j)]; exact hd2 j)
              t (Nat.lt_of_succ_lt_succ hidx)

/-- Unconditional schoolbook instantiation of `UnivarMulGadget F d` in `2 * (d + 1)^2` gates. -/
def schoolbookMulGadget (F : Type) [CommRing F] (d : Nat) : UnivarMulGadget F d where
  gateBound := 2 * (d + 1) ^ 2
  emit b v₁ v₂ :=
    let res := emitSchoolbookRows v₁ v₂ b (List.finRange (d + 1))
    (res.1, fun k => res.2.getD k.val 0)
  spec b hs v₁ v₂ hv1 hv2 := by
    have h := emitSchoolbookRows_spec v₁ v₂ (List.finRange (d + 1)) hs hv1 hv2
    set res := emitSchoolbookRows v₁ v₂ b (List.finRange (d + 1))
    have hlen : res.2.length = d + 1 := by rw [h.2.2.1, List.length_finRange]
    have hget : ∀ k : Fin (d + 1), res.2.getD k.val 0 = res.2[k.val]'(hlen.symm ▸ k.isLt) := fun k => by
      have hlt : k.val < res.2.length := hlen.symm ▸ k.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only
    refine ⟨h.1, ?_, fun k => by rw [hget k]; exact h.2.2.2.1 _ (List.getElem_mem _),
      fun k => by
        have hk := h.2.2.2.2.1 k.val (by rw [List.length_finRange]; exact k.isLt)
        have hfin : ∀ (k' : Fin (d + 1)), k' = k →
            res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2.getD k.val 0) =
              (∑ r : Fin (k'.val + 1),
                b.evalWire MvPolynomial.C MvPolynomial.X (v₁ ⟨r.val, by omega⟩) *
                b.evalWire MvPolynomial.C MvPolynomial.X (v₂ ⟨k'.val - r.val, by omega⟩)) →
            res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2.getD k.val 0) =
              (∑ r : Fin (k.val + 1),
                b.evalWire MvPolynomial.C MvPolynomial.X (v₁ ⟨r.val, by omega⟩) *
                b.evalWire MvPolynomial.C MvPolynomial.X (v₂ ⟨k.val - r.val, by omega⟩)) :=
          fun k' hk' hEq => hk' ▸ hEq
        exact hfin _ (by simp) hk,
      fun k hd1 hd2 => by
        have hk := h.2.2.2.2.2 hd1 hd2 k.val (by rw [List.length_finRange]; exact k.isLt)
        simpa [List.getElem_finRange] using hk⟩
    have h1 := h.2.1; rw [List.length_finRange] at h1
    have hsq : (d + 1) * (2 * (d + 1)) = 2 * (d + 1) ^ 2 := by ring
    omega

/-! ### Shared `UnivarMulGadget`-Parameterized Jet / Homogenization Engine -/

private def emitVecAddList {F : Type} {m d : Nat}
    (v₁ v₂ : Fin (d + 1) → Nat) (b : AlgBuilder F m) :
    List (Fin (d + 1)) → AlgBuilder F m × List Nat
  | [] => (b, [])
  | k :: ks =>
      let s1 := b.emitAdd (v₁ k) (v₂ k)
      let rest := emitVecAddList v₁ v₂ s1.1 ks
      (rest.1, s1.2 :: rest.2)

private theorem emitVecAddList_spec {F : Type} [CommRing F] {m d : Nat}
    (v₁ v₂ : Fin (d + 1) → Nat) :
    ∀ (ks : List (Fin (d + 1))) (b : AlgBuilder F m),
      (∀ k, v₁ k < b.gates.length) → (∀ k, v₂ k < b.gates.length) →
      let res := emitVecAddList v₁ v₂ b ks
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + ks.length ∧
      res.2.length = ks.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ idx (hidx : idx < ks.length),
        let k := ks[idx]'hidx
        let w := res.2.getD idx 0
        res.1.evalWire MvPolynomial.C MvPolynomial.X w =
          b.evalWire MvPolynomial.C MvPolynomial.X (v₁ k) +
          b.evalWire MvPolynomial.C MvPolynomial.X (v₂ k) ∧
        res.1.wireDeg w = max (b.wireDeg (v₁ k)) (b.wireDeg (v₂ k)))
  | [], b, _, _ => ⟨AlgBuilder.IsPrefix.refl b, by simp [emitVecAddList], rfl,
      fun _ h => by simp [emitVecAddList] at h, fun _ h => by cases h⟩
  | k :: ks, b, hv1, hv2 => by
      have ha := b.emitAdd_spec (v₁ k) (v₂ k) MvPolynomial.C MvPolynomial.X
      set s1 := b.emitAdd (v₁ k) (v₂ k)
      have hih := emitVecAddList_spec v₁ v₂ ks s1.1
        (fun j => Nat.lt_of_lt_of_le (hv1 j) ha.1.length_le)
        (fun j => Nat.lt_of_lt_of_le (hv2 j) ha.1.length_le)
      dsimp only [emitVecAddList]
      refine ⟨ha.1.trans hih.1, by rw [hih.2.1, ha.2.1]; simp; omega,
        by show (s1.2 :: (emitVecAddList v₁ v₂ s1.1 ks).2).length = (k :: ks).length
           rw [List.length_cons, List.length_cons, hih.2.2.1], ?_, ?_⟩
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le ha.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · intro idx hidx; cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            exact ⟨by rw [hih.1.evalWire_eq ha.2.2.1, ha.2.2.2.1],
              by rw [hih.1.wireDeg_eq ha.2.2.1, ha.2.2.2.2]⟩
        | succ t =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            have ht := hih.2.2.2.2 t (Nat.lt_of_succ_lt_succ hidx)
            exact ⟨by rw [ht.1, ha.1.evalWire_eq (hv1 _), ha.1.evalWire_eq (hv2 _)],
              by rw [ht.2, ha.1.wireDeg_eq (hv1 _), ha.1.wireDeg_eq (hv2 _)]⟩

private def emitVecAdd {F : Type} {m d : Nat} (b : AlgBuilder F m)
    (v₁ v₂ : Fin (d + 1) → Nat) : AlgBuilder F m × (Fin (d + 1) → Nat) :=
  let res := emitVecAddList v₁ v₂ b (List.finRange (d + 1))
  (res.1, fun k => res.2.getD k.val 0)

private theorem emitVecAdd_spec {F : Type} [CommRing F] {m d : Nat}
    (b : AlgBuilder F m) (v₁ v₂ : Fin (d + 1) → Nat)
    (hv1 : ∀ k, v₁ k < b.gates.length) (hv2 : ∀ k, v₂ k < b.gates.length) :
    let res := emitVecAdd b v₁ v₂
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + (d + 1) ∧
    (∀ k : Fin (d + 1), res.2 k < res.1.gates.length) ∧
    (∀ k : Fin (d + 1),
      res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 k) =
        b.evalWire MvPolynomial.C MvPolynomial.X (v₁ k) +
        b.evalWire MvPolynomial.C MvPolynomial.X (v₂ k)) ∧
    (∀ k : Fin (d + 1),
      res.1.wireDeg (res.2 k) = max (b.wireDeg (v₁ k)) (b.wireDeg (v₂ k))) := by
  have h := emitVecAddList_spec v₁ v₂ (List.finRange (d + 1)) b hv1 hv2
  set res := emitVecAddList v₁ v₂ b (List.finRange (d + 1))
  have hlen : res.2.length = d + 1 := by rw [h.2.2.1, List.length_finRange]
  have hget : ∀ k : Fin (d + 1), res.2.getD k.val 0 = res.2[k.val]'(hlen.symm ▸ k.isLt) := fun k => by
    have hlt : k.val < res.2.length := hlen.symm ▸ k.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  dsimp only [emitVecAdd]
  refine ⟨h.1, by rw [h.2.1, List.length_finRange],
    fun k => by rw [hget k]; exact h.2.2.2.1 _ (List.getElem_mem _),
    fun k => by
      have hk := (h.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).1
      simpa [List.getElem_finRange] using hk,
    fun k => by
      have hk := (h.2.2.2.2 k.val (by rw [List.length_finRange]; exact k.isLt)).2
      simpa [List.getElem_finRange] using hk⟩

private theorem getD_append_snoc {α : Type} (xs : List α) (y d : α) (idx : Nat) :
    (xs ++ [y]).getD idx d =
      if idx < xs.length then xs.getD idx d else if idx = xs.length then y else d := by
  by_cases h1 : idx < xs.length
  · simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : idx = xs.length
    · subst h2
      simp only [lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
    · have hge : (xs ++ [y]).length ≤ idx := by simp; omega
      simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hge, Option.getD_none]

private def emitYJetGates {F : Type} [CommRing F] {n k : Nat}
    (G : UnivarMulGadget F k) (varWires : Fin (n + 1) → Nat) :
    List (AlgGate F (n + 1)) → AlgBuilder F (n + 1) → List (Fin (k + 1) → Nat) →
      AlgBuilder F (n + 1) × List (Fin (k + 1) → Nat)
  | [], b, vecs => (b, vecs)
  | g :: gs, b, vecs =>
      let zvec : Fin (k + 1) → Nat := fun _ => 0
      let step : AlgBuilder F (n + 1) × (Fin (k + 1) → Nat) := match g with
        | .const r =>
            let s1 := b.emitConst r
            (s1.1, fun j => if j.val = 0 then s1.2 else 0)
        | .var v =>
            Fin.cases
              (b, fun j => if j.val = 0 then varWires 0 else if j.val = 1 then 1 else 0)
              (fun i => (b, fun j => if j.val = 0 then varWires i.succ else 0)) v
        | .add i j => emitVecAdd b (vecs.getD i zvec) (vecs.getD j zvec)
        | .mul i j => G.emit b (vecs.getD i zvec) (vecs.getD j zvec)
      emitYJetGates G varWires gs step.1 (vecs ++ [step.2])

/-- Formal `y ↦ y + t` ring homomorphism `F[y, X] → F[y, X][t]`. -/
noncomputable def yJetHom (F : Type) [CommRing F] (n : Nat) :
    MvPolynomial (Fin (n + 1)) F →+* Polynomial (MvPolynomial (Fin (n + 1)) F) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.cases (Polynomial.C (MvPolynomial.X 0) + Polynomial.X)
      (fun j : Fin n => Polynomial.C (MvPolynomial.X j.succ)))

private theorem finSuccEquiv_symm_C {F : Type} [CommRing F] (n : Nat)
    (c : MvPolynomial (Fin n) F) :
    (MvPolynomial.finSuccEquiv F n).symm (Polynomial.C c) = MvPolynomial.rename Fin.succ c := by
  apply (MvPolynomial.finSuccEquiv F n).injective
  rw [AlgEquiv.apply_symm_apply]
  induction c using MvPolynomial.induction_on with
  | C a =>
      rw [MvPolynomial.rename_C]
      have hcomm := (MvPolynomial.finSuccEquiv F n).commutes a
      simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hcomm.symm
  | add u v ihu ihv => simp only [map_add, ihu, ihv]
  | mul_X u i ih =>
      rw [map_mul (MvPolynomial.rename Fin.succ), MvPolynomial.rename_X,
        map_mul (MvPolynomial.finSuccEquiv F n), MvPolynomial.finSuccEquiv_X_succ, ← ih,
        Polynomial.C_mul]

private theorem yJetHom_rename_succ {F : Type} [CommRing F] (n : Nat)
    (c : MvPolynomial (Fin n) F) :
    yJetHom F n (MvPolynomial.rename Fin.succ c) = Polynomial.C (MvPolynomial.rename Fin.succ c) := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [yJetHom]
  | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, Polynomial.C_add]
  | mul_X u₁ i ih =>
      rw [map_mul (MvPolynomial.rename Fin.succ), MvPolynomial.rename_X, map_mul, ih, yJetHom,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Fin.cases_succ, Polynomial.C_mul]

private theorem iterate_derivative_add {R : Type} [CommRing R] (k : Nat) (u v : Polynomial R) :
    Polynomial.derivative^[k] (u + v) =
      Polynomial.derivative^[k] u + Polynomial.derivative^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]

private theorem yJetHom_coeff_factorial {F : Type} [CommRing F] (n : Nat) :
    ∀ (f : MvPolynomial (Fin (n + 1)) F) (k : Nat),
      MvPolynomial.C ((Nat.factorial k : Nat) : F) * (yJetHom F n f).coeff k =
        (MvPolynomial.finSuccEquiv F n).symm
          (Polynomial.derivative^[k] (MvPolynomial.finSuccEquiv F n f)) := by
  intro f k
  let P := MvPolynomial.finSuccEquiv F n f
  have hf : f = (MvPolynomial.finSuccEquiv F n).symm P :=
    ((MvPolynomial.finSuccEquiv F n).symm_apply_apply f).symm
  rw [hf, AlgEquiv.apply_symm_apply]
  have hP : ∀ Q : Polynomial (MvPolynomial (Fin n) F),
      MvPolynomial.C ((Nat.factorial k : Nat) : F) *
        (yJetHom F n ((MvPolynomial.finSuccEquiv F n).symm Q)).coeff k =
      (MvPolynomial.finSuccEquiv F n).symm (Polynomial.derivative^[k] Q) := by
    intro Q; induction Q using Polynomial.induction_on' with
    | add u v ihu ihv =>
        rw [iterate_derivative_add, map_add, map_add, map_add, Polynomial.coeff_add, mul_add,
          ihu, ihv]
    | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        have hsymmC := finSuccEquiv_symm_C n c
        have hsymmX : (MvPolynomial.finSuccEquiv F n).symm Polynomial.X = MvPolynomial.X 0 := by
          apply (MvPolynomial.finSuccEquiv F n).injective
          rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
        have hyC := yJetHom_rename_succ n c
        have hyX : yJetHom F n (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) + Polynomial.X := by
          simp [yJetHom]
        have hpow_c : ((Polynomial.C (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) F) +
            Polynomial.X) ^ m).coeff k =
            MvPolynomial.C ((m.choose k : Nat) : F) * MvPolynomial.X 0 ^ (m - k) := by
          rw [add_comm (Polynomial.C (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) F))
            Polynomial.X, add_pow, Polynomial.finsetSum_coeff]
          by_cases hkm : k ≤ m
          · rw [Finset.sum_eq_single k]
            · rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
                mul_comm (Polynomial.X ^ k), mul_right_comm _ (Polynomial.X ^ k),
                ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
              simp only [↓reduceIte, ← map_natCast MvPolynomial.C]; ring
            · intro j _ hne
              rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
                mul_comm (Polynomial.X ^ j), mul_right_comm _ (Polynomial.X ^ j),
                ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
              simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero, zero_mul]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
              mul_comm (Polynomial.X ^ j), mul_right_comm _ (Polynomial.X ^ j),
              ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
            simp [show k ≠ j by omega]
        have hiter : ∀ t : Nat, Polynomial.derivative^[t] (Polynomial.C c * Polynomial.X ^ m) =
            Polynomial.C c * Polynomial.C ((m.descFactorial t : Nat) : MvPolynomial (Fin n) F) *
              Polynomial.X ^ (m - t) := fun t => by
          induction t with
          | zero => simp
          | succ t iht =>
              rw [Function.iterate_succ_apply', iht, mul_assoc, Polynomial.derivative_C_mul,
                Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
              cases hmt : m - t with
              | zero =>
                  have hle : m ≤ t := by omega
                  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < t + 1)]
                  simp
              | succ r =>
                  have hsub : m - (t + 1) = r := by omega
                  rw [hsub, Nat.descFactorial_succ, show m - t = r + 1 from hmt]
                  simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                    map_mul, map_add, map_one]
                  ring
        rw [hiter k]
        simp only [map_mul, map_pow, hsymmC, hsymmX, hyC, hyX, Polynomial.coeff_C_mul, hpow_c]
        have hdesc : (MvPolynomial.finSuccEquiv F n).symm
            (Polynomial.C ((m.descFactorial k : Nat) : MvPolynomial (Fin n) F)) =
            MvPolynomial.C ((m.descFactorial k : Nat) : F) := by
          apply (MvPolynomial.finSuccEquiv F n).injective
          rw [AlgEquiv.apply_symm_apply]
          simp [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
        rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose m k]
        simp only [Nat.cast_mul, map_mul]; ring
  exact hP P

private theorem emitYJetGates_spec {F : Type} [CommRing F] {n k : Nat}
    (G : UnivarMulGadget F k) (varWires : Fin (n + 1) → Nat) :
    ∀ (gs : List (AlgGate F (n + 1))) (b : AlgBuilder F (n + 1))
      (vecs : List (Fin (k + 1) → Nat)) (vals : List (MvPolynomial (Fin (n + 1)) F)),
      b.Seeded →
      (∀ v : Fin (n + 1), varWires v < b.gates.length) →
      (∀ v : Fin (n + 1), b.evalWire MvPolynomial.C MvPolynomial.X (varWires v) = MvPolynomial.X v) →
      vecs.length = vals.length →
      (∀ idx (j : Fin (k + 1)), (vecs.getD idx (fun _ => 0)) j < b.gates.length) →
      (∀ idx (j : Fin (k + 1)),
        b.evalWire MvPolynomial.C MvPolynomial.X ((vecs.getD idx (fun _ => 0)) j) =
          (yJetHom F n (vals.getD idx 0)).coeff j.val) →
      let res := emitYJetGates G varWires gs b vecs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + gs.length * (G.gateBound + k + 2) ∧
      (∀ idx (j : Fin (k + 1)), (res.2.getD idx (fun _ => 0)) j < res.1.gates.length) ∧
      (∀ idx (j : Fin (k + 1)),
        res.1.evalWire MvPolynomial.C MvPolynomial.X ((res.2.getD idx (fun _ => 0)) j) =
          (yJetHom F n ((evalAlgGates MvPolynomial.C MvPolynomial.X vals gs).getD idx 0)).coeff j.val)
  | [], b, vecs, vals, _, _, _, _, hlt, hev =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitYJetGates], hlt, hev⟩
  | g :: gs, b, vecs, vals, hs, hvl, hve, hlen, hlt, hev => by
      have hb0 := hs.base_wires MvPolynomial.C MvPolynomial.X
      let newVal := evalAlgGate MvPolynomial.C MvPolynomial.X vals g
      let zvec : Fin (k + 1) → Nat := fun _ => 0
      let step : AlgBuilder F (n + 1) × (Fin (k + 1) → Nat) := match g with
        | .const r =>
            let s1 := b.emitConst r
            (s1.1, fun j => if j.val = 0 then s1.2 else 0)
        | .var v =>
            Fin.cases
              (b, fun j => if j.val = 0 then varWires 0 else if j.val = 1 then 1 else 0)
              (fun i => (b, fun j => if j.val = 0 then varWires i.succ else 0)) v
        | .add i j => emitVecAdd b (vecs.getD i zvec) (vecs.getD j zvec)
        | .mul i j => G.emit b (vecs.getD i zvec) (vecs.getD j zvec)
      have hstep : b.IsPrefix step.1 ∧
          step.1.gates.length ≤ b.gates.length + (G.gateBound + k + 2) ∧
          (∀ j : Fin (k + 1), step.2 j < step.1.gates.length) ∧
          (∀ j : Fin (k + 1),
            step.1.evalWire MvPolynomial.C MvPolynomial.X (step.2 j) =
              (yJetHom F n newVal).coeff j.val) := by
        cases g with
        | const r =>
            dsimp only [step, newVal, evalAlgGate]
            have hc := b.emitConst_spec r MvPolynomial.C MvPolynomial.X
            have hb0' := (hs.mono hc.1).base_wires MvPolynomial.C MvPolynomial.X
            refine ⟨hc.1, by rw [hc.2.1]; omega, fun j => by
              split_ifs; exact hc.2.2.1; have := hb0'.1; omega, fun j => ?_⟩
            simp only [yJetHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
              RingHom.comp_apply, Polynomial.coeff_C]
            split_ifs with hj0
            · exact hc.2.2.2.1
            · exact hb0'.2.1
        | var v =>
            dsimp only [step, newVal, evalAlgGate]
            refine Fin.cases ?_ (fun i => ?_) v
            · simp only [Fin.cases_zero]
              refine ⟨AlgBuilder.IsPrefix.refl b, by omega, fun j => by
                split_ifs; exact hvl 0; have := hb0.1; omega; have := hb0.1; omega, fun j => ?_⟩
              simp only [yJetHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Fin.cases_zero,
                Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
              by_cases hj0 : j.val = 0
              · simp only [hj0, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, add_zero]; exact hve 0
              · by_cases hj1 : j.val = 1
                · simp only [hj1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, zero_add]; exact hb0.2.2.1
                · simp only [hj0, hj1, show (1 : Nat) ≠ j.val from Ne.symm hj1, ↓reduceIte,
                    add_zero]; exact hb0.2.1
            · simp only [Fin.cases_succ]
              refine ⟨AlgBuilder.IsPrefix.refl b, by omega, fun j => by
                split_ifs; exact hvl i.succ; have := hb0.1; omega, fun j => ?_⟩
              simp only [yJetHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Fin.cases_succ,
                Polynomial.coeff_C]
              split_ifs with hj0
              · exact hve i.succ
              · exact hb0.2.1
        | add i j =>
            dsimp only [step, newVal, evalAlgGate]
            have ha := emitVecAdd_spec b (vecs.getD i zvec) (vecs.getD j zvec) (hlt i) (hlt j)
            refine ⟨ha.1, by rw [ha.2.1]; omega, ha.2.2.1, fun t => ?_⟩
            rw [ha.2.2.2.1 t, hev i t, hev j t, map_add, Polynomial.coeff_add]
        | mul i j =>
            dsimp only [step, newVal, evalAlgGate]
            have hm := G.spec b hs (vecs.getD i zvec) (vecs.getD j zvec) (hlt i) (hlt j)
            refine ⟨hm.1, by have := hm.2.1; omega, hm.2.2.1, fun t => ?_⟩
            rw [hm.2.2.2.1 t, map_mul, Polynomial.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hev i ⟨r.val, by omega⟩, hev j ⟨t.val - r.val, by omega⟩]
      have hb_st := (hs.mono hstep.1).base_wires MvPolynomial.C MvPolynomial.X
      have hih := emitYJetGates_spec G varWires gs step.1 (vecs ++ [step.2]) (vals ++ [newVal])
        (hs.mono hstep.1)
        (fun v => Nat.lt_of_lt_of_le (hvl v) hstep.1.length_le)
        (fun v => by rw [hstep.1.evalWire_eq (hvl v)]; exact hve v)
        (by simp [hlen])
        (fun idx j => by
          rw [getD_append_snoc]; split_ifs
          · exact Nat.lt_of_lt_of_le (hlt idx j) hstep.1.length_le
          · exact hstep.2.2.1 j
          · dsimp only; have := hb_st.1; omega)
        (fun idx j => by
          rw [getD_append_snoc, getD_append_snoc, hlen]; split_ifs
          · rw [hstep.1.evalWire_eq (hlt idx j), hev idx j]
          · exact hstep.2.2.2 j
          · rw [hb_st.2.1, map_zero, Polynomial.coeff_zero])
      refine ⟨hstep.1.trans hih.1, ?_, hih.2.2.1, hih.2.2.2⟩
      have h1 := hstep.2.1; have h2 := hih.2.1
      change (emitYJetGates G varWires gs step.1 (vecs ++ [step.2])).1.gates.length ≤ _
      rw [List.length_cons, Nat.succ_mul]; omega

private def emitAllVars {F : Type} {m : Nat} (b : AlgBuilder F m) :
    List (Fin m) → AlgBuilder F m × List Nat
  | [] => (b, [])
  | v :: vs =>
      let s1 := b.emitVar v
      let rest := emitAllVars s1.1 vs
      (rest.1, s1.2 :: rest.2)

private theorem emitAllVars_spec {F : Type} [CommRing F] {m : Nat} :
    ∀ (vs : List (Fin m)) (b : AlgBuilder F m),
      let res := emitAllVars b vs
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + vs.length ∧
      res.2.length = vs.length ∧
      (∀ w ∈ res.2, w < res.1.gates.length) ∧
      (∀ idx (hidx : idx < vs.length),
        res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2.getD idx 0) = MvPolynomial.X (vs[idx]'hidx) ∧
        res.1.wireDeg (res.2.getD idx 0) = 1)
  | [], b => ⟨AlgBuilder.IsPrefix.refl b, by simp [emitAllVars], rfl,
      fun _ h => by simp [emitAllVars] at h, fun _ h => by cases h⟩
  | v :: vs, b => by
      have hv := b.emitVar_spec v MvPolynomial.C MvPolynomial.X
      set s1 := b.emitVar v
      have hih := emitAllVars_spec vs s1.1
      dsimp only [emitAllVars]
      refine ⟨hv.1.trans hih.1, by rw [hih.2.1, hv.2.1]; simp; omega,
        by show (s1.2 :: (emitAllVars s1.1 vs).2).length = (v :: vs).length
           rw [List.length_cons, List.length_cons, hih.2.2.1], ?_, ?_⟩
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact Nat.lt_of_lt_of_le hv.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hw'
      · intro idx hidx; cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, List.getD_cons_zero]
            exact ⟨by rw [hih.1.evalWire_eq hv.2.2.1, hv.2.2.2.1],
              by rw [hih.1.wireDeg_eq hv.2.2.1, hv.2.2.2.2]⟩
        | succ t =>
            simp only [List.getElem_cons_succ, List.getD_cons_succ]
            exact hih.2.2.2.2 t (Nat.lt_of_succ_lt_succ hidx)

/-- **Kaltofen–Singer `Theorem 4` `y`-Derivative Circuit Compiler (`jan10DerivYCircuit`):**
Compiles `∂_y^k C(y, X)` via truncated `y + t mod t^{k + 1}` jet evaluation using any
`UnivarMulGadget F k`, with gate count `≤ C.numGates * (G.gateBound + k + 2) + n + 8` —
completely independent of `C.formalDegree`. -/
def jan10DerivYCircuit {F : Type} [CommRing F] {n : Nat}
    (k : Nat) (G : UnivarMulGadget F k) (C : AlgCircuit F (n + 1)) : AlgCircuit F (n + 1) :=
  let b0 := AlgBuilder.init F (n + 1)
  let sv := emitAllVars b0 (List.finRange (n + 1))
  let varWires : Fin (n + 1) → Nat := fun v => sv.2.getD v.val 0
  let sj := emitYJetGates G varWires C.gates sv.1 []
  let wK := (sj.2.getD C.out (fun _ => 0)) ⟨k, Nat.lt_succ_self k⟩
  let sf := sj.1.emitConst ((Nat.factorial k : Nat) : F)
  let sout := sf.1.emitMul sf.2 wK
  sout.1.toCircuit sout.2

/-- **Kaltofen–Singer `Theorem 4` Specification (`jan10_thm4_kaltofen_singer_y_deriv`):**
Over any commutative ring `F`, `jan10DerivYCircuit k G C` computes `∂_y^k (C.toMvPoly)` exactly
in at most `C.numGates * (G.gateBound + k + 2) + n + 6` gates, independent of `C.formalDegree`. -/
theorem jan10_thm4_kaltofen_singer_y_deriv {F : Type} [CommRing F] {n : Nat}
    (k : Nat) (G : UnivarMulGadget F k) (C : AlgCircuit F (n + 1)) :
    MvPolynomial.finSuccEquiv F n (jan10DerivYCircuit k G C).toMvPoly =
      Polynomial.derivative^[k] (MvPolynomial.finSuccEquiv F n C.toMvPoly) ∧
    (jan10DerivYCircuit k G C).numGates ≤ C.numGates * (G.gateBound + k + 2) + n + 6 := by
  let b0 := AlgBuilder.init F (n + 1)
  have hinit := AlgBuilder.init_seeded F (n + 1)
  let sv := emitAllVars b0 (List.finRange (n + 1))
  have hsv := emitAllVars_spec (List.finRange (n + 1)) b0
  have hlenV : sv.2.length = n + 1 := by rw [hsv.2.2.1, List.length_finRange]
  let varWires : Fin (n + 1) → Nat := fun v => sv.2.getD v.val 0
  have hvl : ∀ v : Fin (n + 1), varWires v < sv.1.gates.length := fun v => by
    have hlt : v.val < sv.2.length := hlenV.symm ▸ v.isLt
    have hget : varWires v = sv.2[v.val]'hlt := by
      simp only [varWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]; exact hsv.2.2.2.1 _ (List.getElem_mem hlt)
  have hve : ∀ v : Fin (n + 1),
      sv.1.evalWire MvPolynomial.C MvPolynomial.X (varWires v) = MvPolynomial.X v := fun v => by
    have h1 := (hsv.2.2.2.2 v.val (by rw [List.length_finRange]; exact v.isLt)).1
    simpa [varWires, List.getElem_finRange] using h1
  have hs_sv := hinit.1.mono hsv.1
  have hb0 := hs_sv.base_wires MvPolynomial.C MvPolynomial.X
  have hsj := emitYJetGates_spec G varWires C.gates sv.1 [] [] hs_sv hvl hve rfl
    (fun _ _ => by simp only [List.getD_nil]; dsimp only [sv]; have := hb0.1; omega)
    (fun _ _ => by
      simp only [List.getD_nil, map_zero, Polynomial.coeff_zero]; dsimp only [sv]; exact hb0.2.1)
  set sj := emitYJetGates G varWires C.gates sv.1 []
  let wK := (sj.2.getD C.out (fun _ => 0)) ⟨k, Nat.lt_succ_self k⟩
  have hsf := sj.1.emitConst_spec ((Nat.factorial k : Nat) : F) MvPolynomial.C MvPolynomial.X
  set sf := sj.1.emitConst ((Nat.factorial k : Nat) : F)
  have hsout := sf.1.emitMul_spec sf.2 wK MvPolynomial.C MvPolynomial.X
  refine ⟨?_, ?_⟩
  · change MvPolynomial.finSuccEquiv F n
      ((sf.1.emitMul sf.2 wK).1.evalWire MvPolynomial.C MvPolynomial.X (sf.1.emitMul sf.2 wK).2) = _
    rw [hsout.2.2.2.1, hsf.2.2.2.1, hsf.1.evalWire_eq (hsj.2.2.1 C.out ⟨k, Nat.lt_succ_self k⟩),
      hsj.2.2.2 C.out ⟨k, Nat.lt_succ_self k⟩]
    change MvPolynomial.finSuccEquiv F n
      (MvPolynomial.C ((Nat.factorial k : Nat) : F) * (yJetHom F n C.toMvPoly).coeff k) = _
    rw [yJetHom_coeff_factorial n C.toMvPoly k, AlgEquiv.apply_symm_apply]
  · change (sf.1.emitMul sf.2 wK).1.gates.length ≤ _
    have h1 := hsout.2.1; have h2 := hsf.2.1; have h3 := hsj.2.1
    have h4 : sv.1.gates.length = b0.gates.length + (n + 1) := by
      simpa [sv] using hsv.2.1
    have h5 : b0.gates.length = 3 := hinit.2
    change (sf.1.emitMul sf.2 wK).1.gates.length ≤ C.gates.length * (G.gateBound + k + 2) + n + 6
    omega

/-- **Multiplicity Reduction & Vector-Shift Non-Vanishing (`jan10_multiplicity_reduction_and_shift`):**
Over `[Field F] [CharZero F] [DecidableEq F]`, for any nonzero `f : MvPolynomial (Fin (n + 1)) F`
vanishing at `y = p(X)`, there exist `1 ≤ m ≤ (finSuccEquiv F n f).natDegree` and a vector shift
`x₀ : Fin n → F` such that `g := ∂_y^{m - 1} f` has `p` as a simple root and the shifted polynomial
`h_y(y, X) := g(y, X + x₀)` has simple root `q := p(X + x₀)` with `(∂_y h_y)(q, X)(0) ≠ 0`. -/
theorem jan10_multiplicity_reduction_and_shift {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n : Nat} (f : MvPolynomial (Fin (n + 1)) F) (p : MvPolynomial (Fin n) F)
    (hf : f ≠ 0) (hroot : (MvPolynomial.finSuccEquiv F n f).eval p = 0) :
    ∃ (m : Nat) (x₀ : Fin n → F),
      1 ≤ m ∧ m ≤ (MvPolynomial.finSuccEquiv F n f).natDegree ∧
      let g_y := Polynomial.derivative^[m - 1] (MvPolynomial.finSuccEquiv F n f)
      let h_y := g_y.map (shiftHom x₀).toRingHom
      let q := shiftHom x₀ p
      g_y.eval p = 0 ∧
      MvPolynomial.eval x₀ (g_y.derivative.eval p) ≠ 0 ∧
      h_y.eval q = 0 ∧
      MvPolynomial.eval 0 (h_y.derivative.eval q) = MvPolynomial.eval x₀ (g_y.derivative.eval p) ∧
      MvPolynomial.eval 0 (h_y.derivative.eval q) ≠ 0 := by
  let f_y := MvPolynomial.finSuccEquiv F n f
  have hfy_nz : f_y ≠ 0 := fun h0 =>
    hf ((MvPolynomial.finSuccEquiv F n).injective (by simpa [f_y] using h0))
  obtain ⟨r, hr_le, hr0, hr1⟩ := exists_simple_root_deriv f_y hfy_nz p hroot
  have hfy_deg_pos : 1 ≤ f_y.natDegree := by
    by_contra h0
    have hd0 : f_y.natDegree = 0 := by omega
    have hroot' : f_y.eval p = 0 := hroot
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C] at hroot'
    exact hfy_nz (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hroot', map_zero])
  have hr_lt : r < f_y.natDegree := by
    by_contra hge
    have hreq : r = f_y.natDegree := by omega
    have hder_deg : (Polynomial.derivative^[r] f_y).natDegree = 0 := by
      have hle : ∀ t : Nat, (Polynomial.derivative^[t] f_y).natDegree ≤ f_y.natDegree - t := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
            rw [Function.iterate_succ_apply']
            by_cases hz : (Polynomial.derivative^[t] f_y).natDegree = 0
            · rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C]; simp
            · have := Polynomial.natDegree_derivative_lt hz; omega
      have := hle r; omega
    rw [Function.iterate_succ_apply', Polynomial.eq_C_of_natDegree_eq_zero hder_deg,
      Polynomial.derivative_C, Polynomial.eval_zero] at hr1
    exact hr1 rfl
  let g_y := Polynomial.derivative^[r] f_y
  have hder_nz : g_y.derivative.eval p ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative r f_y]; exact hr1
  obtain ⟨x₀, _, hx₀⟩ := schwartz_zippel_charZero_exists hder_nz
  refine ⟨r + 1, x₀, by omega, by dsimp only [f_y] at hr_lt; omega, hr0, hx₀, ?_, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    have hmap : (g_y.map (shiftHom x₀).toRingHom).eval (shiftHom x₀ p) = shiftHom x₀ (g_y.eval p) := by
      rw [Polynomial.eval_map]; exact (Polynomial.hom_eval₂ g_y (RingHom.id _) (shiftHom x₀).toRingHom p).symm
    change (g_y.map (shiftHom x₀).toRingHom).eval (shiftHom x₀ p) = 0
    rw [hmap, hr0, map_zero]
  · rw [Nat.add_sub_cancel]
    have hder_map : (g_y.map (shiftHom x₀).toRingHom).derivative =
        g_y.derivative.map (shiftHom x₀).toRingHom := Polynomial.derivative_map _ _
    have hmap : (g_y.derivative.map (shiftHom x₀).toRingHom).eval (shiftHom x₀ p) =
        shiftHom x₀ (g_y.derivative.eval p) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ g_y.derivative (RingHom.id _) (shiftHom x₀).toRingHom p).symm
    change MvPolynomial.eval 0 ((g_y.map (shiftHom x₀).toRingHom).derivative.eval (shiftHom x₀ p)) =
      MvPolynomial.eval x₀ (g_y.derivative.eval p)
    rw [hder_map, hmap]
    have hev0 : ∀ u : MvPolynomial (Fin n) F, MvPolynomial.eval 0 (shiftHom x₀ u) = MvPolynomial.eval x₀ u :=
      fun u => by
        induction u using MvPolynomial.induction_on with
        | C r => simp [shiftHom]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a k ha =>
            rw [map_mul, map_mul, map_mul, ha]
            simp [shiftHom]
    exact hev0 (g_y.derivative.eval p)
  · rw [Nat.add_sub_cancel]
    have hder_map : (g_y.map (shiftHom x₀).toRingHom).derivative =
        g_y.derivative.map (shiftHom x₀).toRingHom := Polynomial.derivative_map _ _
    have hmap : (g_y.derivative.map (shiftHom x₀).toRingHom).eval (shiftHom x₀ p) =
        shiftHom x₀ (g_y.derivative.eval p) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ g_y.derivative (RingHom.id _) (shiftHom x₀).toRingHom p).symm
    change MvPolynomial.eval 0 ((g_y.map (shiftHom x₀).toRingHom).derivative.eval (shiftHom x₀ p)) ≠ 0
    rw [hder_map, hmap]
    have hev0 : ∀ u : MvPolynomial (Fin n) F, MvPolynomial.eval 0 (shiftHom x₀ u) = MvPolynomial.eval x₀ u :=
      fun u => by
        induction u using MvPolynomial.induction_on with
        | C r => simp [shiftHom]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a k ha =>
            rw [map_mul, map_mul, map_mul, ha]
            simp [shiftHom]
    rw [hev0 (g_y.derivative.eval p)]; exact hx₀

/-- **Positive-Characteristic Breakdown & Multiplicity-2 Failure Witness (`jan10_pos_char_breakdown_witness`):**
1. Over `ZMod p` (`p` prime), `f(y, X) = (y - X_0)^p` is nonzero with root `X_0`, yet `∂_y f = 0`
   identically (no iterated `y`-derivative yields a simple root!).
2. Over `[Field F] [CharZero F]`, `f₂(y, X) = (y - X_0)^2` has root `X_0` with `(∂_y f₂)(X_0) = 0`
   everywhere (so unreduced Newton fails), whereas `(∂_y^2 f₂)(X_0) = 2 ≠ 0` after one reduction. -/
theorem jan10_pos_char_breakdown_witness :
    (∀ (p : Nat) [Fact p.Prime],
      let x : MvPolynomial (Fin 1) (ZMod p) := MvPolynomial.X 0
      let f : Polynomial (MvPolynomial (Fin 1) (ZMod p)) := (Polynomial.X - Polynomial.C x) ^ p
      f ≠ 0 ∧ f.eval x = 0 ∧ Polynomial.derivative f = 0) ∧
    (∀ (F : Type) [Field F] [CharZero F],
      let x : MvPolynomial (Fin 1) F := MvPolynomial.X 0
      let f₂ : Polynomial (MvPolynomial (Fin 1) F) := (Polynomial.X - Polynomial.C x) ^ 2
      f₂.eval x = 0 ∧ f₂.derivative.eval x = 0 ∧
      (Polynomial.derivative^[1] f₂).eval x = 0 ∧
      (Polynomial.derivative^[1] f₂).derivative.eval x = 2 ∧
      (Polynomial.derivative^[1] f₂).derivative.eval x ≠ 0) := by
  constructor
  · intro p hp x f
    have hp_pos : 0 < p := hp.out.pos
    have hmonic : f.Monic := (Polynomial.monic_X_sub_C x).pow p
    refine ⟨hmonic.ne_zero, by simp [f, zero_pow (Nat.ne_of_gt hp_pos)], ?_⟩
    dsimp only [f]
    rw [Polynomial.derivative_pow]
    have hp0 : Polynomial.C ((p : Nat) : MvPolynomial (Fin 1) (ZMod p)) = 0 := by
      have hz : ((p : Nat) : ZMod p) = 0 := ZMod.natCast_self p
      have hmv : ((p : Nat) : MvPolynomial (Fin 1) (ZMod p)) = 0 := by
        rw [← map_natCast (MvPolynomial.C (R := ZMod p) (σ := Fin 1)) p, hz, map_zero]
      rw [hmv, map_zero]
    rw [hp0, zero_mul, zero_mul]
  · intro F _ _ x f₂
    have hd1 : Polynomial.derivative f₂ = 2 * (Polynomial.X - Polynomial.C x) := by
      dsimp only [f₂]
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one]
      simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    have hd2 : (Polynomial.derivative^[1] f₂).derivative = 2 := by
      rw [Function.iterate_one, hd1, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
        zero_mul, zero_add, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one]
    refine ⟨by simp [f₂], by rw [hd1]; simp, by rw [Function.iterate_one, hd1]; simp,
      by rw [hd2]; simp, ?_⟩
    rw [hd2]; simp

end KaltofenSingerAndMultiplicity

/-! ## Section 4: `Theorem 2` Discrete Newton Circuit Root Compiler & `VP` Root Closure -/

section DiscreteNewtonCompilerAndVPClosure

private def emitHomogGadgetGates {F : Type} [CommRing F] {n d : Nat}
    (G : UnivarMulGadget F d) (hy : Fin (d + 1) → Nat) (zWires : Fin n → Nat) :
    List (AlgGate F (n + 1)) → AlgBuilder F n → List (Fin (d + 1) → Nat) →
      AlgBuilder F n × List (Fin (d + 1) → Nat)
  | [], b, vecs => (b, vecs)
  | g :: gs, b, vecs =>
      let zvec : Fin (d + 1) → Nat := fun _ => 0
      let step : AlgBuilder F n × (Fin (d + 1) → Nat) := match g with
        | .const r =>
            let s1 := b.emitConst r
            (s1.1, fun j => if j.val = 0 then s1.2 else 0)
        | .var v =>
            Fin.cases (b, hy)
              (fun i => (b, fun j => if j.val = 1 then zWires i else 0)) v
        | .add i j => emitVecAdd b (vecs.getD i zvec) (vecs.getD j zvec)
        | .mul i j => G.emit b (vecs.getD i zvec) (vecs.getD j zvec)
      emitHomogGadgetGates G hy zWires gs step.1 (vecs ++ [step.2])

private theorem emitHomogGadgetGates_spec {F : Type} [CommRing F] {n d : Nat}
    (G : UnivarMulGadget F d) (yPoly : MvPolynomial (Fin n) F)
    (hy : Fin (d + 1) → Nat) (zWires : Fin n → Nat) :
    ∀ (gs : List (AlgGate F (n + 1))) (b : AlgBuilder F n)
      (vecs : List (Fin (d + 1) → Nat)) (vals : List (MvPolynomial (Fin n) F)),
      b.Seeded →
      (∀ k : Fin (d + 1), hy k < b.gates.length) →
      (∀ k : Fin (d + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hy k) = homogComp k.val yPoly) →
      (∀ k : Fin (d + 1), b.wireDeg (hy k) ≤ k.val) →
      (∀ j : Fin n, zWires j < b.gates.length) →
      (∀ j : Fin n, b.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j) →
      (∀ j : Fin n, b.wireDeg (zWires j) ≤ 1) →
      vecs.length = vals.length →
      (∀ idx (k : Fin (d + 1)), (vecs.getD idx (fun _ => 0)) k < b.gates.length) →
      (∀ idx (k : Fin (d + 1)),
        b.evalWire MvPolynomial.C MvPolynomial.X ((vecs.getD idx (fun _ => 0)) k) =
          homogComp k.val (vals.getD idx 0)) →
      (∀ idx (k : Fin (d + 1)), b.wireDeg ((vecs.getD idx (fun _ => 0)) k) ≤ k.val) →
      let res := emitHomogGadgetGates G hy zWires gs b vecs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + gs.length * (G.gateBound + d + 2) ∧
      (∀ idx (k : Fin (d + 1)), (res.2.getD idx (fun _ => 0)) k < res.1.gates.length) ∧
      (∀ idx (k : Fin (d + 1)),
        res.1.evalWire MvPolynomial.C MvPolynomial.X ((res.2.getD idx (fun _ => 0)) k) =
          homogComp k.val
            ((evalAlgGates MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) vals gs).getD idx 0)) ∧
      (∀ idx (k : Fin (d + 1)), res.1.wireDeg ((res.2.getD idx (fun _ => 0)) k) ≤ k.val)
  | [], b, vecs, vals, _, _, _, _, _, _, _, _, hlt, hev, hdeg =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitHomogGadgetGates], hlt, hev, hdeg⟩
  | g :: gs, b, vecs, vals, hs, hylt, hyev, hydeg, hzlt, hzev, hzdeg, hlen, hlt, hev, hdeg => by
      have hb0 := hs.base_wires MvPolynomial.C MvPolynomial.X
      let newVal := evalAlgGate MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) vals g
      let zvec : Fin (d + 1) → Nat := fun _ => 0
      let step : AlgBuilder F n × (Fin (d + 1) → Nat) := match g with
        | .const r =>
            let s1 := b.emitConst r
            (s1.1, fun j => if j.val = 0 then s1.2 else 0)
        | .var v =>
            Fin.cases (b, hy)
              (fun i => (b, fun j => if j.val = 1 then zWires i else 0)) v
        | .add i j => emitVecAdd b (vecs.getD i zvec) (vecs.getD j zvec)
        | .mul i j => G.emit b (vecs.getD i zvec) (vecs.getD j zvec)
      have hstep : b.IsPrefix step.1 ∧
          step.1.gates.length ≤ b.gates.length + (G.gateBound + d + 2) ∧
          (∀ k : Fin (d + 1), step.2 k < step.1.gates.length) ∧
          (∀ k : Fin (d + 1),
            step.1.evalWire MvPolynomial.C MvPolynomial.X (step.2 k) = homogComp k.val newVal) ∧
          (∀ k : Fin (d + 1), step.1.wireDeg (step.2 k) ≤ k.val) := by
        cases g with
        | const r =>
            dsimp only [step, newVal, evalAlgGate]
            have hc := b.emitConst_spec r MvPolynomial.C MvPolynomial.X
            have hb0' := (hs.mono hc.1).base_wires MvPolynomial.C MvPolynomial.X
            refine ⟨hc.1, by rw [hc.2.1]; omega, fun k => by split_ifs; exact hc.2.2.1; omega,
              fun k => ?_, fun k => ?_⟩
            · rw [homogComp_C]; split_ifs with hk0
              · exact hc.2.2.2.1
              · exact hb0'.2.1
            · split_ifs
              · rw [hc.2.2.2.2]; exact Nat.zero_le _
              · rw [hb0'.2.2.2.2.1]; exact Nat.zero_le _
        | var v =>
            dsimp only [step, newVal, evalAlgGate]
            refine Fin.cases ?_ (fun i => ?_) v
            · simp only [Fin.cases_zero, Fin.cons_zero]
              exact ⟨AlgBuilder.IsPrefix.refl b, by omega, hylt, hyev, hydeg⟩
            · simp only [Fin.cases_succ, Fin.cons_succ]
              refine ⟨AlgBuilder.IsPrefix.refl b, by omega, fun k => by
                split_ifs; exact hzlt i; omega, fun k => ?_, fun k => ?_⟩
              · rw [homogComp_X]; split_ifs with hk1
                · exact hzev i
                · exact hb0.2.1
              · split_ifs with hk1
                · rw [hk1]; exact hzdeg i
                · rw [hb0.2.2.2.2.1]; exact Nat.zero_le _
        | add i j =>
            dsimp only [step, newVal, evalAlgGate]
            have ha := emitVecAdd_spec b (vecs.getD i zvec) (vecs.getD j zvec) (hlt i) (hlt j)
            refine ⟨ha.1, by rw [ha.2.1]; omega, ha.2.2.1,
              fun k => by rw [ha.2.2.2.1 k, hev i k, hev j k, homogComp_add],
              fun k => by rw [ha.2.2.2.2 k]; exact max_le (hdeg i k) (hdeg j k)⟩
        | mul i j =>
            dsimp only [step, newVal, evalAlgGate]
            have hm := G.spec b hs (vecs.getD i zvec) (vecs.getD j zvec) (hlt i) (hlt j)
            refine ⟨hm.1, by have := hm.2.1; omega, hm.2.2.1,
              fun k => ?_, fun k => hm.2.2.2.2 k (hdeg i) (hdeg j)⟩
            rw [hm.2.2.2.1 k, homogComp_mul, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hev i ⟨r.val, by omega⟩, hev j ⟨k.val - r.val, by omega⟩]
      have hb_st := (hs.mono hstep.1).base_wires MvPolynomial.C MvPolynomial.X
      have hih := emitHomogGadgetGates_spec G yPoly hy zWires gs step.1 (vecs ++ [step.2])
        (vals ++ [newVal]) (hs.mono hstep.1)
        (fun k => Nat.lt_of_lt_of_le (hylt k) hstep.1.length_le)
        (fun k => by rw [hstep.1.evalWire_eq (hylt k)]; exact hyev k)
        (fun k => by rw [hstep.1.wireDeg_eq (hylt k)]; exact hydeg k)
        (fun j => Nat.lt_of_lt_of_le (hzlt j) hstep.1.length_le)
        (fun j => by rw [hstep.1.evalWire_eq (hzlt j)]; exact hzev j)
        (fun j => by rw [hstep.1.wireDeg_eq (hzlt j)]; exact hzdeg j)
        (by simp [hlen])
        (fun idx k => by
          rw [getD_append_snoc]; split_ifs
          · exact Nat.lt_of_lt_of_le (hlt idx k) hstep.1.length_le
          · exact hstep.2.2.1 k
          · dsimp only; have := hb_st.1; omega)
        (fun idx k => by
          rw [getD_append_snoc, getD_append_snoc, hlen]; split_ifs
          · rw [hstep.1.evalWire_eq (hlt idx k), hev idx k]
          · exact hstep.2.2.2.1 k
          · rw [hb_st.2.1, homogComp_zero])
        (fun idx k => by
          rw [getD_append_snoc]; split_ifs
          · rw [hstep.1.wireDeg_eq (hlt idx k)]; exact hdeg idx k
          · exact hstep.2.2.2.2 k
          · rw [hb_st.2.2.2.2.1]; exact Nat.zero_le _)
      refine ⟨hstep.1.trans hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      have h1 := hstep.2.1; have h2 := hih.2.1
      change (emitHomogGadgetGates G hy zWires gs step.1 (vecs ++ [step.2])).1.gates.length ≤ _
      rw [List.length_cons, Nat.succ_mul]; omega

private def emitHomogEmbedGadget {F : Type} [CommRing F] {n d : Nat}
    (G : UnivarMulGadget F d) (b : AlgBuilder F n) (Q : AlgCircuit F (n + 1))
    (hy : Fin (d + 1) → Nat) (zWires : Fin n → Nat) :
    AlgBuilder F n × (Fin (d + 1) → Nat) :=
  let res := emitHomogGadgetGates G hy zWires Q.gates b []
  (res.1, res.2.getD Q.out (fun _ => 0))

private theorem emitHomogEmbedGadget_spec {F : Type} [CommRing F] {n d : Nat}
    (G : UnivarMulGadget F d) {b : AlgBuilder F n} (hs : b.Seeded)
    (Q : AlgCircuit F (n + 1)) (yPoly : MvPolynomial (Fin n) F)
    (hy : Fin (d + 1) → Nat) (zWires : Fin n → Nat)
    (hylt : ∀ k : Fin (d + 1), hy k < b.gates.length)
    (hyev : ∀ k : Fin (d + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hy k) = homogComp k.val yPoly)
    (hydeg : ∀ k : Fin (d + 1), b.wireDeg (hy k) ≤ k.val)
    (hzlt : ∀ j : Fin n, zWires j < b.gates.length)
    (hzev : ∀ j : Fin n, b.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j)
    (hzdeg : ∀ j : Fin n, b.wireDeg (zWires j) ≤ 1) :
    let res := emitHomogEmbedGadget G b Q hy zWires
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + Q.numGates * (G.gateBound + d + 2) ∧
    (∀ k : Fin (d + 1), res.2 k < res.1.gates.length) ∧
    (∀ k : Fin (d + 1),
      res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 k) =
        homogComp k.val ((MvPolynomial.finSuccEquiv F n Q.toMvPoly).eval yPoly)) ∧
    (∀ k : Fin (d + 1), res.1.wireDeg (res.2 k) ≤ k.val) := by
  have hb0 := hs.base_wires MvPolynomial.C MvPolynomial.X
  have hmain := emitHomogGadgetGates_spec G yPoly hy zWires Q.gates b [] [] hs
    hylt hyev hydeg hzlt hzev hzdeg rfl
    (fun _ _ => by simp only [List.getD_nil]; have := hb0.1; omega)
    (fun _ _ => by simp only [List.getD_nil, hb0.2.1, homogComp_zero])
    (fun _ _ => by simp only [List.getD_nil, hb0.2.2.2.2.1]; exact Nat.zero_le _)
  have heval_eq : (evalAlgGates MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) [] Q.gates).getD Q.out 0 =
      (MvPolynomial.finSuccEquiv F n Q.toMvPoly).eval yPoly := by
    change Q.evalHom MvPolynomial.C (Fin.cons yPoly MvPolynomial.X) = _
    rw [← Q.eval₂Hom_toMvPoly]
    have haux : ∀ P : MvPolynomial (Fin (n + 1)) F,
        (MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons yPoly MvPolynomial.X)) P =
        (MvPolynomial.finSuccEquiv F n P).eval yPoly := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c =>
          simp only [MvPolynomial.eval₂Hom_C]
          have hC : MvPolynomial.finSuccEquiv F n (MvPolynomial.C c) =
              Polynomial.C (MvPolynomial.C c) := by
            simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
              (MvPolynomial.finSuccEquiv F n).commutes c
          rw [hC, Polynomial.eval_C]
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.eval_add, ih₁, ih₂]
      | mul_X p v ih =>
          rw [map_mul, map_mul, Polynomial.eval_mul, ih]; congr 1
          refine Fin.cases (by simp [MvPolynomial.finSuccEquiv_X_zero])
            (fun j => by simp [MvPolynomial.finSuccEquiv_X_succ]) v
    exact haux Q.toMvPoly
  dsimp only [emitHomogEmbedGadget]
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1 Q.out, fun k => ?_, hmain.2.2.2.2 Q.out⟩
  rw [hmain.2.2.2.1 Q.out k, heval_eq]

private def emitDiscreteNewtonSteps {F : Type} [CommRing F] {n d : Nat}
    (G : UnivarMulGadget F d) (Q : AlgCircuit F (n + 1))
    (negInvWire : Nat) (zWires : Fin n → Nat) :
    (k : Nat) → k ≤ d → AlgBuilder F n → (Fin (d + 1) → Nat) →
      AlgBuilder F n × (Fin (d + 1) → Nat)
  | 0, _, b, hy => (b, hy)
  | k + 1, hk, b, hy =>
      let prev := emitDiscreteNewtonSteps G Q negInvWire zWires k (Nat.le_of_succ_le hk) b hy
      let sQ := emitHomogEmbedGadget G prev.1 Q prev.2 zWires
      let wNew := sQ.1.emitMul negInvWire (sQ.2 ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      let hyNext : Fin (d + 1) → Nat := fun j => if j.val = k + 1 then wNew.2 else prev.2 j
      (wNew.1, hyNext)

private theorem emitDiscreteNewtonSteps_spec {F : Type} [Field F] {n d : Nat}
    (G : UnivarMulGadget F d) (Q : AlgCircuit F (n + 1)) (p : MvPolynomial (Fin n) F)
    (negInvWire : Nat) (zWires : Fin n → Nat)
    (hroot : (MvPolynomial.finSuccEquiv F n Q.toMvPoly).eval p = 0)
    (hξ₀ : MvPolynomial.eval 0 ((MvPolynomial.finSuccEquiv F n Q.toMvPoly).derivative.eval p) ≠ 0) :
    ∀ (k : Nat) (hk : k ≤ d) (b : AlgBuilder F n) (hy : Fin (d + 1) → Nat),
      b.Seeded →
      negInvWire < b.gates.length →
      b.evalWire MvPolynomial.C MvPolynomial.X negInvWire =
        MvPolynomial.C (- (MvPolynomial.eval 0
          ((MvPolynomial.finSuccEquiv F n Q.toMvPoly).derivative.eval p))⁻¹) →
      b.wireDeg negInvWire = 0 →
      (∀ j : Fin n, zWires j < b.gates.length) →
      (∀ j : Fin n, b.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j) →
      (∀ j : Fin n, b.wireDeg (zWires j) ≤ 1) →
      (∀ j : Fin (d + 1), hy j < b.gates.length) →
      (∀ j : Fin (d + 1), b.evalWire MvPolynomial.C MvPolynomial.X (hy j) = homogComp j.val (truncLe 0 p)) →
      (∀ j : Fin (d + 1), b.wireDeg (hy j) ≤ j.val) →
      let res := emitDiscreteNewtonSteps G Q negInvWire zWires k hk b hy
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + k * (Q.numGates * (G.gateBound + d + 2) + 1) ∧
      (∀ j : Fin (d + 1), res.2 j < res.1.gates.length) ∧
      (∀ j : Fin (d + 1),
        res.1.evalWire MvPolynomial.C MvPolynomial.X (res.2 j) = homogComp j.val (truncLe k p)) ∧
      (∀ j : Fin (d + 1), res.1.wireDeg (res.2 j) ≤ j.val)
  | 0, _, b, hy, _, _, _, _, _, _, _, hylt, hyev, hydeg =>
      ⟨AlgBuilder.IsPrefix.refl b, by simp [emitDiscreteNewtonSteps], hylt, hyev, hydeg⟩
  | k + 1, hk, b, hy, hs, hclt, hcev, hcdeg, hzlt, hzev, hzdeg, hylt, hyev, hydeg => by
      have ih := emitDiscreteNewtonSteps_spec G Q p negInvWire zWires hroot hξ₀
        k (Nat.le_of_succ_le hk) b hy hs hclt hcev hcdeg hzlt hzev hzdeg hylt hyev hydeg
      set prev := emitDiscreteNewtonSteps G Q negInvWire zWires k (Nat.le_of_succ_le hk) b hy
      have hQ := emitHomogEmbedGadget_spec G (hs.mono ih.1) Q (truncLe k p) prev.2 zWires
        ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
        (fun j => Nat.lt_of_lt_of_le (hzlt j) ih.1.length_le)
        (fun j => by rw [ih.1.evalWire_eq (hzlt j)]; exact hzev j)
        (fun j => by rw [ih.1.wireDeg_eq (hzlt j)]; exact hzdeg j)
      set sQ := emitHomogEmbedGadget G prev.1 Q prev.2 zWires
      have hm := sQ.1.emitMul_spec negInvWire (sQ.2 ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        MvPolynomial.C MvPolynomial.X
      set wNew := sQ.1.emitMul negInvWire (sQ.2 ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      have hpre1 : b.IsPrefix sQ.1 := ih.1.trans hQ.1
      have hpre2 : prev.1.IsPrefix wNew.1 := hQ.1.trans hm.1
      have hdef : emitDiscreteNewtonSteps G Q negInvWire zWires (k + 1) hk b hy =
          (wNew.1, fun j => if j.val = k + 1 then wNew.2 else prev.2 j) := rfl
      rw [hdef]; dsimp only
      refine ⟨ih.1.trans hpre2, ?_, ?_, ?_, ?_⟩
      · have h1 := ih.2.1; have h2 := hQ.2.1; have h3 := hm.2.1
        rw [Nat.succ_mul]; omega
      · intro j; split_ifs
        · exact hm.2.2.1
        · exact Nat.lt_of_lt_of_le (ih.2.2.1 j) hpre2.length_le
      · intro j; split_ifs with hj
        · rw [hm.2.2.2.1, hpre1.evalWire_eq hclt, hcev, hQ.2.2.2.1 ⟨k + 1, Nat.lt_succ_of_le hk⟩]
          have hlem := (jan10_lem13_discrete_newton_step
            (MvPolynomial.finSuccEquiv F n Q.toMvPoly) p hroot hξ₀ k).2.1
          simp only [homogComp_truncLe, hj, le_refl, ↓reduceIte, hlem, map_neg]
        · rw [hpre2.evalWire_eq (ih.2.2.1 j), ih.2.2.2.1 j, homogComp_truncLe, homogComp_truncLe]
          by_cases hjk : j.val ≤ k
          · simp only [hjk, show j.val ≤ k + 1 by omega, ↓reduceIte]
          · simp only [hjk, show ¬ (j.val ≤ k + 1) by omega, ↓reduceIte]
      · intro j; split_ifs with hj
        · rw [hm.2.2.2.2, hpre1.wireDeg_eq hclt, hcdeg, Nat.zero_add, hj]
          exact hQ.2.2.2.2 ⟨k + 1, Nat.lt_succ_of_le hk⟩
        · rw [hpre2.wireDeg_eq (ih.2.2.1 j)]; exact ih.2.2.2.2 j

/-- **Simple-Root Discrete Newton `AlgCircuit` Compiler (`jan10_thm2_simple_root_newton_circuit`):**
Given `Q : AlgCircuit F (n + 1)` vanishing at `p : MvPolynomial (Fin n) F` with
`(∂_y Q)(p, X)(0) ≠ 0`, compiles `p` via `p.totalDegree` iterations of `Lemma 13` using any
`UnivarMulGadget F p.totalDegree` in `O(M(deg p) * deg(p) * s + n)` gates and
`formalDegree ≤ p.totalDegree`. -/
theorem jan10_thm2_simple_root_newton_circuit {F : Type} [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (Q : AlgCircuit F (n + 1))
    (Gd : UnivarMulGadget F p.totalDegree)
    (hroot : (MvPolynomial.finSuccEquiv F n Q.toMvPoly).eval p = 0)
    (hξ₀ : MvPolynomial.eval 0 ((MvPolynomial.finSuccEquiv F n Q.toMvPoly).derivative.eval p) ≠ 0) :
    ∃ C_p : AlgCircuit F n,
      C_p.toMvPoly = p ∧
      C_p.formalDegree ≤ p.totalDegree ∧
      C_p.numGates ≤
        p.totalDegree * (Q.numGates * (Gd.gateBound + p.totalDegree + 2) + 1) +
          p.totalDegree + n + 6 := by
  let d := p.totalDegree
  let ξ₀ := MvPolynomial.eval 0 ((MvPolynomial.finSuccEquiv F n Q.toMvPoly).derivative.eval p)
  let b0 := AlgBuilder.init F n
  have hinit := AlgBuilder.init_seeded F n
  let sc := b0.emitConst (- ξ₀⁻¹)
  have hsc := b0.emitConst_spec (- ξ₀⁻¹) MvPolynomial.C MvPolynomial.X
  let sp0 := sc.1.emitConst (MvPolynomial.eval 0 p)
  have hsp0 := sc.1.emitConst_spec (MvPolynomial.eval 0 p) MvPolynomial.C MvPolynomial.X
  let sv := emitAllVars sp0.1 (List.finRange n)
  have hsv := emitAllVars_spec (List.finRange n) sp0.1
  have hlenV : sv.2.length = n := by rw [hsv.2.2.1, List.length_finRange]
  let zWires : Fin n → Nat := fun j => sv.2.getD j.val 0
  have hzlt : ∀ j : Fin n, zWires j < sv.1.gates.length := fun j => by
    have hlt : j.val < sv.2.length := hlenV.symm ▸ j.isLt
    have hget : zWires j = sv.2[j.val]'hlt := by
      simp only [zWires, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget]; exact hsv.2.2.2.1 _ (List.getElem_mem hlt)
  have hzev : ∀ j : Fin n, sv.1.evalWire MvPolynomial.C MvPolynomial.X (zWires j) = MvPolynomial.X j := fun j => by
    have h1 := (hsv.2.2.2.2 j.val (by rw [List.length_finRange]; exact j.isLt)).1
    simpa [zWires, List.getElem_finRange] using h1
  have hzdeg : ∀ j : Fin n, sv.1.wireDeg (zWires j) ≤ 1 := fun j => by
    have h1 := (hsv.2.2.2.2 j.val (by rw [List.length_finRange]; exact j.isLt)).2
    simpa [zWires, List.getElem_finRange] using le_of_eq h1
  have hs_sv := ((hinit.1.mono hsc.1).mono hsp0.1).mono hsv.1
  have hb0 := hs_sv.base_wires MvPolynomial.C MvPolynomial.X
  let hy0 : Fin (d + 1) → Nat := fun j => if j.val = 0 then sp0.2 else 0
  have hsteps := emitDiscreteNewtonSteps_spec Gd Q p sc.2 zWires hroot hξ₀ d (le_refl d) sv.1 hy0
    hs_sv
    (Nat.lt_of_lt_of_le hsc.2.2.1 (hsp0.1.trans hsv.1).length_le)
    (by rw [(hsp0.1.trans hsv.1).evalWire_eq hsc.2.2.1]; exact hsc.2.2.2.1)
    (by rw [(hsp0.1.trans hsv.1).wireDeg_eq hsc.2.2.1]; exact hsc.2.2.2.2)
    hzlt hzev hzdeg
    (fun j => by
      dsimp only [hy0]; split_ifs
      · exact Nat.lt_of_lt_of_le hsp0.2.2.1 hsv.1.length_le
      · dsimp only [sv]; have := hb0.1; omega)
    (fun j => by
      dsimp only [hy0]; rw [homogComp_truncLe]; split_ifs with hj0 hle
      · rw [hsv.1.evalWire_eq hsp0.2.2.1, hsp0.2.2.2.1, hj0, homogComp_zero_eq_C_coeff_zero,
          coeff_zero_eq_eval_zero]
      · omega
      · omega
      · exact hb0.2.1)
    (fun j => by
      dsimp only [hy0]; split_ifs
      · rw [hsv.1.wireDeg_eq hsp0.2.2.1, hsp0.2.2.2.2]; exact Nat.zero_le _
      · rw [hb0.2.2.2.2.1]; exact Nat.zero_le _)
  set st := emitDiscreteNewtonSteps Gd Q sc.2 zWires d (le_refl d) sv.1 hy0
  let outList : List Nat := (List.finRange (d + 1)).map st.2
  have hout := AlgBuilder.emitSum_spec outList (hs_sv.mono hsteps.1)
    (fun w hw => by rcases List.mem_map.mp hw with ⟨j, _, rfl⟩; exact hsteps.2.2.1 j)
    MvPolynomial.C MvPolynomial.X
  set sOut := st.1.emitSum outList
  refine ⟨sOut.1.toCircuit sOut.2, ?_, ?_, ?_⟩
  · change sOut.1.evalWire MvPolynomial.C MvPolynomial.X sOut.2 = p
    rw [hout.2.2.2.1]
    have hmap : outList.map (st.1.evalWire MvPolynomial.C MvPolynomial.X) =
        (List.finRange (d + 1)).map (fun j : Fin (d + 1) => homogComp j.val p) := by
      dsimp only [outList]; rw [List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, hsteps.2.2.2.1 j, homogComp_truncLe,
        show j.val ≤ d from Nat.lt_succ_iff.mp j.isLt, ↓reduceIte]
    rw [hmap, ← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun j => homogComp j p) (d + 1)]
    exact sum_homogComp_range_eq (le_refl d)
  · change sOut.1.wireDeg sOut.2 ≤ d
    refine hout.2.2.2.2 d fun w hw => ?_
    rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
    exact le_trans (hsteps.2.2.2.2 j) (Nat.lt_succ_iff.mp j.isLt)
  · change sOut.1.gates.length ≤ _
    have h1 : sOut.1.gates.length = st.1.gates.length + (d + 1) := by
      simpa [sOut, outList] using hout.2.1
    have h2 : st.1.gates.length ≤ sv.1.gates.length + d * (Q.numGates * (Gd.gateBound + d + 2) + 1) :=
      hsteps.2.1
    have h3 : sv.1.gates.length = sp0.1.gates.length + n := by simpa [sv] using hsv.2.1
    have h4 : sp0.1.gates.length = sc.1.gates.length + 1 := hsp0.2.1
    have h5 : sc.1.gates.length = b0.gates.length + 1 := hsc.2.1
    have h6 : b0.gates.length = 3 := hinit.2
    dsimp only [d] at h1 h2 ⊢; omega

/-- **`Theorem 2` Arbitrary-Multiplicity Discrete Newton Root Extraction
(`jan10_thm2_discrete_newton_circuit_root`):**
Over `[Field F] [CharZero F] [DecidableEq F]`, for ANY circuit `C_f : AlgCircuit F (n + 1)` with
`C_f.toMvPoly ≠ 0` and `(finSuccEquiv F n C_f.toMvPoly).eval p = 0`, given ANY multiplication gadget
family `Gm` (for multiplicity reduction `m - 1`) and `Gd` (for degree `p.totalDegree`), constructs
`C_p : AlgCircuit F n` computing `p` with `C_p.formalDegree ≤ p.totalDegree` and gate count
`O(M(m) * M(deg p) * deg(p) * (C_f.numGates + n))` — independent of `C_f.formalDegree`. -/
theorem jan10_thm2_discrete_newton_circuit_root {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n : Nat} (p : MvPolynomial (Fin n) F) (C_f : AlgCircuit F (n + 1))
    (hf : C_f.toMvPoly ≠ 0)
    (hroot : (MvPolynomial.finSuccEquiv F n C_f.toMvPoly).eval p = 0)
    (M_mul : (d : Nat) → UnivarMulGadget F d) :
    ∃ (m : Nat) (C_p : AlgCircuit F n),
      1 ≤ m ∧ m ≤ (MvPolynomial.finSuccEquiv F n C_f.toMvPoly).natDegree ∧
      C_p.toMvPoly = p ∧
      C_p.formalDegree ≤ p.totalDegree ∧
      C_p.size ≤
        p.totalDegree *
          ((C_f.numGates * ((M_mul (m - 1)).gateBound + m + 1) + 4 * n + 10) *
            ((M_mul p.totalDegree).gateBound + p.totalDegree + 2) + 1) +
          p.totalDegree + 4 * n + 10 := by
  obtain ⟨m, x₀, hm1, hm_le, _, _, hq_root, _, hq_der⟩ :=
    jan10_multiplicity_reduction_and_shift C_f.toMvPoly p hf hroot
  let C_g := jan10DerivYCircuit (m - 1) (M_mul (m - 1)) C_f
  have hCg := jan10_thm4_kaltofen_singer_y_deriv (m - 1) (M_mul (m - 1)) C_f
  let C_h := shiftZCircuitRec x₀ C_g
  have hCh := shiftZCircuitRec_spec x₀ C_g
  let q := shiftHom x₀ p
  have hq_deg : q.totalDegree ≤ p.totalDegree := by
    unfold q shiftHom
    have h1 := totalDegree_bind₁_le (fun k : Fin n => MvPolynomial.X k + MvPolynomial.C (x₀ k)) 1
      (fun k => le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; omega))) p
    simpa using h1
  have hCh_eq : MvPolynomial.finSuccEquiv F n C_h.toMvPoly =
      (Polynomial.derivative^[m - 1] (MvPolynomial.finSuccEquiv F n C_f.toMvPoly)).map
        (shiftHom x₀).toRingHom := by
    dsimp only [C_h, C_g]; rw [hCh.1, hCg.1]; rfl
  -- Pad `M_mul p.totalDegree` to `q.totalDegree` via degree restriction (`q.totalDegree ≤ p.totalDegree`)
  let Gq : UnivarMulGadget F q.totalDegree :=
    { gateBound := (M_mul p.totalDegree).gateBound
      emit := fun b v₁ v₂ =>
        let ext₁ : Fin (p.totalDegree + 1) → Nat := fun j =>
          if h : j.val ≤ q.totalDegree then v₁ ⟨j.val, by omega⟩ else 0
        let ext₂ : Fin (p.totalDegree + 1) → Nat := fun j =>
          if h : j.val ≤ q.totalDegree then v₂ ⟨j.val, by omega⟩ else 0
        let res := (M_mul p.totalDegree).emit b ext₁ ext₂
        (res.1, fun k => res.2 ⟨k.val, by omega⟩)
      spec := fun b hs v₁ v₂ hv1 hv2 => by
        have hb0 := hs.base_wires MvPolynomial.C MvPolynomial.X
        let ext₁ : Fin (p.totalDegree + 1) → Nat := fun j =>
          if h : j.val ≤ q.totalDegree then v₁ ⟨j.val, by omega⟩ else 0
        let ext₂ : Fin (p.totalDegree + 1) → Nat := fun j =>
          if h : j.val ≤ q.totalDegree then v₂ ⟨j.val, by omega⟩ else 0
        have hm := (M_mul p.totalDegree).spec b hs ext₁ ext₂
          (fun j => by dsimp only [ext₁]; split_ifs; exact hv1 _; omega)
          (fun j => by dsimp only [ext₂]; split_ifs; exact hv2 _; omega)
        refine ⟨hm.1, hm.2.1, fun k => hm.2.2.1 ⟨k.val, by omega⟩, fun k => ?_, fun k hd1 hd2 => ?_⟩
        · rw [hm.2.2.2.1 ⟨k.val, by omega⟩]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : r.val ≤ k.val := Nat.lt_succ_iff.mp r.isLt
          have h1 : r.val ≤ q.totalDegree := le_trans hr (Nat.lt_succ_iff.mp k.isLt)
          have h2 : k.val - r.val ≤ q.totalDegree := by omega
          simp only [ext₁, ext₂, h1, h2, ↓reduceDIte]
        · exact hm.2.2.2.2 ⟨k.val, by omega⟩
            (fun j => by dsimp only [ext₁]; split_ifs; exact hd1 _; rw [hb0.2.2.2.2.1]; exact Nat.zero_le _)
            (fun j => by dsimp only [ext₂]; split_ifs; exact hd2 _; rw [hb0.2.2.2.2.1]; exact Nat.zero_le _) }
  obtain ⟨C_q, hCq_p, hCq_deg, hCq_sz⟩ :=
    jan10_thm2_simple_root_newton_circuit q C_h Gq (by rw [hCh_eq]; exact hq_root)
      (by rw [hCh_eq]; exact hq_der)
  let C_p := shiftCircuitEll (-x₀) C_q
  have hCp := shiftCircuitEll_spec (-x₀) C_q
  refine ⟨m, C_p, hm1, hm_le, ?_, le_trans hCp.2.2 (le_trans hCq_deg hq_deg), ?_⟩
  · rw [hCp.1, hCq_p]; exact shiftHom_neg_comp x₀ p
  · change C_p.numGates + 1 ≤ _
    rw [hCp.2.1]
    have hCh_sz : C_h.numGates ≤ C_f.numGates * ((M_mul (m - 1)).gateBound + m + 1) + 4 * n + 10 := by
      have hm_eq : (M_mul (m - 1)).gateBound + (m - 1) + 2 =
          (M_mul (m - 1)).gateBound + m + 1 := by omega
      have h1 : C_g.numGates ≤ C_f.numGates * ((M_mul (m - 1)).gateBound + m + 1) + n + 6 := by
        have := hCg.2; rw [hm_eq] at this; exact this
      have h2 : C_h.numGates = C_g.numGates + 3 * n + 4 := hCh.2.1
      omega
    have hinner : C_h.numGates * (Gq.gateBound + q.totalDegree + 2) + 1 ≤
        (C_f.numGates * ((M_mul (m - 1)).gateBound + m + 1) + 4 * n + 10) *
          ((M_mul p.totalDegree).gateBound + p.totalDegree + 2) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hCh_sz (by dsimp [Gq]; omega)) 1
    have hmul := Nat.mul_le_mul hq_deg hinner
    omega

/-- **Unconditional Schoolbook `Theorem 2` (`jan10_thm2_schoolbook`):**
Instantiates `jan10_thm2_discrete_newton_circuit_root` with `schoolbookMulGadget`, giving a clean
polynomial size bound `O(m^2 * (deg p)^3 * (C_f.numGates + n))` independent of `C_f.formalDegree`. -/
theorem jan10_thm2_schoolbook {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n : Nat} (p : MvPolynomial (Fin n) F) (C_f : AlgCircuit F (n + 1))
    (hf : C_f.toMvPoly ≠ 0)
    (hroot : (MvPolynomial.finSuccEquiv F n C_f.toMvPoly).eval p = 0) :
    ∃ (m : Nat) (C_p : AlgCircuit F n),
      1 ≤ m ∧ m ≤ (MvPolynomial.finSuccEquiv F n C_f.toMvPoly).natDegree ∧
      C_p.toMvPoly = p ∧
      C_p.formalDegree ≤ p.totalDegree ∧
      C_p.size ≤
        p.totalDegree *
          ((C_f.numGates * (2 * m ^ 2 + m + 1) + 4 * n + 10) *
            (2 * (p.totalDegree + 1) ^ 2 + p.totalDegree + 2) + 1) +
          p.totalDegree + 4 * n + 10 := by
  obtain ⟨m, C_p, hm1, hm_le, hp, hd, hsz⟩ :=
    jan10_thm2_discrete_newton_circuit_root p C_f hf hroot (schoolbookMulGadget F)
  refine ⟨m, C_p, hm1, hm_le, hp, hd, ?_⟩
  have hmeq : m - 1 + 1 = m := by omega
  simpa only [schoolbookMulGadget, hmeq] using hsz

/-- **Monic Linear-Factor Degree Bound (`root_totalDegree_le_parent`):**
If `f : MvPolynomial (Fin (n + 1)) F` is nonzero over a field `F` and `(finSuccEquiv F n f).eval p = 0`,
then `p.totalDegree ≤ f.totalDegree` and `(finSuccEquiv F n f).natDegree ≤ f.totalDegree`. -/
theorem root_totalDegree_le_parent {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin (n + 1)) F} {p : MvPolynomial (Fin n) F}
    (hf : f ≠ 0) (hroot : (MvPolynomial.finSuccEquiv F n f).eval p = 0) :
    p.totalDegree ≤ f.totalDegree ∧ (MvPolynomial.finSuccEquiv F n f).natDegree ≤ f.totalDegree := by
  have hnd : (MvPolynomial.finSuccEquiv F n f).natDegree ≤ f.totalDegree :=
    le_trans (Nat.le_add_right _ _) (natDegree_add_leadingCoeff_totalDegree_le f)
  refine ⟨?_, hnd⟩
  have hdvd : (Polynomial.X - Polynomial.C p) ∣ MvPolynomial.finSuccEquiv F n f :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨Q, hQ⟩
  let lin : MvPolynomial (Fin (n + 1)) F :=
    (MvPolynomial.finSuccEquiv F n).symm (Polynomial.X - Polynomial.C p)
  let qmv : MvPolynomial (Fin (n + 1)) F := (MvPolynomial.finSuccEquiv F n).symm Q
  have hfac : f = lin * qmv := by
    apply (MvPolynomial.finSuccEquiv F n).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hQ]
  have hlin_ne : lin ≠ 0 := fun h0 => by
    have h1 := congrArg (MvPolynomial.finSuccEquiv F n) h0
    rw [AlgEquiv.apply_symm_apply, map_zero] at h1
    exact (Polynomial.monic_X_sub_C p).ne_zero h1
  have hq_ne : qmv ≠ 0 := fun h0 => hf (by rw [hfac, h0, mul_zero])
  have hdeg_lin : p.totalDegree ≤ lin.totalDegree := by
    have h0 := finSuccEquiv_coeff_totalDegree_add_le lin 0
    have hc0 : (MvPolynomial.finSuccEquiv F n lin).coeff 0 = -p := by
      dsimp only [lin]; rw [AlgEquiv.apply_symm_apply]; simp
    rw [hc0, MvPolynomial.totalDegree_neg, Nat.sub_zero] at h0; exact h0
  have hmul_deg := totalDegree_mul_eq_of_ne_zero hlin_ne hq_ne
  rw [← hfac] at hmul_deg; omega

/-- **`VP_nb` → `VP` Root Closure (`jan10_cor3_algPolySize_root_in_vp`):**
Over `[Field F] [CharZero F] [DecidableEq F]`, if `F_fam ∈ InAlgPolySize F` (unbounded syntactic
degree!) has `P` as a root with polynomially bounded `totalDegree` and polynomially bounded
`y`-degree, then `P ∈ InVP F` (both polynomial size AND polynomial `formalDegree`!). -/
theorem jan10_cor3_algPolySize_root_in_vp {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (P F_fam : PolyFamily F) (hAlg : InAlgPolySize F F_fam)
    (hvars : ∀ n : Nat, F_fam.numVars n = P.numVars n + 1)
    (hF_nz : ∀ n : Nat, familyPoly F_fam n ≠ 0)
    (hroot : ∀ n : Nat,
      (MvPolynomial.finSuccEquiv F (P.numVars n)
        (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).eval (familyPoly P n) = 0)
    (hdeg_poly : IsPolyBounded fun n => (familyPoly P n).totalDegree)
    (hydeg_poly : IsPolyBounded fun n =>
      (MvPolynomial.finSuccEquiv F (P.numVars n)
        (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree) :
    InVP F P := by
  obtain ⟨hFv_poly, C_F, cs, ks, hCsz, hCcomp⟩ := hAlg
  obtain ⟨cV, kV, hV⟩ := hFv_poly
  obtain ⟨cd, kd, hdB⟩ := hdeg_poly
  obtain ⟨cm, km, hmB⟩ := hydeg_poly
  have hPv_poly : IsPolyBounded P.numVars :=
    ⟨cV, kV, fun n => by have := hV n; have := hvars n; omega⟩
  have hex : ∀ n : Nat, ∃ C_p : AlgCircuit F (P.numVars n),
      C_p.ComputesAt P n ∧
      C_p.formalDegree ≤ (familyPoly P n).totalDegree ∧
      C_p.size ≤
        let d := (familyPoly P n).totalDegree
        let m := (MvPolynomial.finSuccEquiv F (P.numVars n)
          (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree
        d * (((C_F n).numGates * (2 * m ^ 2 + m + 1) + 4 * P.numVars n + 10) *
          (2 * (d + 1) ^ 2 + d + 2) + 1) + d + 4 * P.numVars n + 10 := fun n => by
    let C_ren : AlgCircuit F (P.numVars n + 1) := renameCircuitVars (Fin.cast (hvars n)) (C_F n)
    have hren_p : C_ren.toMvPoly = MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n) := by
      have hFmv : (C_F n).toMvPoly = familyPoly F_fam n :=
        (computesAt_iff_toMvPoly_eq F_fam n (C_F n)).mp (hCcomp n)
      rw [(renameCircuitVars_spec (Fin.cast (hvars n)) (C_F n)).1, hFmv]
    have hren_nz : C_ren.toMvPoly ≠ 0 := by
      rw [hren_p]; intro h0
      exact hF_nz n (MvPolynomial.rename_injective (Fin.cast (hvars n))
        (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) (by simpa using h0))
    obtain ⟨m, C_p, _, hm_le, hp, hdeg, hsz⟩ :=
      jan10_thm2_schoolbook (familyPoly P n) C_ren hren_nz (by rw [hren_p]; exact hroot n)
    have hren_ng : C_ren.numGates = (C_F n).numGates := by
      dsimp [C_ren, renameCircuitVars, AlgCircuit.numGates]; simp
    refine ⟨C_p, (computesAt_iff_toMvPoly_eq P n C_p).mpr hp, hdeg, ?_⟩
    rw [hren_ng] at hsz; rw [hren_p] at hm_le
    refine le_trans hsz ?_
    have hm2 : 2 * m ^ 2 + m + 1 ≤
        2 * (MvPolynomial.finSuccEquiv F (P.numVars n)
          (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree ^ 2 +
          (MvPolynomial.finSuccEquiv F (P.numVars n)
            (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree + 1 := by
      have hsq := Nat.pow_le_pow_left hm_le 2; omega
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm2) _) _)) _)) _) _) _
  choose C_P hCP_comp hCP_deg hCP_sz using hex
  let K := max ks (max kV (max kd km))
  let B := cs + cV + cd + cm + 10
  refine ⟨hPv_poly, C_P, 200 * B ^ 6, 6 * K, cd, kd, fun n => ?_,
    fun n => le_trans (hCP_deg n) (hdB n), hCP_comp⟩
  let X := (n + 2) ^ K
  let T := B * X
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hB1 : 10 ≤ B := by dsimp [B]; omega
  have hT1 : 10 ≤ T := by
    dsimp only [T]; exact le_trans (by omega : 10 ≤ 10 * 1) (Nat.mul_le_mul hB1 hX1)
  have hd_le : (familyPoly P n).totalDegree ≤ T := by
    have h1 : (familyPoly P n).totalDegree ≤ cd * (n + 2) ^ kd := hdB n
    have h2 : (n + 2) ^ kd ≤ X := Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact le_trans h1 (Nat.mul_le_mul (show cd ≤ B by dsimp [B]; omega) h2)
  have hm_le : (MvPolynomial.finSuccEquiv F (P.numVars n)
      (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree ≤ T := by
    have h1 : (MvPolynomial.finSuccEquiv F (P.numVars n)
        (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree ≤
        cm * (n + 2) ^ km := hmB n
    have h2 : (n + 2) ^ km ≤ X := Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact le_trans h1 (Nat.mul_le_mul (show cm ≤ B by dsimp [B]; omega) h2)
  have hs_le : (C_F n).numGates ≤ T := by
    have h1 : (C_F n).numGates ≤ cs * (n + 2) ^ ks := by
      have := hCsz n; dsimp only [AlgCircuit.size, AlgCircuit.numGates] at this ⊢; omega
    have h2 : (n + 2) ^ ks ≤ X := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    exact le_trans h1 (Nat.mul_le_mul (show cs ≤ B by dsimp [B]; omega) h2)
  have hv_le : P.numVars n ≤ T := by
    have h1 : P.numVars n ≤ cV * (n + 2) ^ kV := by have := hV n; have := hvars n; omega
    have h2 : (n + 2) ^ kV ≤ X := Nat.pow_le_pow_right (by omega)
      (le_trans (le_max_left _ _) (le_max_right _ _))
    exact le_trans h1 (Nat.mul_le_mul (show cV ≤ B by dsimp [B]; omega) h2)
  have hmain := hCP_sz n
  set d := (familyPoly P n).totalDegree
  set m := (MvPolynomial.finSuccEquiv F (P.numVars n)
    (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree
  have h1 : 2 * m ^ 2 + m + 1 ≤ 4 * T ^ 2 := by
    have hsq : m ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hm_le 2
    have hT2 : T ≤ T ^ 2 := le_self_pow₀ (by omega) (by omega)
    omega
  have h2 : (C_F n).numGates * (2 * m ^ 2 + m + 1) + 4 * P.numVars n + 10 ≤ 10 * T ^ 3 := by
    have hp := Nat.mul_le_mul hs_le h1
    have heq : T * (4 * T ^ 2) = 4 * T ^ 3 := by ring
    have hT3 : T ≤ T ^ 3 := le_self_pow₀ (by omega) (by omega)
    omega
  have h3 : 2 * (d + 1) ^ 2 + d + 2 ≤ 10 * T ^ 2 := by
    have hsq : (d + 1) ^ 2 ≤ (2 * T) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have heq : (2 * T) ^ 2 = 4 * T ^ 2 := by ring
    have hT2 : T ≤ T ^ 2 := le_self_pow₀ (by omega) (by omega)
    omega
  have h4 : ((C_F n).numGates * (2 * m ^ 2 + m + 1) + 4 * P.numVars n + 10) *
      (2 * (d + 1) ^ 2 + d + 2) + 1 ≤ 101 * T ^ 5 := by
    have hp := Nat.mul_le_mul h2 h3
    have heq : 10 * T ^ 3 * (10 * T ^ 2) = 100 * T ^ 5 := by ring
    have : 1 ≤ T ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  have h5 : d * (((C_F n).numGates * (2 * m ^ 2 + m + 1) + 4 * P.numVars n + 10) *
      (2 * (d + 1) ^ 2 + d + 2) + 1) + d + 4 * P.numVars n + 10 ≤ 200 * T ^ 6 := by
    have hp := Nat.mul_le_mul hd_le h4
    have heq : T * (101 * T ^ 5) = 101 * T ^ 6 := by ring
    have hT6 : T ≤ T ^ 6 := le_self_pow₀ (by omega) (by omega)
    omega
  have hTeq : 200 * T ^ 6 = 200 * B ^ 6 * (n + 2) ^ (6 * K) := by
    dsimp only [T, X]; rw [mul_pow, ← pow_mul, mul_comm K 6]; ring
  rw [← hTeq]; exact le_trans hmain h5

/-- **`Corollary 3` Closure of Valiant's `VP` Under Arbitrary-Multiplicity Polynomial Roots
(`jan10_cor3_vp_closed_under_roots`):**
Over `[Field F] [CharZero F] [DecidableEq F]`, if `F_fam ∈ InVP F` is nowhere-zero and `P` is any
polynomial root of `F_fam` (`F_fam(P(X), X) = 0`), then `P ∈ InVP F` — automatically inferring both
root degree and multiplicity bounds from `F_fam`'s `VP` formal degree. -/
theorem jan10_cor3_vp_closed_under_roots {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (P F_fam : PolyFamily F) (hVP : InVP F F_fam)
    (hvars : ∀ n : Nat, F_fam.numVars n = P.numVars n + 1)
    (hF_nz : ∀ n : Nat, familyPoly F_fam n ≠ 0)
    (hroot : ∀ n : Nat,
      (MvPolynomial.finSuccEquiv F (P.numVars n)
        (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).eval (familyPoly P n) = 0) :
    InVP F P := by
  have hAlg : InAlgPolySize F F_fam := inVP_subset_inAlgPolySize hVP
  obtain ⟨_, C_F, _, _, cd, kd, _, hCdeg, hCcomp⟩ := hVP
  have hbound : ∀ n : Nat,
      (familyPoly P n).totalDegree ≤ cd * (n + 2) ^ kd ∧
      (MvPolynomial.finSuccEquiv F (P.numVars n)
        (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n))).natDegree ≤
          cd * (n + 2) ^ kd := fun n => by
    let f_ren := MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly F_fam n)
    have hf_nz : f_ren ≠ 0 := fun h0 =>
      hF_nz n (MvPolynomial.rename_injective (Fin.cast (hvars n))
        (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) (by simpa [f_ren] using h0))
    have hrt := root_totalDegree_le_parent hf_nz (hroot n)
    have hdeg_f : f_ren.totalDegree ≤ cd * (n + 2) ^ kd := by
      have hFmv : (C_F n).toMvPoly = familyPoly F_fam n :=
        (computesAt_iff_toMvPoly_eq F_fam n (C_F n)).mp (hCcomp n)
      exact le_trans (MvPolynomial.totalDegree_rename_le _ _)
        (hFmv ▸ le_trans (C_F n).totalDegree_toMvPoly_le (hCdeg n))
    exact ⟨le_trans hrt.1 hdeg_f, le_trans hrt.2 hdeg_f⟩
  exact jan10_cor3_algPolySize_root_in_vp P F_fam hAlg hvars hF_nz hroot
    ⟨cd, kd, fun n => (hbound n).1⟩ ⟨cd, kd, fun n => (hbound n).2⟩

end DiscreteNewtonCompilerAndVPClosure

end PNP.Jan10DiscreteNewtonCircuitRootCore
