/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeparatingWordsCyclesAndHammingTheorem
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Borwein–Erdélyi–Kós '99 Littlewood Polynomial Bounds and Chase '21 Separating-Words Core

This module formalizes the complex-analytic Littlewood polynomial theory of
Borwein–Erdélyi–Kós (`1999`, Proc. LMS, `doi:10.1112/s0024611599011831`) together with the
combinatorial, number-theoretic, automaton, and complex-analytic foundations of Chase's
separating-words paper (`2021`, STOC '21, `doi:10.1145/3406325.3451118`):

1. **Residue-Class Counts and Power Moments (`Section 1`):**
   - `powerMoment_mod_eq` and `exists_prime_resCount_ne_of_powerMoment_ne`: the arithmetic
     reduction from a differing `k`-th power moment (`∑ a^k ≠ ∑ b^k`) to a prime
     `p ≤ 4.4 (k + 1) ln (n + 1)` and residue `i < p` with `|A_{i,p}| ≠ |B_{i,p}|`
     (Chase '21, Theorem 6 ⇒ Theorem 3 step, without the lower endpoint of the paper's prime
     interval).
2. **Sparse Polynomial `f_{A,B}` and Cyclotomic Divisibility (`Section 2`):**
   - `X_pow_sub_one_dvd_sparsePoly_iff`: `(X^m - 1) ∣ f_{A,B}` iff all residue counts modulo `m`
     agree.
   - `chase21_claim51_totient_sum_le` and `chase21_claim51_exists_prime_residue`: cyclotomic
     degree bound `∑_{d ∈ D} φ(d) ≤ n` (Chase '21, Claim 5.1; the asymptotic prime-sum estimate
     `∑_{p ≤ k} (p - 1) ∼ k² / (2 log k)` is not formalized here).
3. **Vanishing Order at `1` vs. Power Moments (`Section 3`):**
   - `sub_one_pow_dvd_iff_forall_poly` and `sub_one_pow_dvd_sparsePoly_iff_powerMoment`:
     `(X - 1)^k ∣ f_{A,B}` iff the first `k` power moments of `A` and `B` agree.
4. **Elementary Chebyshev `O(√n log n)` Vanishing-Order Bound (`Section 4`):**
   - `bek_type_vanishing_order_bound`: elementary real-variable bound `k ≤ 1 + √n log (2n)` via
     `Polynomial.Chebyshev.T`, yielding `chase21_sqrt_exists_prime_residue`.
5. **Chase '21 Lemma 2 — `2mq`-State Pattern-Counting Automaton (`Section 5`):**
   - `chaseDFA`, `chaseDFA_card`, `chase21_lemma2_mem_accepts_iff`, and
     `chase21_sepNat_le_of_posW_residue_ne`: exact `2mq`-state DFA accepting `x` iff
     `|{j ∈ pos_w(x) : j ≡ i (mod m)}| ≡ a (mod q)`, connected to `sepNat` via the `4.4 ln n`
     prime lemma.
6. **Unconditional `O(√n log³ n)` Separating-Words Warm-Up (`Section 6`):**
   - `chase21_sqrt_separating_words` (Chase '21 §5.1 warm-up via Section 4 + Lemma 2).
7. **Smallness Near `1` Under High-Order Vanishing (`Section 7`):**
   - `chase21_lemma1_variant` (Chase '21 Lemma 1 = BEK '99 Lemma 5.4, first part, with constant
     `3/2`) and its contrapositive `chase21_not_dvd_of_large_near_one` (Proposition 6.1 step).
8. **Separated Occurrence Sets and `P^µ_n` Sparse Normal Form (`Section 8`):**
   - `posW_separated_of_aperiodic` and `sparsePoly_separated_normal_form`.
9. **Fine–Wilf Periodicity, Robson '89 Lemmas 1–2, and Early Mismatches (`Section 9`):**
   - `hasPeriod_gcd_of_hasPeriod`, `exists_aperiodic_extension_bool` (Robson '89 Lemmas 1–2),
     `chase21_exists_separated_posW_ne` (Chase '21 Proofs of Theorem 1 and Proposition 6.3), and
     `sepNat_le_first_diff` (`sepNat x y ≤ i + 3` for an early mismatch at index `i`).
10. **Borwein–Erdélyi–Kós '99 Complex-Analytic Theory and Sharp `O(√n)` Vanishing (`Section 10`):**
    - `bek99_disk_le_of_interval_bound` (BEK '99 Corollary 5.3 / Chase '21 Lemma 6 via Joukowsky
      map and `Complex.HadamardThreeLines`),
    - `bek99_disk_lower_bound` (quadratic product trick + maximum modulus),
    - `bek99_thm51_interval_lower_bound` (BEK '99 Theorem 5.1: `exp(-500 / a) ≤ sup_{[1-a,1]} |f|`,
      degree-independent),
    - `bek99_thm41_sharp_vanishing_order_O_sqrt` (BEK '99 Theorem 4.1: sharp `k ≤ 70 √n`, with
      zero log factors),
    - `bek99_sharp_exists_powerMoment_ne`, `chase21_sqrt_exists_prime_residue_sharp`, and
      `chase21_sqrt_separating_words_sharp` (`O(√n log² n)` unconditional separating-words bound).
11. **Chase '21 Lemma 7 (Circular-Lune Hadamard Three-Lines) and Chord Bound (`Section 11`):**
    - `chase21_lemma7_lune_interpolation` (Chase '21 Lemma 7 = Borwein–Erdélyi '97 Lemma 4.3),
    - `chase21_chord_mul_bound` (`‖(z - e^{ia})(z - e^{-ia}) f(z)‖ ≤ 2` on the chord `I_0`), and
    - `chase21_thm5_from_lune_bound` (Chase '21 §7.2 bridge from lune lower bounds to the arc `I_a`).

## Scope Boundary (Not Formalized Here)

- **Chase '21 Theorem 4 & Theorem 5 (sparse `P^µ_n` analytic lower bounds `exp(-C n^µ log⁵ n)`):**
  The signed auxiliary polynomial `h̃` with `j^{-2} log^{-2}(j+3)` weights, Lemma 3 (Appendix),
  Lemma 4, Lemma 5, Corollary 7.1, and Proposition 7.1 are not formalized; consequently, the full
  `n^{1/3}`-separated Theorem 6 / Theorem 3 and Theorem 1 (`O(n^{1/3} log⁷ n)`) are not proved
  unconditionally (our unconditional separating-words bound is `O(√n log² n)` via BEK '99).
- **Chase '21 Theorem 2 (trace reconstruction `exp(Õ(n^{1/5}))`):** Not formalized here.
- **BEK '99 full real-interval zero count** (distinct zeros in `[0, 1]` beyond multiplicity at `1`)
  and **explicit tightness constructions** are not formalized here.
-/

set_option autoImplicit false

namespace PNP.Chase21SparsePolynomialSeparatingWordsCore

open Polynomial Finset
open PNP.SeparatingWordsCyclesAndHammingTheorem
open scoped BigOperators Polynomial

/-! ## Section 1: Residue-class counts and power moments -/

/-- `resCount A m i = |A_{i,m}| = |{a ∈ A : a % m = i}|`, the residue-class count of Chase '21
(Section 4, with `0`-indexed residues). -/
def resCount (A : Finset ℕ) (m i : ℕ) : ℕ := (A.filter fun a => a % m = i).card

/-- The `k`-th power moment `∑_{a ∈ A} a ^ k` of a finite set of naturals. -/
def powerMoment (A : Finset ℕ) (k : ℕ) : ℕ := ∑ a ∈ A, a ^ k

/-- Every residue count at a residue `j ≥ m` vanishes (for `m > 0`). -/
theorem resCount_eq_zero_of_le {A : Finset ℕ} {m j : ℕ} (hm : 0 < m) (hj : m ≤ j) :
    resCount A m j = 0 := by
  rw [resCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ h
  have := Nat.mod_lt a hm
  omega

/-- **Moment/residue congruence (proof of Chase '21 Theorem 3, last step):** modulo `m`,
`∑_{a ∈ A} a^k ≡ ∑_{i < m} |A_{i,m}| · i^k`. -/
theorem powerMoment_mod_eq (A : Finset ℕ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    powerMoment A k % m = (∑ i ∈ Finset.range m, resCount A m i * i ^ k) % m := by
  have hfib : ∑ i ∈ Finset.range m, ∑ a ∈ A with a % m = i, a ^ k = ∑ a ∈ A, a ^ k :=
    Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hm)) _
  have key : ∀ i, (∑ a ∈ A with a % m = i, a ^ k) % m = (resCount A m i * i ^ k) % m := by
    intro i
    rw [resCount, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Nat.pow_mod, (Finset.mem_filter.mp ha).2]
  unfold powerMoment
  rw [← hfib, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  exact Finset.sum_congr rfl fun i _ => key i

/-- If two power moments differ modulo `m`, then some residue class modulo `m` has different
sizes in `A` and `B`. -/
theorem exists_resCount_ne_of_powerMoment_mod_ne {A B : Finset ℕ} {m k : ℕ} (hm : 0 < m)
    (h : powerMoment A k % m ≠ powerMoment B k % m) :
    ∃ i < m, resCount A m i ≠ resCount B m i := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [powerMoment_mod_eq A hm, powerMoment_mod_eq B hm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [hcon i (Finset.mem_range.mp hi)]

/-- A crude size bound: if `A ⊆ [0, n]`, then `∑_{a ∈ A} a^k ≤ (n + 1)^(k + 1)`. -/
theorem powerMoment_le {A : Finset ℕ} {n : ℕ} (hA : ∀ a ∈ A, a ≤ n) (k : ℕ) :
    powerMoment A k ≤ (n + 1) ^ (k + 1) := by
  have hsub : A ⊆ Finset.range (n + 1) := fun a ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hA a ha))
  have hcard : A.card ≤ n + 1 := by simpa using Finset.card_le_card hsub
  calc powerMoment A k ≤ ∑ _a ∈ A, (n + 1) ^ k :=
        Finset.sum_le_sum fun a ha => Nat.pow_le_pow_left (by have := hA a ha; omega) k
    _ = A.card * (n + 1) ^ k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ hcard
    _ = (n + 1) ^ (k + 1) := by ring

/-- **Chase '21 Theorem 3 from a differing moment (the "Theorem 6 ⇒ Theorem 3" step):** if
`A, B ⊆ [0, n]` (`n ≥ 1`) have different `k`-th power moments, then there is a prime
`p ≤ 4.4 (k + 1) ln (n + 1)` and a residue `i < p` with `|A_{i,p}| ≠ |B_{i,p}|`.

This is the exact arithmetic step of the paper's proof (moments are `≤ (n+1)^(k+1)`, a prime of
size `O(k log n)` does not divide their difference, and moments reduce to residue counts modulo
that prime).  We do not prove the lower end `p ≥ C₀ n^{1/3} log⁶ n / 2` of the paper's interval. -/
theorem exists_prime_resCount_ne_of_powerMoment_ne {A B : Finset ℕ} {n k : ℕ} (hn : 1 ≤ n)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) (h : powerMoment A k ≠ powerMoment B k) :
    ∃ p : ℕ, Nat.Prime p ∧
      (p : ℝ) ≤ (44 / 10 : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ∧
      ∃ i < p, resCount A p i ≠ resCount B p i := by
  have hN2 : 2 ≤ (n + 1) ^ (k + 1) :=
    calc 2 ≤ n + 1 := by omega
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨p, hp, hpN, hmod⟩ := exists_prime_ne_mod_le_44_ln hN2 (powerMoment_le hA k)
    (powerMoment_le hB k) h
  refine ⟨p, hp, ?_, exists_resCount_ne_of_powerMoment_mod_ne hp.pos hmod⟩
  have hlog : Real.log (((n + 1) ^ (k + 1) : ℕ) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog] at hpN
  exact hpN

/-! ## Section 2: The sparse polynomial `f_{A,B}` and cyclotomic divisibility -/

/-- The `{-1, 0, 1}`-coefficient polynomial `f_{A,B}(X) = ∑_{a ∈ A} X^a - ∑_{b ∈ B} X^b`
(Chase '21, Claim 5.1 and Section 6.1). -/
noncomputable def sparsePoly (R : Type*) [CommRing R] (A B : Finset ℕ) : R[X] :=
  ∑ a ∈ A, X ^ a - ∑ b ∈ B, X ^ b

/-- Coefficients of `f_{A,B}`: `[j ∈ A] - [j ∈ B]`. -/
theorem coeff_sparsePoly (R : Type*) [CommRing R] (A B : Finset ℕ) (j : ℕ) :
    (sparsePoly R A B).coeff j = (if j ∈ A then 1 else 0) - (if j ∈ B then 1 else 0) := by
  simp [sparsePoly, Polynomial.coeff_X_pow]

/-- If `A, B ⊆ [0, n]` then `deg f_{A,B} ≤ n`. -/
theorem natDegree_sparsePoly_le (R : Type*) [CommRing R] {A B : Finset ℕ} {n : ℕ}
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) : (sparsePoly R A B).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_sparsePoly]
  have h1 : N ∉ A := fun h => by have := hA N h; omega
  have h2 : N ∉ B := fun h => by have := hB N h; omega
  simp [h1, h2]

/-- `f_{A,B} ≠ 0` whenever `A ≠ B`. -/
theorem sparsePoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {A B : Finset ℕ}
    (h : A ≠ B) : sparsePoly R A B ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ A ↔ j ∈ B) := by
    by_contra hcon
    push Not at hcon
    exact h (Finset.ext hcon)
  intro h0
  have := congrArg (fun p => Polynomial.coeff p j) h0
  simp only [coeff_sparsePoly, Polynomial.coeff_zero] at this
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp_all

/-- The folded polynomial `∑_{a ∈ A} X^(a % m) - ∑_{b ∈ B} X^(b % m)`, i.e. `f_{A,B}` reduced
modulo `X^m - 1`. -/
noncomputable def foldPoly (R : Type*) [CommRing R] (A B : Finset ℕ) (m : ℕ) : R[X] :=
  ∑ a ∈ A, X ^ (a % m) - ∑ b ∈ B, X ^ (b % m)

/-- `X^m - 1` divides `f_{A,B} - foldPoly`. -/
theorem X_pow_sub_one_dvd_sparsePoly_sub_foldPoly (R : Type*) [CommRing R] (A B : Finset ℕ)
    (m : ℕ) : (X ^ m - 1 : R[X]) ∣ sparsePoly R A B - foldPoly R A B m := by
  have key : ∀ a : ℕ, (X ^ m - 1 : R[X]) ∣ X ^ a - X ^ (a % m) := by
    intro a
    have h1 : (X : R[X]) ^ a = X ^ (a % m) * (X ^ m) ^ (a / m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [h1, show (X : R[X]) ^ (a % m) * (X ^ m) ^ (a / m) - X ^ (a % m) =
        X ^ (a % m) * ((X ^ m) ^ (a / m) - 1 ^ (a / m)) by ring]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  have : sparsePoly R A B - foldPoly R A B m =
      ∑ a ∈ A, (X ^ a - X ^ (a % m)) - ∑ b ∈ B, (X ^ b - X ^ (b % m)) := by
    simp only [sparsePoly, foldPoly, Finset.sum_sub_distrib]
    ring
  rw [this]
  exact dvd_sub (Finset.dvd_sum fun a _ => key a) (Finset.dvd_sum fun b _ => key b)

/-- Coefficients of the folded polynomial are differences of residue counts. -/
theorem coeff_foldPoly (R : Type*) [CommRing R] (A B : Finset ℕ) (m j : ℕ) :
    (foldPoly R A B m).coeff j = (resCount A m j : R) - resCount B m j := by
  simp only [foldPoly, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    resCount, @eq_comm ℕ j, Finset.sum_boole]

/-- **Polynomial reformulation of equal residue counts:** for `m > 0`,
`(X^m - 1) ∣ f_{A,B}` iff `|A_{i,m}| = |B_{i,m}|` for every residue `i < m`.  (Equivalently,
`f_{A,B}` vanishes at every `m`-th root of unity; Chase '21, proof of Claim 5.1.) -/
theorem X_pow_sub_one_dvd_sparsePoly_iff {K : Type*} [Field K] [CharZero K] {A B : Finset ℕ}
    {m : ℕ} (hm : 0 < m) :
    (X ^ m - 1 : K[X]) ∣ sparsePoly K A B ↔ ∀ i < m, resCount A m i = resCount B m i := by
  have hd := X_pow_sub_one_dvd_sparsePoly_sub_foldPoly K A B m
  have hiff : (X ^ m - 1 : K[X]) ∣ sparsePoly K A B ↔ (X ^ m - 1 : K[X]) ∣ foldPoly K A B m := by
    constructor
    · intro h
      have := dvd_sub h hd
      simpa using this
    · intro h
      have := dvd_add hd h
      simpa using this
  rw [hiff]
  have hdeg : (X ^ m - 1 : K[X]).natDegree = m := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  constructor
  · intro h i hi
    have hlt : (foldPoly K A B m).natDegree < (X ^ m - 1 : K[X]).natDegree := by
      rw [hdeg]
      have : (foldPoly K A B m).natDegree ≤ m - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [coeff_foldPoly, resCount_eq_zero_of_le hm (by omega),
          resCount_eq_zero_of_le hm (by omega)]
        simp
      omega
    have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp only [coeff_foldPoly, Polynomial.coeff_zero, sub_eq_zero, Nat.cast_inj] at this
    exact this
  · intro h
    have h0 : foldPoly K A B m = 0 := by
      ext j
      rw [coeff_foldPoly, Polynomial.coeff_zero]
      by_cases hj : j < m
      · rw [h j hj, sub_self]
      · rw [resCount_eq_zero_of_le hm (by omega), resCount_eq_zero_of_le hm (by omega)]
        simp
    rw [h0]
    exact dvd_zero _

/-- **Cyclotomic degree bound (Chase '21 Claim 5.1, integer-moduli form):** let `A ≠ B` be
subsets of `[0, n]`, and let `D` be a finite set of positive moduli such that for every `d ∈ D`
all residue counts modulo `d` agree.  Then `∑_{d ∈ D} φ(d) ≤ n`.

Proof: each cyclotomic `Φ_d` divides `X^d - 1`, hence `f_{A,B}`; distinct cyclotomics are coprime
over `ℚ`, so `∏_{d ∈ D} Φ_d ∣ f_{A,B} ≠ 0`, and degrees compare. -/
theorem chase21_claim51_totient_sum_le {A B : Finset ℕ} {n : ℕ} (hAB : A ≠ B)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ ∀ i < d, resCount A d i = resCount B d i) :
    ∑ d ∈ D, d.totient ≤ n := by
  have hdvd : (∏ d ∈ D, Polynomial.cyclotomic d ℚ) ∣ sparsePoly ℚ A B := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro d₁ _ d₂ _ hne
      exact Polynomial.cyclotomic.isCoprime_rat hne
    · intro d hd
      exact (Polynomial.cyclotomic.dvd_X_pow_sub_one d ℚ).trans
        ((X_pow_sub_one_dvd_sparsePoly_iff (hD d hd).1).mpr (hD d hd).2)
  have hne := sparsePoly_ne_zero ℚ hAB
  have h1 := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun d _ => Polynomial.cyclotomic.monic d ℚ)] at h1
  simp only [Polynomial.natDegree_cyclotomic] at h1
  exact h1.trans (natDegree_sparsePoly_le ℚ hA hB)

/-- **Chase '21 Claim 5.1 (prime form, explicit sum hypothesis):** if `A ≠ B ⊆ [0, n]` and
`∑_{p ≤ k prime} (p - 1) > n`, then some prime `p ≤ k` and residue `i < p` have
`|A_{i,p}| ≠ |B_{i,p}|`.  (The paper then uses `∑_{p ≤ k} (p - 1) ∼ k² / (2 log k)` to get
`p = O(√(n log n))`; that prime-sum asymptotic is not formalized here.) -/
theorem chase21_claim51_exists_prime_residue {A B : Finset ℕ} {n k : ℕ} (hAB : A ≠ B)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n)
    (hk : n < ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (p - 1)) :
    ∃ p, Nat.Prime p ∧ p ≤ k ∧ ∃ i < p, resCount A p i ≠ resCount B p i := by
  by_contra hcon
  push Not at hcon
  have h := chase21_claim51_totient_sum_le hAB hA hB ((Finset.range (k + 1)).filter Nat.Prime)
    (by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      exact ⟨hd.2.pos, hcon d hd.2 (by omega)⟩)
  rw [Finset.sum_congr rfl (fun p hp => Nat.totient_prime (Finset.mem_filter.mp hp).2)] at h
  exact absurd (lt_of_lt_of_le hk h) (lt_irrefl n)

/-! ## Section 3: Vanishing order at `1` versus moments -/

/-- Coefficients of the Taylor shift `f(X + 1)`: `[X^j] f(X+1) = ∑_i f_i · C(i, j)`. -/
theorem coeff_comp_X_add_one {K : Type*} [CommRing K] (f : K[X]) {N : ℕ} (hN : f.natDegree < N)
    (j : ℕ) : (f.comp (X + 1)).coeff j = ∑ i ∈ Finset.range N, f.coeff i * (i.choose j : K) := by
  conv_lhs => rw [f.as_sum_range' N hN]
  simp only [Polynomial.comp, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_one_pow]

/-- `(X - 1)^k ∣ f` iff `X^k ∣ f(X + 1)`. -/
theorem sub_one_pow_dvd_iff_X_pow_dvd_comp {K : Type*} [CommRing K] (f : K[X]) (k : ℕ) :
    (X - 1 : K[X]) ^ k ∣ f ↔ X ^ k ∣ f.comp (X + 1) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.comp (X + 1), ?_⟩
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    ring
  · rintro ⟨g, hg⟩
    refine ⟨g.comp (X - 1), ?_⟩
    have hf : f = (f.comp (X + 1)).comp (X - 1) := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
        sub_add_cancel, Polynomial.comp_X]
    rw [hf, hg, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

/-- `(X - 1)^k ∣ f` iff all binomial moments `∑_i f_i C(i, j)` vanish for `j < k`. -/
theorem sub_one_pow_dvd_iff_choose {K : Type*} [CommRing K] (f : K[X]) {N : ℕ}
    (hN : f.natDegree < N) (k : ℕ) :
    (X - 1 : K[X]) ^ k ∣ f ↔ ∀ j < k, ∑ i ∈ Finset.range N, f.coeff i * (i.choose j : K) = 0 := by
  rw [sub_one_pow_dvd_iff_X_pow_dvd_comp, Polynomial.X_pow_dvd_iff]
  simp only [coeff_comp_X_add_one f hN]

/-- **Vanishing order at `1` via test polynomials:** over a field of characteristic `0`,
`(X - 1)^k ∣ f` iff `∑_i f_i P(i) = 0` for every polynomial `P` of degree `< k`.  (This is the
"moments" reformulation used by Borwein–Erdélyi–Kós '99 and by Chase '21, proof of Theorem 6.) -/
theorem sub_one_pow_dvd_iff_forall_poly {K : Type*} [Field K] [CharZero K] (f : K[X]) {N : ℕ}
    (hN : f.natDegree < N) (k : ℕ) :
    (X - 1 : K[X]) ^ k ∣ f ↔
      ∀ P : K[X], P.natDegree < k → ∑ i ∈ Finset.range N, f.coeff i * P.eval (i : K) = 0 := by
  rw [sub_one_pow_dvd_iff_choose f hN]
  have hdesc : ∀ j, ∑ i ∈ Finset.range N, f.coeff i * (descPochhammer K j).eval (i : K) =
      (j.factorial : K) * ∑ i ∈ Finset.range N, f.coeff i * (i.choose j : K) := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  constructor
  · intro h
    have main : ∀ d, ∀ P : K[X], P.natDegree ≤ d → d < k →
        ∑ i ∈ Finset.range N, f.coeff i * P.eval (i : K) = 0 := by
      intro d
      induction d with
      | zero =>
        intro P hP hk
        rw [Polynomial.eq_C_of_natDegree_le_zero hP]
        have h0 := h 0 hk
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
        simp only [Polynomial.eval_C]
        rw [← Finset.sum_mul, h0, zero_mul]
      | succ d ih =>
        intro P hP hk
        set c := P.coeff (d + 1) with hc
        set Q := P - Polynomial.C c * descPochhammer K (d + 1) with hQ
        have hlead : (descPochhammer K (d + 1)).coeff (d + 1) = 1 := by
          have h1 := (monic_descPochhammer K (d + 1)).coeff_natDegree
          rwa [descPochhammer_natDegree] at h1
        have hQdeg : Q.natDegree ≤ d := by
          have h1 : Q.natDegree ≤ d + 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le hP ?_)
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            rw [descPochhammer_natDegree]
          have h2 : Q.coeff (d + 1) = 0 := by
            rw [hQ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hlead, mul_one, hc, sub_self]
          simpa using Polynomial.natDegree_le_pred h1 h2
        have hPQ : P = Q + Polynomial.C c * descPochhammer K (d + 1) := by rw [hQ]; ring
        have hD := hdesc (d + 1)
        rw [h (d + 1) hk, mul_zero] at hD
        have hQ0 := ih Q hQdeg (by omega)
        rw [hPQ]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mul_add,
          Finset.sum_add_distrib, hQ0, zero_add]
        rw [show ∑ i ∈ Finset.range N, f.coeff i * (c * (descPochhammer K (d + 1)).eval (i : K)) =
            c * ∑ i ∈ Finset.range N, f.coeff i * (descPochhammer K (d + 1)).eval (i : K) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
        rw [hD, mul_zero]
    exact fun P hP => main P.natDegree P le_rfl hP
  · intro h j hj
    have := h (descPochhammer K j) (by rw [descPochhammer_natDegree]; exact hj)
    rw [hdesc] at this
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast Nat.factorial_ne_zero j)

/-- Weighted sums of the coefficients of `f_{A,B}` (for `A, B ⊆ [0, n]`). -/
theorem sum_coeff_sparsePoly_mul {K : Type*} [Field K] {A B : Finset ℕ} {n : ℕ}
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) (g : ℕ → K) :
    ∑ i ∈ Finset.range (n + 1), (sparsePoly K A B).coeff i * g i = ∑ a ∈ A, g a - ∑ b ∈ B, g b := by
  have hsub : ∀ S : Finset ℕ, (∀ s ∈ S, s ≤ n) →
      ∑ i ∈ Finset.range (n + 1), (if i ∈ S then (1 : K) else 0) * g i = ∑ s ∈ S, g s := by
    intro S hS
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (hS s h), h⟩⟩
  simp only [coeff_sparsePoly, sub_mul, Finset.sum_sub_distrib]
  rw [hsub A hA, hsub B hB]

/-- **Vanishing order of `f_{A,B}` at `1` equals the first differing moment:** for
`A, B ⊆ [0, n]`, `(X - 1)^k ∣ f_{A,B}` iff `∑_{a∈A} a^j = ∑_{b∈B} b^j` for all `j < k`
(Chase '21, proof of Theorem 6). -/
theorem sub_one_pow_dvd_sparsePoly_iff_powerMoment {K : Type*} [Field K] [CharZero K]
    {A B : Finset ℕ} {n : ℕ} (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) (k : ℕ) :
    (X - 1 : K[X]) ^ k ∣ sparsePoly K A B ↔ ∀ j < k, powerMoment A j = powerMoment B j := by
  rw [sub_one_pow_dvd_iff_forall_poly _ (Nat.lt_succ_of_le (natDegree_sparsePoly_le K hA hB))]
  constructor
  · intro h j hj
    have := h (X ^ j) (by rw [Polynomial.natDegree_X_pow]; exact hj)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at this
    rw [sum_coeff_sparsePoly_mul hA hB (fun i => (i : K) ^ j), sub_eq_zero] at this
    unfold powerMoment
    exact_mod_cast this
  · intro h P hP
    rw [sum_coeff_sparsePoly_mul hA hB (fun i => P.eval (i : K)), sub_eq_zero]
    have hev : ∀ S : Finset ℕ, ∑ a ∈ S, P.eval (a : K) =
        ∑ j ∈ Finset.range k, P.coeff j * (powerMoment S j : K) := by
      intro S
      have hP' := P.as_sum_range' k hP
      calc ∑ a ∈ S, P.eval (a : K)
          = ∑ a ∈ S, ∑ j ∈ Finset.range k, P.coeff j * (a : K) ^ j := by
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_lhs => rw [hP']
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        _ = ∑ j ∈ Finset.range k, ∑ a ∈ S, P.coeff j * (a : K) ^ j := Finset.sum_comm
        _ = ∑ j ∈ Finset.range k, P.coeff j * (powerMoment S j : K) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, powerMoment]
            push_cast
            rfl
    rw [hev, hev]
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

/-! ## Section 4: An elementary Littlewood-type vanishing-order bound via Chebyshev -/

/-- `|T_d(y)| ≤ 1` on `[-1, 1]`. -/
theorem abs_eval_chebyshevT_le_one {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) (d : ℤ) :
    |(Polynomial.Chebyshev.T ℝ d).eval y| ≤ 1 := by
  rw [← Real.cos_arccos h1 h2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- `cosh (1 / √n) ≤ 1 + 1 / n` for `n ≥ 1`. -/
theorem cosh_inv_sqrt_le {x : ℝ} (hx : 1 ≤ x) : Real.cosh (1 / Real.sqrt x) ≤ 1 + 1 / x := by
  have hx0 : 0 < x := by linarith
  have hsq : (1 / Real.sqrt x) ^ 2 / 2 = 1 / (2 * x) := by
    rw [div_pow, Real.sq_sqrt hx0.le]
    field_simp
  have h1 := Real.cosh_le_exp_half_sq (1 / Real.sqrt x)
  rw [hsq] at h1
  have hy0 : 0 ≤ 1 / (2 * x) := by positivity
  have hy1 : 1 / (2 * x) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 := Real.exp_bound_div_one_sub_of_interval hy0 (by linarith)
  have h3 : 1 / (1 - 1 / (2 * x)) ≤ 1 + 1 / x := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 / x * (1 / (2 * x)) ≤ 1 / x * (1 / 2) :=
      mul_le_mul_of_nonneg_left hy1 (by positivity)
    have e : (1 + 1 / x) * (1 - 1 / (2 * x)) = 1 + 1 / x * (1 / 2) - 1 / x * (1 / (2 * x)) := by
      field_simp
      ring
    rw [e]
    nlinarith
  linarith

/-- **Elementary Littlewood-type vanishing-order bound (BEK '99 style, with an extra log):**
let `f ∈ ℝ[X]` have degree `≤ n` (`n ≥ 1`), all coefficients in `[-1, 1]`, lowest nonzero
coefficient at index `r` of absolute value `≥ 1`.  If `(X - 1)^k ∣ f`, then
`k ≤ 1 + √n · log (2n)`.

Proof: test the vanishing moments `∑_i f_i P(i) = 0` against the Chebyshev polynomial
`P(x) = T_{k-1}(c - (c+1)(x - r)/n)` with `c = cosh (1/√n)`; it is `≤ 1` in absolute value at the
`n` other integer points of `[0, n]` but equals `cosh ((k-1)/√n)` at `x = r`.

Borwein–Erdélyi–Kós '99 prove the sharp `k = O(√n)`; this weaker `O(√n log n)` version is the one
proved here. -/
theorem bek_type_vanishing_order_bound {f : ℝ[X]} {n r k : ℕ} (hn : 1 ≤ n)
    (hdeg : f.natDegree ≤ n) (hlow : ∀ i < r, f.coeff i = 0) (hr : 1 ≤ |f.coeff r|)
    (hbd : ∀ i, |f.coeff i| ≤ 1) (hdvd : (X - 1 : ℝ[X]) ^ k ∣ f) :
    (k : ℝ) ≤ 1 + Real.sqrt n * Real.log (2 * n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hsqrt0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    simp only [Nat.cast_zero]
    positivity
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hrn : r ≤ n := by
    by_contra h
    push Not at h
    have : f.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this, abs_zero] at hr
    linarith
  set θ : ℝ := 1 / Real.sqrt n with hθ
  set c : ℝ := Real.cosh θ with hc
  set s : ℝ := (c + 1) / n with hs
  set P : ℝ[X] := (Polynomial.Chebyshev.T ℝ (d : ℤ)).comp
    (Polynomial.C c - Polynomial.C s * (X - Polynomial.C (r : ℝ))) with hP
  have hPdeg : P.natDegree < d + 1 := by
    have hq : (Polynomial.C c - Polynomial.C s * (X - Polynomial.C (r : ℝ))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_sub_C]
    have h1 : P.natDegree ≤ (Polynomial.Chebyshev.T ℝ (d : ℤ)).natDegree *
        (Polynomial.C c - Polynomial.C s * (X - Polynomial.C (r : ℝ))).natDegree :=
      Polynomial.natDegree_comp_le
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast] at h1
    have h2 : d * (Polynomial.C c - Polynomial.C s * (X - Polynomial.C (r : ℝ))).natDegree ≤
        d * 1 := Nat.mul_le_mul_left d hq
    omega
  have hmom := (sub_one_pow_dvd_iff_forall_poly f (Nat.lt_succ_of_le hdeg) (d + 1)).mp hdvd P hPdeg
  have hPeval : ∀ x : ℝ, P.eval x = (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (c - s * (x - r)) := by
    intro x
    simp [hP, Polynomial.eval_comp]
  have hc1 : 1 ≤ c := Real.one_le_cosh θ
  have hc2 : c ≤ 1 + 1 / (n : ℝ) := cosh_inv_sqrt_le hnR
  have hsn : s * n = c + 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsc : c - 1 ≤ s := by
    rw [hs, le_div_iff₀ (by linarith)]
    have : (c - 1) * n ≤ 1 := by
      have h' : c - 1 ≤ 1 / (n : ℝ) := by linarith
      calc (c - 1) * n ≤ 1 / (n : ℝ) * n := mul_le_mul_of_nonneg_right h' (by linarith)
        _ = 1 := by field_simp
    linarith
  have hterm : ∀ i ∈ (Finset.range (n + 1)).erase r, |f.coeff i * P.eval (i : ℝ)| ≤ 1 := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi
    rcases lt_or_gt_of_ne hi.1 with hlt | hgt
    · rw [hlow i hlt, zero_mul, abs_zero]
      norm_num
    · rw [abs_mul]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) - r := by
        have : ((r + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
        push_cast at this
        linarith
      have hi2 : (i : ℝ) - r ≤ n := by
        have : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
        have : (0 : ℝ) ≤ r := by positivity
        linarith
      have hP1 : |P.eval (i : ℝ)| ≤ 1 := by
        rw [hPeval]
        apply abs_eval_chebyshevT_le_one
        · have := mul_le_mul_of_nonneg_left hi2 hs0
          linarith
        · have := mul_le_mul_of_nonneg_left hi1 hs0
          linarith
      calc |f.coeff i| * |P.eval (i : ℝ)| ≤ 1 * 1 :=
            mul_le_mul (hbd i) hP1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hsplit := Finset.add_sum_erase (Finset.range (n + 1)) (fun i => f.coeff i * P.eval (i : ℝ))
    (Finset.mem_range.mpr (by omega : r < n + 1))
  have hPr : P.eval (r : ℝ) = Real.cosh (d * θ) := by
    rw [hPeval, sub_self, mul_zero, sub_zero, hc, Polynomial.Chebyshev.T_real_cosh]
    push_cast
    ring_nf
  have hbound : |f.coeff r * P.eval (r : ℝ)| ≤ n := by
    have heq : f.coeff r * P.eval (r : ℝ) =
        -∑ i ∈ (Finset.range (n + 1)).erase r, f.coeff i * P.eval (i : ℝ) := by
      linarith
    rw [heq, abs_neg]
    calc |∑ i ∈ (Finset.range (n + 1)).erase r, f.coeff i * P.eval (i : ℝ)|
        ≤ ∑ i ∈ (Finset.range (n + 1)).erase r, |f.coeff i * P.eval (i : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ (Finset.range (n + 1)).erase r, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = n := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
            Finset.card_range]
          simp
  have hcosh : Real.exp (d * θ) / 2 ≤ n := by
    have h1 : Real.exp (d * θ) / 2 ≤ Real.cosh (d * θ) := by
      rw [Real.cosh_eq]
      have := Real.exp_pos (-(d * θ))
      linarith
    have h2 : Real.cosh (d * θ) ≤ |f.coeff r * P.eval (r : ℝ)| := by
      rw [abs_mul, hPr, abs_of_pos (Real.cosh_pos _)]
      have := Real.cosh_pos (d * θ)
      nlinarith
    linarith
  have hdθ : (d : ℝ) * θ ≤ Real.log (2 * n) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hdle : (d : ℝ) ≤ Real.sqrt n * Real.log (2 * n) := by
    have h := mul_le_mul_of_nonneg_left hdθ hsqrt0.le
    have e : Real.sqrt n * ((d : ℝ) * θ) = d := by
      rw [hθ]
      field_simp
    linarith
  push_cast
  linarith

/-- **Moment separation from the elementary vanishing-order bound:** if `A ≠ B ⊆ [0, n]`
(`n ≥ 1`), then some `j ≤ 1 + √n log (2n)` has `∑_{a∈A} a^j ≠ ∑_{b∈B} b^j`.  (BEK '99 obtain
`j = O(√n)`; Chase '21 Theorem 6 obtains `j = O(n^{1/3} log⁵ n)` for `n^{1/3}`-separated sets.) -/
theorem bek_type_exists_powerMoment_ne {A B : Finset ℕ} {n : ℕ} (hn : 1 ≤ n) (hAB : A ≠ B)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) :
    ∃ j : ℕ, (j : ℝ) ≤ 1 + Real.sqrt n * Real.log (2 * n) ∧ powerMoment A j ≠ powerMoment B j := by
  have hex : ∃ i, (sparsePoly ℝ A B).coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact sparsePoly_ne_zero ℝ hAB (Polynomial.ext (by simpa using h))
  classical
  have hlow : ∀ i < Nat.find hex, (sparsePoly ℝ A B).coeff i = 0 := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hr : 1 ≤ |(sparsePoly ℝ A B).coeff (Nat.find hex)| := by
    have h := Nat.find_spec hex
    rw [coeff_sparsePoly] at h ⊢
    by_cases hA' : Nat.find hex ∈ A <;> by_cases hB' : Nat.find hex ∈ B <;> simp_all
  have hbd : ∀ i, |(sparsePoly ℝ A B).coeff i| ≤ 1 := by
    intro i
    rw [coeff_sparsePoly]
    split_ifs <;> norm_num
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hX0 : 0 ≤ 1 + Real.sqrt n * Real.log (2 * n) := by positivity
  set K := ⌊1 + Real.sqrt n * Real.log (2 * n)⌋₊ + 1 with hK
  have hnot : ¬ (X - 1 : ℝ[X]) ^ K ∣ sparsePoly ℝ A B := by
    intro hd
    have h1 := bek_type_vanishing_order_bound hn (natDegree_sparsePoly_le ℝ hA hB) hlow hr hbd hd
    have h2 := Nat.lt_floor_add_one (1 + Real.sqrt n * Real.log (2 * n))
    rw [hK] at h1
    push_cast at h1
    linarith
  rw [sub_one_pow_dvd_sparsePoly_iff_powerMoment hA hB] at hnot
  push Not at hnot
  obtain ⟨j, hj, hne⟩ := hnot
  refine ⟨j, ?_, hne⟩
  have : j ≤ ⌊1 + Real.sqrt n * Real.log (2 * n)⌋₊ := by omega
  calc (j : ℝ) ≤ (⌊1 + Real.sqrt n * Real.log (2 * n)⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ _ := Nat.floor_le hX0

/-- **`Õ(√n)` prime-residue separation (Chase '21 §5.1 warm-up, Claim 5.1 via moments):** if
`A ≠ B ⊆ [0, n]` (`n ≥ 1`), there is a prime `p ≤ 4.4 (2 + √n log (2n)) log (n + 1)` and a residue
`i < p` with `|A_{i,p}| ≠ |B_{i,p}|`. -/
theorem chase21_sqrt_exists_prime_residue {A B : Finset ℕ} {n : ℕ} (hn : 1 ≤ n) (hAB : A ≠ B)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧
      (p : ℝ) ≤ (44 / 10 : ℝ) * ((2 + Real.sqrt n * Real.log (2 * n)) *
        Real.log ((n + 1 : ℕ) : ℝ)) ∧
      ∃ i < p, resCount A p i ≠ resCount B p i := by
  obtain ⟨j, hj, hne⟩ := bek_type_exists_powerMoment_ne hn hAB hA hB
  obtain ⟨p, hp, hple, hres⟩ := exists_prime_resCount_ne_of_powerMoment_ne hn hA hB hne
  refine ⟨p, hp, hple.trans ?_, hres⟩
  have hlog : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 + Real.sqrt n * Real.log (2 * n) := by push_cast; linarith
  have := mul_le_mul_of_nonneg_right hj1 hlog
  linarith


/-! ## Section 5: Chase '21 Lemma 2 — the `2mq`-state pattern-counting automaton -/

section Lemma2

variable {α : Type*} [DecidableEq α]

/-- `OccursAt w u j`: the word `w` occurs in `u` starting at (`0`-indexed) position `j`. -/
def OccursAt (w u : List α) (j : ℕ) : Prop :=
  j + w.length ≤ u.length ∧ ∀ k < w.length, u[j + k]? = w[k]?

/-- `OccursAt` is decidable. -/
instance instDecidableOccursAt (w u : List α) (j : ℕ) : Decidable (OccursAt w u j) := by
  unfold OccursAt
  infer_instance

/-- `pos_w(u)`: the set of (`0`-indexed) starting positions of occurrences of `w` in `u`
(Chase '21, Section 4, shifted by one). -/
def posW (w u : List α) : Finset ℕ := (Finset.range u.length).filter fun j => OccursAt w u j

/-- The phase `(t - i) mod m` of position `t`, written without truncated subtraction. -/
def phase (m i t : ℕ) : ℕ := (t + (m - i % m)) % m

/-- Phases are residues modulo `m`. -/
theorem phase_lt {m : ℕ} (hm : 0 < m) (i t : ℕ) : phase m i t < m := Nat.mod_lt _ hm

/-- Phases advance additively modulo `m`. -/
theorem phase_add (m i j e : ℕ) : phase m i (j + e) = (phase m i j + e) % m := by
  unfold phase
  rw [Nat.mod_add_mod, Nat.add_right_comm]

/-- Phase `0` means `j ≡ i (mod m)`. -/
theorem phase_eq_zero_iff {m : ℕ} (hm : 0 < m) (i j : ℕ) :
    phase m i j = 0 ↔ j % m = i % m := by
  have hv := Nat.mod_lt i hm
  unfold phase
  constructor
  · intro h
    have h2 : (j + (m - i % m) + i % m) % m = (0 + i % m) % m := Nat.ModEq.add_right (i % m) h
    rwa [Nat.add_assoc, Nat.sub_add_cancel hv.le, Nat.add_mod_right, zero_add, Nat.mod_mod] at h2
  · intro h
    have h2 : (j + (m - i % m)) % m = (i % m + (m - i % m)) % m :=
      Nat.ModEq.add_right _ (show j % m = i % m % m by rw [Nat.mod_mod, h])
    rw [h2, Nat.add_sub_cancel' hv.le, Nat.mod_self]

/-- For residues `x, e < m`, `(x + e) % m = e` iff `x = 0`. -/
theorem mod_add_eq_self_iff {x e m : ℕ} (hx : x < m) (he : e < m) :
    (x + e) % m = e ↔ x = 0 := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (x + e) m with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl
    rw [zero_add, Nat.mod_eq_of_lt he]

/-- The flag invariant of the Lemma 2 automaton after reading `u`: a match of `w` that started
at the last position `≡ i (mod m)` is still in progress (`1 ≤ phase < |w|`). -/
def FlagP (w u : List α) (m i : ℕ) : Prop :=
  1 ≤ phase m i u.length ∧ phase m i u.length < w.length ∧ phase m i u.length ≤ u.length ∧
    ∀ k < phase m i u.length, u[u.length - phase m i u.length + k]? = w[k]?

/-- `FlagP` is decidable. -/
instance instDecidableFlagP (w u : List α) (m i : ℕ) : Decidable (FlagP w u m i) := by
  unfold FlagP
  infer_instance

/-- The counter invariant: the number of complete occurrences of `w` inside `u` starting at a
position `≡ i (mod m)`. -/
def cntOcc (w u : List α) (m i : ℕ) : ℕ :=
  ((Finset.range u.length).filter fun j => phase m i j = 0 ∧ OccursAt w u j).card

/-- One-symbol update of the flag invariant (requires `|w| ≤ m`). -/
theorem flagP_append (w u : List α) (b : α) {m i : ℕ} (hm : 0 < m) (hl : w.length ≤ m) :
    FlagP w (u ++ [b]) m i ↔
      ((phase m i u.length = 0 ∨ FlagP w u m i) ∧ w[phase m i u.length]? = some b) ∧
        phase m i u.length + 1 < w.length := by
  have hph : phase m i (u.length + 1) = (phase m i u.length + 1) % m := phase_add m i u.length 1
  have hφm := phase_lt hm i u.length
  have hself : (u ++ [b])[u.length]? = some b := by simp
  unfold FlagP
  simp only [List.length_append, List.length_singleton]
  rw [hph]
  generalize phase m i u.length = φ at *
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hlt : φ + 1 < m := by
      by_contra hc
      have he : φ + 1 = m := by omega
      rw [he, Nat.mod_self] at h1
      omega
    rw [Nat.mod_eq_of_lt hlt] at h1 h2 h3 h4
    have hb : w[φ]? = some b := by
      have := h4 φ (by omega)
      rw [show u.length + 1 - (φ + 1) + φ = u.length by omega, hself] at this
      exact this.symm
    refine ⟨⟨?_, hb⟩, h2⟩
    rcases Nat.eq_zero_or_pos φ with h0 | hpos
    · exact Or.inl h0
    · refine Or.inr ⟨hpos, by omega, by omega, fun k hk => ?_⟩
      have := h4 k (by omega)
      rw [show u.length + 1 - (φ + 1) + k = u.length - φ + k by omega,
        List.getElem?_append_left (by omega)] at this
      exact this
  · rintro ⟨⟨h0, hb⟩, hl'⟩
    have hlt : φ + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hφt : φ ≤ u.length := by
      rcases h0 with h0 | ⟨_, _, h3, _⟩ <;> omega
    refine ⟨by omega, hl', by omega, fun k hk => ?_⟩
    rw [show u.length + 1 - (φ + 1) + k = u.length - φ + k by omega]
    rcases Nat.lt_or_ge k φ with hkφ | hkφ
    · rw [List.getElem?_append_left (by omega)]
      rcases h0 with h0 | ⟨_, _, _, h4⟩
      · omega
      · exact h4 k hkφ
    · have hk : k = φ := by omega
      rw [hk, show u.length - φ + φ = u.length by omega, hself, hb]

/-- One-symbol update of the occurrence counter (requires `1 ≤ |w| ≤ m`). -/
theorem cntOcc_append (w u : List α) (b : α) {m i : ℕ} (hm : 0 < m) (hl1 : 1 ≤ w.length)
    (hl : w.length ≤ m) :
    cntOcc w (u ++ [b]) m i = cntOcc w u m i +
      if ((phase m i u.length = 0 ∨ FlagP w u m i) ∧ w[phase m i u.length]? = some b) ∧
        phase m i u.length + 1 = w.length then 1 else 0 := by
  have hφm := phase_lt hm i u.length
  have hself : (u ++ [b])[u.length]? = some b := by simp
  have hlen : (u ++ [b]).length = u.length + 1 := by simp
  unfold cntOcc
  rw [← Finset.card_filter_add_card_filter_not (fun j => j + w.length ≤ u.length), hlen]
  congr 1
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    simp only [OccursAt, hlen]
    constructor
    · rintro ⟨⟨hj, hph, hocc1, hocc2⟩, hjl⟩
      refine ⟨by omega, hph, by omega, fun k hk => ?_⟩
      rw [← hocc2 k hk, List.getElem?_append_left (by omega)]
    · rintro ⟨hj, hph, hocc1, hocc2⟩
      refine ⟨⟨by omega, hph, by omega, fun k hk => ?_⟩, hocc1⟩
      rw [List.getElem?_append_left (by omega)]
      exact hocc2 k hk
  · split_ifs with hC
    · rw [Finset.card_eq_one]
      refine ⟨u.length + 1 - w.length, ?_⟩
      obtain ⟨⟨h0, hb⟩, hφl⟩ := hC
      have hφ' : phase m i u.length = w.length - 1 := by omega
      have hφt : phase m i u.length ≤ u.length := by
        rcases h0 with h0 | ⟨_, _, h3, _⟩ <;> omega
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      simp only [OccursAt, hlen]
      constructor
      · rintro ⟨⟨hj, _, hocc1, _⟩, hjl⟩
        omega
      · rintro rfl
        refine ⟨⟨by omega, ?_, by omega, fun k hk => ?_⟩, by omega⟩
        · have key := phase_add m i (u.length + 1 - w.length) (w.length - 1)
          rw [show u.length + 1 - w.length + (w.length - 1) = u.length by omega, hφ'] at key
          exact (mod_add_eq_self_iff (phase_lt hm i _) (by omega)).mp key.symm
        · rcases Nat.lt_or_ge k (w.length - 1) with hk' | hk'
          · rw [List.getElem?_append_left (by omega)]
            rcases h0 with h0 | ⟨_, _, _, h4⟩
            · omega
            · have := h4 k (by omega)
              rw [show u.length - phase m i u.length + k = u.length + 1 - w.length + k by omega]
                at this
              exact this
          · have hk2 : k = w.length - 1 := by omega
            rw [show u.length + 1 - w.length + k = u.length by omega, hself, hk2, ← hφ', hb]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hjl
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [OccursAt, hlen] at hj
      obtain ⟨hj, hph, hocc1, hocc2⟩ := hj
      apply hC
      have key := phase_add m i j (w.length - 1)
      rw [show j + (w.length - 1) = u.length by omega, hph, zero_add,
        Nat.mod_eq_of_lt (by omega)] at key
      have hb : w[phase m i u.length]? = some b := by
        rw [key]
        have := hocc2 (w.length - 1) (by omega)
        rw [show j + (w.length - 1) = u.length by omega, hself] at this
        exact this.symm
      refine ⟨⟨?_, hb⟩, by omega⟩
      rcases Nat.eq_zero_or_pos (phase m i u.length) with h0 | hpos
      · exact Or.inl h0
      · refine Or.inr ⟨hpos, by omega, by omega, fun k hk => ?_⟩
        have := hocc2 k (by omega)
        rw [List.getElem?_append_left (by omega)] at this
        rw [show u.length - phase m i u.length + k = j + k by omega]
        exact this

/-- **The Chase '21 Lemma 2 automaton** on states `ℤ_m × {0,1} × ℤ_q`: the first component is
the phase of the next position relative to `i (mod m)`, the flag records a match of `w` in
progress, and the last component counts completed matches modulo `q`; accepting states are
those with counter `a`. -/
def chaseDFA (w : List α) (m i q : ℕ) (hm : 0 < m) (hq : 0 < q) (a : Fin q) :
    DFA α (Fin m × Bool × Fin q) where
  step s b :=
    if (s.1.val = 0 ∨ s.2.1 = true) ∧ w[s.1.val]? = some b then
      (⟨(s.1.val + 1) % m, Nat.mod_lt _ hm⟩, decide (s.1.val + 1 < w.length),
        if s.1.val + 1 = w.length then ⟨(s.2.2.val + 1) % q, Nat.mod_lt _ hq⟩ else s.2.2)
    else (⟨(s.1.val + 1) % m, Nat.mod_lt _ hm⟩, false, s.2.2)
  start := (⟨phase m i 0, phase_lt hm i 0⟩, false, ⟨0, hq⟩)
  accept := {s | s.2.2 = a}

/-- Run invariant of `chaseDFA` (requires `1 ≤ |w| ≤ m`). -/
theorem chaseDFA_eval (w : List α) {m q : ℕ} (i : ℕ) (hm : 0 < m) (hq : 0 < q)
    (hl1 : 1 ≤ w.length) (hl : w.length ≤ m) (a : Fin q) (u : List α) :
    (chaseDFA w m i q hm hq a).eval u =
      (⟨phase m i u.length, phase_lt hm i _⟩, decide (FlagP w u m i),
        ⟨cntOcc w u m i % q, Nat.mod_lt _ hq⟩) := by
  induction u using List.reverseRecOn with
  | nil =>
    have hF : ¬ FlagP w [] m i := by
      rintro ⟨h1, _, h3, _⟩
      simp only [List.length_nil] at h1 h3
      omega
    simp [DFA.eval, chaseDFA, hF, cntOcc]
  | append_singleton u b ih =>
    rw [DFA.eval_append_singleton, ih]
    have hph := phase_add m i u.length 1
    have hF := flagP_append w u b (i := i) hm hl
    have hC := cntOcc_append w u b (i := i) hm hl1 hl
    have hlen : (u ++ [b]).length = u.length + 1 := by simp
    simp only [chaseDFA]
    by_cases hcond : (phase m i u.length = 0 ∨ FlagP w u m i) ∧ w[phase m i u.length]? = some b
    · have hcond' : (phase m i u.length = 0 ∨ decide (FlagP w u m i) = true) ∧
          w[phase m i u.length]? = some b := by simpa using hcond
      rw [ite_eq_left hcond']
      refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ (Fin.ext ?_))
      · simp only [hlen, hph]
      · simp only [hF, hcond, true_and]
      · simp only [hC, hcond, true_and]
        by_cases he : phase m i u.length + 1 = w.length
        · simp only [he, ite_true, Nat.mod_add_mod]
        · simp only [he, ite_false, add_zero]
    · have hcond' : ¬ ((phase m i u.length = 0 ∨ decide (FlagP w u m i) = true) ∧
          w[phase m i u.length]? = some b) := by simpa using hcond
      rw [ite_eq_right hcond']
      refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ (Fin.ext ?_))
      · simp only [hlen, hph]
      · simp only [hF, hcond, false_and, decide_false]
      · simp only [hC, hcond, false_and, ite_false, add_zero]

/-- **Chase '21 Lemma 2:** for `1 ≤ |w| ≤ m`, `q > 0`, a residue `i` and `a ∈ ℤ_q`, the
`2mq`-state automaton `chaseDFA` accepts `x` iff
`|{j ∈ pos_w(x) : j ≡ i (mod m)}| ≡ a (mod q)`. -/
theorem chase21_lemma2_mem_accepts_iff (w : List α) {m q : ℕ} (i : ℕ) (hm : 0 < m) (hq : 0 < q)
    (hl1 : 1 ≤ w.length) (hl : w.length ≤ m) (a : Fin q) (x : List α) :
    x ∈ (chaseDFA w m i q hm hq a).accepts ↔
      ((posW w x).filter fun j => j % m = i % m).card % q = a.val := by
  rw [DFA.mem_accepts, chaseDFA_eval w i hm hq hl1 hl a x]
  have hcnt : cntOcc w x m i = ((posW w x).filter fun j => j % m = i % m).card := by
    unfold cntOcc posW
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    rw [phase_eq_zero_iff hm]
    exact and_comm
  simp only [chaseDFA, Set.mem_ofPred_eq, Fin.ext_iff, hcnt]

/-- The Lemma 2 automaton has exactly `2mq` states. -/
theorem chaseDFA_card (m q : ℕ) : Fintype.card (Fin m × Bool × Fin q) = 2 * m * q := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Occurrence-position counts are bounded by the word length. -/
theorem card_filter_posW_le (w u : List α) (p : ℕ → Prop) [DecidablePred p] :
    ((posW w u).filter p).card ≤ u.length := by
  refine (Finset.card_filter_le _ _).trans ?_
  unfold posW
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **Separation from a residue-class discrepancy (Lemma 2 + the `4.4 ln n` prime lemma):** if
`|x|, |y| ≤ n` (`n ≥ 2`), `1 ≤ |w| ≤ m`, and the numbers of occurrences of `w` at positions
`≡ i (mod m)` differ in `x` and `y`, then `sep(x, y) ≤ 2 m · 4.4 ln n`. -/
theorem chase21_sepNat_le_of_posW_residue_ne [Fintype α] [Nonempty α] {x y : List α}
    (hne : x ≠ y) (w : List α) {m : ℕ} (hm : 0 < m) (i : ℕ) (hl1 : 1 ≤ w.length)
    (hl : w.length ≤ m) {n : ℕ} (hn : 2 ≤ n) (hx : x.length ≤ n) (hy : y.length ≤ n)
    (hdiff : ((posW w x).filter fun j => j % m = i % m).card ≠
      ((posW w y).filter fun j => j % m = i % m).card) :
    (sepNat x y hne : ℝ) ≤ 2 * m * ((44 / 10 : ℝ) * Real.log n) := by
  obtain ⟨q, hq, hqle, hmod⟩ := exists_prime_ne_mod_le_44_ln hn
    ((card_filter_posW_le w x _).trans hx) ((card_filter_posW_le w y _).trans hy) hdiff
  have hxacc : x ∈ (chaseDFA w m i q hm hq.pos
      ⟨((posW w x).filter fun j => j % m = i % m).card % q, Nat.mod_lt _ hq.pos⟩).accepts :=
    (chase21_lemma2_mem_accepts_iff w i hm hq.pos hl1 hl _ x).mpr rfl
  have hyacc : y ∉ (chaseDFA w m i q hm hq.pos
      ⟨((posW w x).filter fun j => j % m = i % m).card % q, Nat.mod_lt _ hq.pos⟩).accepts :=
    fun h => hmod ((chase21_lemma2_mem_accepts_iff w i hm hq.pos hl1 hl _ y).mp h).symm
  have h1 := sepNat_le_card hne _ hxacc hyacc
  rw [chaseDFA_card] at h1
  have h2 : (sepNat x y hne : ℝ) ≤ 2 * (m : ℝ) * q := by exact_mod_cast h1
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have := mul_le_mul_of_nonneg_left hqle hm0
  linarith

end Lemma2

/-! ## Section 6: An unconditional `Õ(√n)` separating-words bound (Chase '21 §5.1) -/

/-- Positions of the symbol `true` in a binary word. -/
theorem mem_posW_true (z : List Bool) (j : ℕ) :
    j ∈ posW [true] z ↔ j < z.length ∧ z[j]? = some true := by
  simp only [posW, Finset.mem_filter, Finset.mem_range]
  simp only [OccursAt, List.length_singleton]
  constructor
  · rintro ⟨hj, _, h⟩
    exact ⟨hj, by simpa using h 0 (by omega)⟩
  · rintro ⟨hj, h⟩
    refine ⟨hj, by omega, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simpa using h

/-- **Chase '21 §5.1 warm-up, fully proved:** for distinct binary words `x, y` of length `n ≥ 2`,
`sep(x, y) ≤ 2 · (4.4 (2 + √n log 2n) log (n+1)) · (4.4 log n) = O(√n log³ n)`.

Route: `pos_1(x) ≠ pos_1(y)`; the elementary Chebyshev bound gives a differing moment of order
`≤ 1 + √n log 2n`; a prime `p = O(√n log² n)` then sees a residue-class discrepancy; a prime
`q = O(log n)` sees it modulo `q`; Lemma 2 (with `w = 1`) builds a `2pq`-state automaton. -/
theorem chase21_sqrt_separating_words {x y : List Bool} (hne : x ≠ y) {n : ℕ} (hn : 2 ≤ n)
    (hx : x.length = n) (hy : y.length = n) :
    (sepNat x y hne : ℝ) ≤
      2 * ((44 / 10 : ℝ) * ((2 + Real.sqrt n * Real.log (2 * n)) * Real.log ((n + 1 : ℕ) : ℝ))) *
        ((44 / 10 : ℝ) * Real.log n) := by
  have hAB : posW [true] x ≠ posW [true] y := by
    intro hEq
    apply hne
    apply List.ext_getElem (by rw [hx, hy])
    intro j hjx hjy
    have h1 := mem_posW_true x j
    have h2 := mem_posW_true y j
    rw [hEq] at h1
    have e : x[j]? = some true ↔ y[j]? = some true :=
      ⟨fun h => (h2.mp (h1.mpr ⟨hjx, h⟩)).2, fun h => (h1.mp (h2.mpr ⟨hjy, h⟩)).2⟩
    rw [List.getElem?_eq_getElem hjx, List.getElem?_eq_getElem hjy] at e
    simp only [Option.some.injEq] at e
    exact Bool.eq_iff_iff.mpr e
  have hA : ∀ a ∈ posW [true] x, a ≤ n := fun a ha => by
    have := ((mem_posW_true x a).mp ha).1
    omega
  have hB : ∀ b ∈ posW [true] y, b ≤ n := fun b hb => by
    have := ((mem_posW_true y b).mp hb).1
    omega
  obtain ⟨p, hp, hple, i, hi, hres⟩ := chase21_sqrt_exists_prime_residue (by omega) hAB hA hB
  have hdiff : ((posW [true] x).filter fun j => j % p = i % p).card ≠
      ((posW [true] y).filter fun j => j % p = i % p).card := by
    rw [Nat.mod_eq_of_lt hi]
    exact hres
  have hsep := chase21_sepNat_le_of_posW_residue_ne hne [true] hp.pos i le_rfl
    (by simpa using hp.one_lt.le) hn hx.le hy.le hdiff
  have hlogn : 0 ≤ (44 / 10 : ℝ) * Real.log n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have := Real.log_nonneg this
    positivity
  have := mul_le_mul_of_nonneg_right hple hlogn
  nlinarith


/-! ## Section 7: Smallness near `1` of polynomials with a high-order zero at `1`
(Chase '21 Lemma 1 = part of BEK '99 Lemma 5.4, with constant `3/2`) -/

/-- Coefficients of `f(X + 1)` for `deg f ≤ n` and `|f_i| ≤ 1`: `|[X^j] f(X+1)| ≤ (n+1) n^j / j!`. -/
theorem abs_coeff_comp_X_add_one_le {f : ℝ[X]} {n : ℕ} (hdeg : f.natDegree ≤ n)
    (hbd : ∀ i, |f.coeff i| ≤ 1) (j : ℕ) :
    |(f.comp (X + 1)).coeff j| ≤ (n + 1) * ((n : ℝ) ^ j / j.factorial) := by
  rw [coeff_comp_X_add_one f (Nat.lt_succ_of_le hdeg)]
  calc |∑ i ∈ Finset.range (n + 1), f.coeff i * (i.choose j : ℝ)|
      ≤ ∑ i ∈ Finset.range (n + 1), |f.coeff i * (i.choose j : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (n : ℝ) ^ j / j.factorial := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, Nat.abs_cast]
        have hi' : (i : ℝ) ≤ n := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : (i.choose j : ℝ) ≤ (i : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j i
        have h2 : (i : ℝ) ^ j / j.factorial ≤ (n : ℝ) ^ j / j.factorial := by gcongr
        calc |f.coeff i| * (i.choose j : ℝ) ≤ 1 * (i.choose j : ℝ) :=
              mul_le_mul_of_nonneg_right (hbd i) (by positivity)
          _ ≤ _ := by rw [one_mul]; exact h1.trans h2
    _ = (n + 1) * ((n : ℝ) ^ j / j.factorial) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- If `9 y ≤ j` (`y ≥ 0`), then `y^j / j! ≤ (e/9)^j`, via `j^j / j! ≤ e^j`. -/
theorem pow_div_factorial_le_exp_one_div_nine_pow {y : ℝ} {j : ℕ} (hy : 0 ≤ y)
    (hyj : 9 * y ≤ j) : y ^ j / j.factorial ≤ (Real.exp 1 / 9) ^ j := by
  rcases Nat.eq_zero_or_pos j with hj0 | hj
  · subst hj0
    simp
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : (j : ℝ) ^ j / j.factorial ≤ Real.exp j := Real.pow_div_factorial_le_exp (j : ℝ) hjR.le j
  have hexp : Real.exp j = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h1
  have h2 : y ^ j / j.factorial = (y / j) ^ j * ((j : ℝ) ^ j / j.factorial) := by
    rw [div_pow]
    field_simp
  have h3 : (y / j) ^ j ≤ (1 / 9) ^ j := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hjR]
    linarith
  rw [h2]
  calc (y / j) ^ j * ((j : ℝ) ^ j / j.factorial) ≤ (1 / 9) ^ j * Real.exp 1 ^ j :=
        mul_le_mul h3 h1 (by positivity) (by positivity)
    _ = (Real.exp 1 / 9) ^ j := by rw [← mul_pow]; ring_nf

/-- **Chase '21 Lemma 1 (= BEK '99 Lemma 5.4, first part), with constant `3/2`:** let
`f ∈ ℝ[X]` have degree `≤ n` (`n ≥ 1`) and coefficients in `[-1, 1]`.  If `(X - 1)^k ∣ f`, then
for every `x ∈ [1 - k/(9n), 1]`, `|f(x)| ≤ (3/2)(n + 1)(e/9)^k`.  (The paper states the bound
`(n + 1)(e/9)^k`; the factor `3/2` comes from summing the geometric tail `∑_{j ≥ k} (e/9)^j`.) -/
theorem chase21_lemma1_variant {f : ℝ[X]} {n k : ℕ} (hn : 1 ≤ n) (hdeg : f.natDegree ≤ n)
    (hbd : ∀ i, |f.coeff i| ≤ 1) (hdvd : (X - 1 : ℝ[X]) ^ k ∣ f) {x : ℝ}
    (hx1 : 1 - (k : ℝ) / (9 * n) ≤ x) (hx2 : x ≤ 1) :
    |f.eval x| ≤ (3 / 2) * (n + 1) * (Real.exp 1 / 9) ^ k := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : 0 ≤ 1 - x := by linarith
  have hnδ : 9 * (n * (1 - x)) ≤ k := by
    have h : 1 - x ≤ (k : ℝ) / (9 * n) := by linarith
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hgdeg : (f.comp (X + 1)).natDegree < n + 1 := by
    have h0 : (f.comp (X + 1)).natDegree ≤ f.natDegree * (X + 1 : ℝ[X]).natDegree :=
      Polynomial.natDegree_comp_le
    have h1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 : f.natDegree * (X + 1 : ℝ[X]).natDegree ≤ f.natDegree * 1 :=
      Nat.mul_le_mul_left _ h1
    omega
  have hlow : ∀ j < k, (f.comp (X + 1)).coeff j = 0 :=
    Polynomial.X_pow_dvd_iff.mp ((sub_one_pow_dvd_iff_X_pow_dvd_comp f k).mp hdvd)
  have heval : f.eval x = (f.comp (X + 1)).eval (-(1 - x)) := by
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    congr 1
    ring
  have he1 : Real.exp 1 / 9 < 1 := by
    have := Real.exp_one_lt_d9
    rw [div_lt_one (by norm_num)]
    linarith
  have he0 : 0 ≤ Real.exp 1 / 9 := by positivity
  rw [heval, Polynomial.eval_eq_sum_range' hgdeg]
  have hterm : ∀ j ∈ Finset.range (n + 1), |(f.comp (X + 1)).coeff j * (-(1 - x)) ^ j| ≤
      (n + 1) * (if k ≤ j then (Real.exp 1 / 9) ^ j else 0) := by
    intro j _
    split_ifs with hkj
    · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hδ0]
      have h1 := abs_coeff_comp_X_add_one_le hdeg hbd j
      have hkjR : (k : ℝ) ≤ j := by exact_mod_cast hkj
      have h2 : (n : ℝ) ^ j / j.factorial * (1 - x) ^ j ≤ (Real.exp 1 / 9) ^ j := by
        have := pow_div_factorial_le_exp_one_div_nine_pow (y := n * (1 - x)) (j := j)
          (by positivity) (by linarith)
        rw [mul_pow] at this
        calc (n : ℝ) ^ j / j.factorial * (1 - x) ^ j = (n : ℝ) ^ j * (1 - x) ^ j / j.factorial := by
              ring
          _ ≤ _ := this
      calc |(f.comp (X + 1)).coeff j| * (1 - x) ^ j
          ≤ (n + 1) * ((n : ℝ) ^ j / j.factorial) * (1 - x) ^ j :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (n + 1) * ((n : ℝ) ^ j / j.factorial * (1 - x) ^ j) := by ring
        _ ≤ (n + 1) * (Real.exp 1 / 9) ^ j := mul_le_mul_of_nonneg_left h2 (by positivity)
    · push Not at hkj
      rw [hlow j hkj, zero_mul, abs_zero, mul_zero]
  have hfilt : (Finset.range (n + 1)).filter (fun j => k ≤ j) = Finset.Ico k (n + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  calc |∑ j ∈ Finset.range (n + 1), (f.comp (X + 1)).coeff j * (-(1 - x)) ^ j|
      ≤ ∑ j ∈ Finset.range (n + 1), |(f.comp (X + 1)).coeff j * (-(1 - x)) ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n + 1) * (if k ≤ j then (Real.exp 1 / 9) ^ j else 0) :=
        Finset.sum_le_sum hterm
    _ = (n + 1) * ∑ j ∈ Finset.Ico k (n + 1), (Real.exp 1 / 9) ^ j := by
        rw [← Finset.mul_sum, ← Finset.sum_filter, hfilt]
    _ ≤ (n + 1) * ((Real.exp 1 / 9) ^ k / (1 - Real.exp 1 / 9)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one he0 he1
    _ ≤ (n + 1) * ((3 / 2) * (Real.exp 1 / 9) ^ k) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        have hp : 0 ≤ (Real.exp 1 / 9) ^ k := by positivity
        have := Real.exp_one_lt_d9
        nlinarith
    _ = (3 / 2) * (n + 1) * (Real.exp 1 / 9) ^ k := by ring

/-- **Proposition 6.1-type contrapositive:** under the hypotheses of `chase21_lemma1_variant`,
a single point `x ∈ [1 - k/(9n), 1]` with `|f(x)| > (3/2)(n+1)(e/9)^k` rules out
`(X - 1)^k ∣ f`.  Chase '21 Proposition 6.1 combines exactly this with the analytic lower bound of
Theorem 4, which is **not** proved here. -/
theorem chase21_not_dvd_of_large_near_one {f : ℝ[X]} {n k : ℕ} (hn : 1 ≤ n)
    (hdeg : f.natDegree ≤ n) (hbd : ∀ i, |f.coeff i| ≤ 1) {x : ℝ}
    (hx1 : 1 - (k : ℝ) / (9 * n) ≤ x) (hx2 : x ≤ 1)
    (hbig : (3 / 2) * (n + 1) * (Real.exp 1 / 9) ^ k < |f.eval x|) :
    ¬ (X - 1 : ℝ[X]) ^ k ∣ f := fun hdvd =>
  absurd (chase21_lemma1_variant hn hdeg hbd hdvd hx1 hx2) (not_le.mpr hbig)


/-! ## Section 8: Separated occurrence sets and the sparse normal form of `f_{A,B}` -/

section Separation

variable {α : Type*} [DecidableEq α]

/-- `w` has period `e`: `w[k] = w[k + e]` whenever both are defined. -/
def HasPeriod (w : List α) (e : ℕ) : Prop := ∀ k, k + e < w.length → w[k]? = w[k + e]?

omit [DecidableEq α] in
/-- Two overlapping occurrences of `w` at `j < j'` force `w` to have period `j' - j`. -/
theorem hasPeriod_of_occursAt {w u : List α} {j j' : ℕ} (hj : OccursAt w u j)
    (hj' : OccursAt w u j') (hlt : j < j') : HasPeriod w (j' - j) := by
  intro k hk
  have h1 := hj.2 (k + (j' - j)) hk
  have h2 := hj'.2 k (by omega)
  rw [show j + (k + (j' - j)) = j' + k by omega] at h1
  rw [← h2, h1]

/-- **Separated occurrence sets (Chase '21, proof of Theorem 1):** if `|w| > d` and `w` has no
period in `[1, d]`, then any two distinct occurrences of `w` in `u` are more than `d` apart, i.e.
`pos_w(u)` is `(d + 1)`-separated.  (The paper takes `|w| = 2n^{1/3}` with no period
`≤ n^{1/3}`; the existence of such a `w` distinguishing `x` and `y` is Robson '89, Lemmas 1–2,
which is not formalized here.) -/
theorem posW_separated_of_aperiodic {w u : List α} {d : ℕ}
    (haper : ∀ e, 1 ≤ e → e ≤ d → ¬ HasPeriod w e) {j j' : ℕ} (hj : j ∈ posW w u)
    (hj' : j' ∈ posW w u) (hlt : j < j') : d < j' - j := by
  by_contra hle
  push Not at hle
  have hoj := (Finset.mem_filter.mp hj).2
  have hoj' := (Finset.mem_filter.mp hj').2
  exact haper (j' - j) (by omega) hle (hasPeriod_of_occursAt hoj hoj' hlt)

end Separation

/-- `A` is `d`-separated: distinct elements differ by at least `d` (Chase '21, Section 4). -/
def IsSeparated (A : Finset ℕ) (d : ℕ) : Prop := ∀ a ∈ A, ∀ a' ∈ A, a < a' → d ≤ a' - a

/-- **Sparse normal form (Chase '21, proof of Theorem 6):** if `A, B` are `d`-separated and `r` is
any index with `[X^r] f_{A,B} ≠ 0`, then on the window `(r, r + d)` every coefficient of `f_{A,B}`
is `0` or `-[X^r] f_{A,B}`, and at most one of them is nonzero.  Taking `r` minimal, this says
`± X^{-r} f_{A,B} = 1 - ε X^{d'} + (terms of degree ≥ d)` with `ε ∈ {0, 1}`, `1 ≤ d' < d`: the
family `P^µ_n` of Theorems 4–5 (for `d = n^µ`). -/
theorem sparsePoly_separated_normal_form (R : Type*) [CommRing R] {A B : Finset ℕ} {d r : ℕ}
    (hA : IsSeparated A d) (hB : IsSeparated B d) (hr : (sparsePoly R A B).coeff r ≠ 0) :
    (∀ i, r < i → i < r + d → (sparsePoly R A B).coeff i = 0 ∨
        (sparsePoly R A B).coeff i = -(sparsePoly R A B).coeff r) ∧
      (∀ i i', r < i → i < i' → i' < r + d →
        (sparsePoly R A B).coeff i = 0 ∨ (sparsePoly R A B).coeff i' = 0) := by
  simp only [coeff_sparsePoly] at hr ⊢
  by_cases hrA : r ∈ A <;> by_cases hrB : r ∈ B
  · simp [hrA, hrB] at hr
  · have hnA : ∀ i, r < i → i < r + d → i ∉ A := fun i h1 h2 hi => by
      have := hA r hrA i hi h1
      omega
    refine ⟨fun i h1 h2 => ?_, fun i i' h1 h2 h3 => ?_⟩
    · by_cases hiB : i ∈ B <;> simp [hrA, hrB, hnA i h1 h2, hiB]
    · by_cases hiB : i ∈ B
      · by_cases hi'B : i' ∈ B
        · have := hB i hiB i' hi'B h2
          omega
        · right
          simp [hnA i' (by omega) h3, hi'B]
      · left
        simp [hnA i h1 (by omega), hiB]
  · have hnB : ∀ i, r < i → i < r + d → i ∉ B := fun i h1 h2 hi => by
      have := hB r hrB i hi h1
      omega
    refine ⟨fun i h1 h2 => ?_, fun i i' h1 h2 h3 => ?_⟩
    · by_cases hiA : i ∈ A <;> simp [hrA, hrB, hnB i h1 h2, hiA]
    · by_cases hiA : i ∈ A
      · by_cases hi'A : i' ∈ A
        · have := hA i hiA i' hi'A h2
          omega
        · right
          simp [hnB i' (by omega) h3, hi'A]
      · left
        simp [hnB i h1 (by omega), hiA]
  · simp [hrA, hrB] at hr


/-! ## Section 9: Fine–Wilf Periodicity, Robson '89 Aperiodic Extensions, and Early Mismatches -/

section FineWilfAndRobson

/-- Auxiliary strong induction for Fine–Wilf: if `p, q ≥ 1` are periods of `w` with `p + q ≤ |w|`,
then `gcd p q` is a period of `w`. -/
private theorem hasPeriod_gcd_aux {α : Type*} {w : List α} :
    ∀ s p q : ℕ, p + q = s → 1 ≤ p → 1 ≤ q → p + q ≤ w.length →
      HasPeriod w p → HasPeriod w q → HasPeriod w (Nat.gcd p q) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p q hs hp hq hlen hpp hpq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have hsub : HasPeriod w (q - p) := by
        intro k hk
        rcases Nat.lt_or_ge k p with hkp | hpk
        · have h1 := hpq k (by omega)
          have h2 := hpp (k + (q - p)) (by omega)
          rw [show k + (q - p) + p = k + q by omega] at h2
          exact h1.trans h2.symm
        · have h1 := hpp (k - p) (by omega)
          have h2 := hpq (k - p) (by omega)
          rw [show k - p + p = k by omega] at h1
          rw [show k - p + q = k + (q - p) by omega] at h2
          exact h1.symm.trans h2
      have hgcd : Nat.gcd p q = Nat.gcd p (q - p) := by
        conv_lhs => rw [show q = (q - p) + p by omega, Nat.gcd_add_self_right]
      rw [hgcd]
      exact ih (p + (q - p)) (by omega) p (q - p) rfl hp (by omega) (by omega) hpp hsub
    · simpa using hpp
    · have hsub : HasPeriod w (p - q) := by
        intro k hk
        rcases Nat.lt_or_ge k q with hkq | hqk
        · have h1 := hpp k (by omega)
          have h2 := hpq (k + (p - q)) (by omega)
          rw [show k + (p - q) + q = k + p by omega] at h2
          exact h1.trans h2.symm
        · have h1 := hpq (k - q) (by omega)
          have h2 := hpp (k - q) (by omega)
          rw [show k - q + q = k by omega] at h1
          rw [show k - q + p = k + (p - q) by omega] at h2
          exact h1.symm.trans h2
      have hgcd : Nat.gcd p q = Nat.gcd (p - q) q := by
        conv_lhs => rw [show p = (p - q) + q by omega, Nat.gcd_add_self_left]
      rw [hgcd]
      exact ih ((p - q) + q) (by omega) (p - q) q rfl (by omega) hq (by omega) hsub hpq

/-- **Fine–Wilf Periodicity Lemma (for `p + q ≤ |w|`):** if `w` has positive periods `p` and `q`
with `p + q ≤ w.length`, then `w` has period `Nat.gcd p q`. -/
theorem hasPeriod_gcd_of_hasPeriod {α : Type*} {w : List α} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlen : p + q ≤ w.length) (hpp : HasPeriod w p) (hpq : HasPeriod w q) :
    HasPeriod w (Nat.gcd p q) :=
  hasPeriod_gcd_aux (p + q) p q rfl hp hq hlen hpp hpq

/-- Stepping along multiples of a period `g`: `w[a]? = w[a + m * g]?` whenever `a + m * g < |w|`. -/
theorem hasPeriod_mul {α : Type*} {w : List α} {g : ℕ} (hg : HasPeriod w g) :
    ∀ m a, a + m * g < w.length → w[a]? = w[a + m * g]? := by
  intro m
  induction m with
  | zero => intro a _; simp
  | succ m ih =>
    intro a ha
    have h1 := ih a (by rw [Nat.add_one_mul] at ha; omega)
    have h2 := hg (a + m * g) (by rw [show a + m * g + g = a + (m + 1) * g by ring]; exact ha)
    rw [show a + m * g + g = a + (m + 1) * g by ring] at h2
    exact h1.trans h2

/-- Any period of `w ++ [b]` is also a period of `w`. -/
theorem hasPeriod_of_append_singleton {α : Type*} {w : List α} {b : α} {e : ℕ}
    (h : HasPeriod (w ++ [b]) e) : HasPeriod w e := by
  intro k hk
  have h1 := h k (by simp; omega)
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left hk] at h1
  exact h1

/-- **Robson '89 Lemmas 1–2 (Aperiodic One-Bit Extension, used in Chase '21 Proofs of Theorem 1
and Proposition 6.3):** for any `d ≥ 1` and any binary word `w₀` of length `2d - 1`, at least one
of `w₀ ++ [false]` and `w₀ ++ [true]` has no period in `[1, d]`. -/
theorem exists_aperiodic_extension_bool {d : ℕ} (hd : 1 ≤ d) (w₀ : List Bool)
    (hw₀ : w₀.length = 2 * d - 1) :
    ∃ b : Bool, ∀ e, 1 ≤ e → e ≤ d → ¬ HasPeriod (w₀ ++ [b]) e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp1, hpd, hpp⟩ := hcon false
  obtain ⟨q, hq1, hqd, hpq⟩ := hcon true
  have hlast_p : w₀[w₀.length - p]? = some false := by
    have h := hpp (w₀.length - p) (by simp; omega)
    rw [List.getElem?_append_left (by omega),
      show w₀.length - p + p = w₀.length by omega] at h
    simpa using h
  have hlast_q : w₀[w₀.length - q]? = some true := by
    have h := hpq (w₀.length - q) (by simp; omega)
    rw [List.getElem?_append_left (by omega),
      show w₀.length - q + q = w₀.length by omega] at h
    simpa using h
  have hp0 : HasPeriod w₀ p := hasPeriod_of_append_singleton hpp
  have hq0 : HasPeriod w₀ q := hasPeriod_of_append_singleton hpq
  have heq : w₀[w₀.length - p]? = w₀[w₀.length - q]? := by
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have hgcd : HasPeriod w₀ (Nat.gcd p q) :=
        hasPeriod_gcd_of_hasPeriod hp1 hq1 (by omega) hp0 hq0
      obtain ⟨kp, hkp⟩ := Nat.gcd_dvd_left p q
      obtain ⟨kq, hkq⟩ := Nat.gcd_dvd_right p q
      have hdiff : w₀.length - p = (w₀.length - q) + (kq - kp) * Nat.gcd p q := by
        have hle : kp ≤ kq := by
          have hgpos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
          nlinarith
        have hmul : (kq - kp) * Nat.gcd p q = q - p := by
          rw [Nat.sub_mul, mul_comm kq, mul_comm kp]
          omega
        omega
      rw [hdiff]
      exact (hasPeriod_mul hgcd (kq - kp) (w₀.length - q) (by omega)).symm
    · rfl
    · have hgcd : HasPeriod w₀ (Nat.gcd p q) :=
        hasPeriod_gcd_of_hasPeriod hp1 hq1 (by omega) hp0 hq0
      obtain ⟨kp, hkp⟩ := Nat.gcd_dvd_left p q
      obtain ⟨kq, hkq⟩ := Nat.gcd_dvd_right p q
      have hdiff : w₀.length - q = (w₀.length - p) + (kp - kq) * Nat.gcd p q := by
        have hle : kq ≤ kp := by
          have hgpos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
          nlinarith
        have hmul : (kp - kq) * Nat.gcd p q = p - q := by
          rw [Nat.sub_mul, mul_comm kp, mul_comm kq]
          omega
        omega
      rw [hdiff]
      exact hasPeriod_mul hgcd (kp - kq) (w₀.length - p) (by omega)
  rw [hlast_p, hlast_q] at heq
  simp at heq

/-- **Chase '21 Theorem 1 & Proposition 6.3 pattern-extraction step:** if distinct binary words
`x, y` of length `n` agree on the first `2d - 1` indices (`1 ≤ d`, `2d ≤ n`), then there is a
word `w` of length `2d` such that `posW w x ≠ posW w y` and both `posW w x` and `posW w y` are
`(d + 1)`-separated. -/
theorem chase21_exists_separated_posW_ne {x y : List Bool} {n d : ℕ} (hne : x ≠ y)
    (hx : x.length = n) (hy : y.length = n) (hd : 1 ≤ d)
    (hpref : ∀ j < 2 * d - 1, x[j]? = y[j]?) :
    ∃ w : List Bool, w.length = 2 * d ∧ posW w x ≠ posW w y ∧
      IsSeparated (posW w x) (d + 1) ∧ IsSeparated (posW w y) (d + 1) := by
  have hex : ∃ i, i < n ∧ x[i]? ≠ y[i]? := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply List.ext_getElem (by omega)
    intro i hix hiy
    have h := hcon i (by omega)
    rw [List.getElem?_eq_getElem hix, List.getElem?_eq_getElem hiy] at h
    exact Option.some.inj h
  classical
  let i := Nat.find hex
  have hi_spec := Nat.find_spec hex
  have hi_min : ∀ j < i, x[j]? = y[j]? := fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    exact this (by omega)
  have hi_ge : 2 * d - 1 ≤ i := by
    by_contra hlt
    push Not at hlt
    exact hi_spec.2 (hpref i hlt)
  let s := i - (2 * d - 1)
  let w₀ := (x.drop s).take (2 * d - 1)
  have hw₀_len : w₀.length = 2 * d - 1 := by
    simp only [w₀, List.length_take, List.length_drop, hx]
    omega
  obtain ⟨b, hb⟩ := exists_aperiodic_extension_bool hd w₀ hw₀_len
  let w := w₀ ++ [b]
  have hw_len : w.length = 2 * d := by simp [w, hw₀_len]; omega
  have hsepX : IsSeparated (posW w x) (d + 1) := fun a ha a' ha' hlt =>
    posW_separated_of_aperiodic hb ha ha' hlt
  have hsepY : IsSeparated (posW w y) (d + 1) := fun a ha a' ha' hlt =>
    posW_separated_of_aperiodic hb ha ha' hlt
  have hpref_xy : ∀ k < 2 * d - 1, x[s + k]? = w₀[k]? ∧ y[s + k]? = w₀[k]? := by
    intro k hk
    have hxw : x[s + k]? = w₀[k]? := by
      simp only [w₀, List.getElem?_take_of_lt hk, List.getElem?_drop]
    have hxy : x[s + k]? = y[s + k]? := hi_min (s + k) (by omega)
    exact ⟨hxw, hxy.symm.trans hxw⟩
  have hne_pos : posW w x ≠ posW w y := by
    intro hEq
    have hmem : s ∈ posW w x ↔ s ∈ posW w y := by rw [hEq]
    have hocc_iff : ∀ z : List Bool, z.length = n → (∀ k < 2 * d - 1, z[s + k]? = w₀[k]?) →
        (s ∈ posW w z ↔ z[i]? = some b) := by
      intro z hz hzk
      simp only [posW, Finset.mem_filter, Finset.mem_range]
      simp only [OccursAt, hz, hw_len]
      constructor
      · rintro ⟨_, _, h2⟩
        have hlast := h2 (2 * d - 1) (by omega)
        rw [show s + (2 * d - 1) = i by omega] at hlast
        have hwb : w[2 * d - 1]? = some b := by
          simp only [w]
          rw [List.getElem?_append_right (by omega), hw₀_len, Nat.sub_self]
          simp
        rw [hwb] at hlast
        exact hlast
      · intro hzi
        refine ⟨by omega, by omega, fun k hk => ?_⟩
        rcases Nat.lt_or_ge k (2 * d - 1) with hk' | hk'
        · rw [hzk k hk']
          simp only [w]
          rw [List.getElem?_append_left (by omega)]
        · have hk_eq : k = 2 * d - 1 := by omega
          subst hk_eq
          rw [show s + (2 * d - 1) = i by omega, hzi]
          simp only [w]
          rw [List.getElem?_append_right (by omega), hw₀_len, Nat.sub_self]
          simp
    have h1 := (hocc_iff x hx (fun k hk => (hpref_xy k hk).1)).symm.trans
      (hmem.trans (hocc_iff y hy (fun k hk => (hpref_xy k hk).2)))
    rw [List.getElem?_eq_getElem (by omega : i < x.length),
      List.getElem?_eq_getElem (by omega : i < y.length)] at h1
    have hxi : x[i]'(by omega) ≠ y[i]'(by omega) := by
      intro heq
      apply hi_spec.2
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), heq]
    cases hbx : x[i]'(by omega) <;> cases hby : y[i]'(by omega) <;> cases b <;> simp_all
  exact ⟨w, hw_len, hne_pos, hsepX, hsepY⟩

/-- Early-mismatch `(i + 3)`-state DFA: checks whether the `i`-th symbol of the input equals `a`
(states `0..i` count prefix symbols, `i + 1` is the accept sink, `i + 2` is the reject sink). -/
def nthSymbolDFA {α : Type*} [DecidableEq α] (i : ℕ) (a : α) : DFA α (Fin (i + 3)) where
  step s b :=
    if h : s.val < i then ⟨s.val + 1, by omega⟩
    else if s.val = i then (if b = a then ⟨i + 1, by omega⟩ else ⟨i + 2, by omega⟩)
    else s
  start := ⟨0, by omega⟩
  accept := {⟨i + 1, by omega⟩}

/-- Evaluation of `nthSymbolDFA` on any word `u`: accepts iff `u[i]? = some a`. -/
theorem nthSymbolDFA_eval {α : Type*} [DecidableEq α] (i : ℕ) (a : α) (u : List α) :
    (nthSymbolDFA i a).eval u =
      if h : u.length ≤ i then ⟨u.length, by omega⟩
      else if u[i]? = some a then ⟨i + 1, by omega⟩
      else ⟨i + 2, by omega⟩ := by
  induction u using List.reverseRecOn with
  | nil => simp [DFA.eval, nthSymbolDFA]
  | append_singleton u b ih =>
    rw [DFA.eval_append_singleton, ih]
    have hlen : (u ++ [b]).length = u.length + 1 := by simp
    rcases lt_trichotomy u.length i with hlt | heq | hgt
    · have h1 : u.length ≤ i := hlt.le
      simp [nthSymbolDFA, hlt, h1]
    · have h1 : u.length ≤ i := heq.le
      have h2 : ¬ (u ++ [b]).length ≤ i := by omega
      have hget : (u ++ [b])[i]? = some b := by
        rw [← heq, List.getElem?_append_right le_rfl]; simp
      simp only [h1, h2, ↓reduceDIte, hget, Option.some.injEq]
      by_cases hba : b = a <;> simp [nthSymbolDFA, heq, hba]
    · have h1 : ¬ u.length ≤ i := by omega
      have h2 : ¬ (u ++ [b]).length ≤ i := by omega
      have hget : (u ++ [b])[i]? = u[i]? := List.getElem?_append_left hgt
      simp only [h1, h2, ↓reduceDIte, hget]
      by_cases hu : u[i]? = some a <;> simp [nthSymbolDFA, hu]

/-- If `x, y` disagree at position `i` (`x[i]? = some a ≠ y[i]?`), then `sepNat x y ≤ i + 3`.
(This discharges the "early mismatch `i < 2 n^{1/3}`" branch of Chase '21 Proof of Theorem 1.) -/
theorem sepNat_le_first_diff {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {x y : List α} (hne : x ≠ y) {i : ℕ} {a : α} (hx : x[i]? = some a) (hy : y[i]? ≠ some a) :
    sepNat x y hne ≤ i + 3 := by
  have hxi : i < x.length := by
    by_contra h
    push Not at h
    rw [List.getElem?_eq_none h] at hx
    simp at hx
  have haccx : x ∈ (nthSymbolDFA i a).accepts := by
    rw [DFA.mem_accepts, nthSymbolDFA_eval]
    have h1 : ¬ x.length ≤ i := by omega
    simp only [h1, ↓reduceDIte, ite_eq_left hx]
    rfl
  have haccy : y ∉ (nthSymbolDFA i a).accepts := by
    rw [DFA.mem_accepts, nthSymbolDFA_eval]
    simp only [nthSymbolDFA, Set.mem_singleton_iff]
    by_cases hyl : y.length ≤ i
    · simp only [hyl, ↓reduceDIte]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [hyl, ↓reduceDIte, ite_eq_right hy]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact sepNat_le_of_fin hne (nthSymbolDFA i a) haccx haccy

end FineWilfAndRobson

/-! ## Section 10: Borwein–Erdélyi–Kós '99 Analytic Lower Bound on `[1 - a, 1]` and Sharp `O(√n)`
Vanishing Order at `1` -/

section BEK99Analytic

/-- Any polynomial `f : ℂ[X]` with `‖f.coeff i‖ ≤ 1` satisfies `‖f.eval z‖ ≤ 1 / (1 - ‖z‖)` on
the open unit disk `‖z‖ < 1`. -/
theorem norm_eval_le_inv_one_sub {f : ℂ[X]} (hbd : ∀ i, ‖f.coeff i‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖f.eval z‖ ≤ 1 / (1 - ‖z‖) := by
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i * z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖z‖ ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        calc ‖f.coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ i :=
              mul_le_mul_of_nonneg_right (hbd i) (by positivity)
          _ = ‖z‖ ^ i := one_mul _
    _ = (1 - ‖z‖ ^ (f.natDegree + 1)) / (1 - ‖z‖) := by
        have h := geom_sum_eq (ne_of_lt hz) (f.natDegree + 1)
        rw [h]
        have hne : ‖z‖ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hz)
        have hne' : 1 - ‖z‖ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz)
        field_simp
        ring
    _ ≤ 1 / (1 - ‖z‖) := by
        gcongr
        have : 0 ≤ ‖z‖ ^ (f.natDegree + 1) := by positivity
        linarith

/-- Solving the Joukowsky equation `(w + w⁻¹) / 2 = u` for `‖u‖ ≤ 1 / 3` gives a preimage `w`
with `1 ≤ ‖w‖ ≤ √2`. -/
private theorem exists_joukowsky_preimage {u : ℂ} (hu : ‖u‖ ≤ 1 / 3) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ Real.sqrt 2 ∧ (w + w⁻¹) / 2 = u := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - 1) (by norm_num : 0 < 2)
  have hsnorm : ‖s‖ ^ 2 ≤ 10 / 9 := by
    have h1 : ‖s‖ ^ 2 = ‖u ^ 2 - 1‖ := by rw [← norm_pow, hs]
    rw [h1]
    calc ‖u ^ 2 - 1‖ ≤ ‖u ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖u‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
      _ ≤ (1 / 3) ^ 2 + 1 := by nlinarith [norm_nonneg u]
      _ = 10 / 9 := by norm_num
  have hsle : ‖s‖ ≤ 53 / 50 := by
    have h0 : 0 ≤ ‖s‖ := norm_nonneg s
    nlinarith
  let w₁ := u + s
  let w₂ := u - s
  have hprod : w₁ * w₂ = 1 := by
    dsimp [w₁, w₂]
    linear_combination -hs
  have hw₁_ne : w₁ ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hw₂_ne : w₂ ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hw₁_inv : w₁⁻¹ = w₂ := inv_eq_of_mul_eq_one_right hprod
  have hw₂_inv : w₂⁻¹ = w₁ := inv_eq_of_mul_eq_one_left hprod
  have hnorm_prod : ‖w₁‖ * ‖w₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have hbound : ∀ w : ℂ, ‖w‖ ≤ ‖u‖ + ‖s‖ → ‖w‖ ≤ Real.sqrt 2 := fun w hw => by
    have h1 : ‖w‖ ≤ 209 / 150 := by linarith
    have h2 : (209 / 150 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 209 / 150)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact h1.trans h2
  rcases le_or_gt 1 ‖w₁‖ with h1 | h1
  · refine ⟨w₁, h1, hbound w₁ (norm_add_le u s), ?_⟩
    rw [hw₁_inv]
    dsimp [w₁, w₂]
    ring
  · have h2 : 1 ≤ ‖w₂‖ := by
      have h0 : 0 ≤ ‖w₁‖ := norm_nonneg w₁
      nlinarith
    refine ⟨w₂, h2, hbound w₂ (norm_sub_le u s), ?_⟩
    rw [hw₂_inv]
    dsimp [w₁, w₂]
    ring

/-- **BEK '99 Corollary 5.3 / Chase '21 Lemma 6 (Disk-to-Interval Interpolation via Joukowsky +
Hadamard Three-Lines):** let `f : ℂ[X]` satisfy `‖f.coeff i‖ ≤ 1` for all `i`, and suppose
`‖f.eval x‖ ≤ M` for every real `x ∈ [1 - a, 1]` (`0 < a ≤ 1`, `0 ≤ M`).  Then for every complex
`z` in the closed disk `‖z - (1 - 3a/4)‖ ≤ a/12`,
`‖f.eval z‖ ≤ max M (√(M · 16 / (7a)))`. -/
theorem bek99_disk_le_of_interval_bound {f : ℂ[X]} (hbd : ∀ i, ‖f.coeff i‖ ≤ 1) {a M : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, 1 - a ≤ x → x ≤ 1 → ‖f.eval (x : ℂ)‖ ≤ M)
    {z : ℂ} (hz : ‖z - ((1 - 3 * a / 4 : ℝ) : ℂ)‖ ≤ a / 12) :
    ‖f.eval z‖ ≤ max M (Real.sqrt (M * (16 / (7 * a)))) := by
  let c₀ : ℝ := 1 - 3 * a / 4
  let L : ℝ := a / 4
  have hL0 : 0 < L := by positivity
  let ψ : ℂ → ℂ := fun ζ => (c₀ : ℂ) + (L / 2 : ℂ) * (Complex.exp ζ + Complex.exp (-ζ))
  let F : ℂ → ℂ := fun ζ => f.eval (ψ ζ)
  have hψ_strip : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.log 2),
      ‖ψ ζ‖ ≤ 1 - 7 * a / 16 := by
    intro ζ hζ
    have hre0 : 0 ≤ ζ.re := hζ.1
    have hre1 : ζ.re ≤ Real.log 2 := hζ.2
    have he1 : ‖Complex.exp ζ‖ ≤ 2 := by
      rw [Complex.norm_exp]
      calc Real.exp ζ.re ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hre1
        _ = 2 := Real.exp_log (by norm_num)
    have he2 : ‖Complex.exp (-ζ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hsum : ‖Complex.exp ζ + Complex.exp (-ζ)‖ ≤ 5 / 2 := by
      have hexp_sum : Real.exp ζ.re + Real.exp (-ζ.re) ≤ 5 / 2 := by
        have hpos : 0 < Real.exp ζ.re := Real.exp_pos _
        have hge1 : 1 ≤ Real.exp ζ.re := Real.one_le_exp hre0
        have hle2 : Real.exp ζ.re ≤ 2 := by
          calc Real.exp ζ.re ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hre1
            _ = 2 := Real.exp_log (by norm_num)
        rw [Real.exp_neg]
        have hstep : Real.exp ζ.re + (Real.exp ζ.re)⁻¹ - 5 / 2 =
            (2 * Real.exp ζ.re - 1) * (Real.exp ζ.re - 2) / (2 * Real.exp ζ.re) := by
          field_simp
          ring
        have hnum : (2 * Real.exp ζ.re - 1) * (Real.exp ζ.re - 2) ≤ 0 := by nlinarith
        have hdiv : (2 * Real.exp ζ.re - 1) * (Real.exp ζ.re - 2) / (2 * Real.exp ζ.re) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
        linarith
      calc ‖Complex.exp ζ + Complex.exp (-ζ)‖
          ≤ ‖Complex.exp ζ‖ + ‖Complex.exp (-ζ)‖ := norm_add_le _ _
        _ = Real.exp ζ.re + Real.exp (-ζ.re) := by rw [Complex.norm_exp, Complex.norm_exp,
            Complex.neg_re]
        _ ≤ 5 / 2 := hexp_sum
    have hc0_pos : 0 ≤ c₀ := by dsimp [c₀]; linarith
    calc ‖ψ ζ‖ ≤ ‖(c₀ : ℂ)‖ + ‖(L / 2 : ℂ) * (Complex.exp ζ + Complex.exp (-ζ))‖ := norm_add_le _ _
      _ = c₀ + (L / 2) * ‖Complex.exp ζ + Complex.exp (-ζ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0_pos, norm_mul,
            show (L / 2 : ℂ) = ((L / 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ c₀ + (L / 2) * (5 / 2) := by gcongr
      _ = 1 - 7 * a / 16 := by dsimp [c₀, L]; ring
  have hF_strip : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.log 2),
      ‖F ζ‖ ≤ 16 / (7 * a) := by
    intro ζ hζ
    have h1 := hψ_strip ζ hζ
    have hlt : ‖ψ ζ‖ < 1 := by linarith
    calc ‖F ζ‖ ≤ 1 / (1 - ‖ψ ζ‖) := norm_eval_le_inv_one_sub hbd hlt
      _ ≤ 1 / (1 - (1 - 7 * a / 16)) := by gcongr; linarith
      _ = 16 / (7 * a) := by field_simp; ring
  have hF_left : ∀ ζ ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖F ζ‖ ≤ M := by
    intro ζ hζ
    have hre : ζ.re = 0 := hζ
    set y : ℝ := ζ.im
    have hζ_eq : ζ = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre, y]
    have hcos : (Complex.exp ζ + Complex.exp (-ζ)) / 2 = ((Real.cos y : ℝ) : ℂ) := by
      rw [hζ_eq, Complex.ofReal_cos, Complex.cos]
      congr 1
      ring_nf
    have hψ_eq : ψ ζ = ((c₀ + L * Real.cos ζ.im : ℝ) : ℂ) := by
      dsimp [ψ]
      have : (L / 2 : ℂ) * (Complex.exp ζ + Complex.exp (-ζ)) =
          (L : ℂ) * ((Complex.exp ζ + Complex.exp (-ζ)) / 2) := by ring
      rw [this, hcos]
      push_cast
      ring
    rw [show F ζ = f.eval (ψ ζ) from rfl, hψ_eq]
    have hc_le : |Real.cos ζ.im| ≤ 1 := Real.abs_cos_le_one ζ.im
    have hc1 : -1 ≤ Real.cos ζ.im := (abs_le.mp hc_le).1
    have hc2 : Real.cos ζ.im ≤ 1 := (abs_le.mp hc_le).2
    exact hM (c₀ + L * Real.cos ζ.im) (by dsimp [c₀, L]; nlinarith) (by dsimp [c₀, L]; nlinarith)
  have hF_right : ∀ ζ ∈ Complex.re ⁻¹' {Real.log 2}, ‖F ζ‖ ≤ 16 / (7 * a) := fun ζ hζ =>
    hF_strip ζ ⟨(Real.log_pos (by norm_num)).le.trans (le_of_eq hζ.symm), le_of_eq hζ⟩
  have hF_diff : Differentiable ℂ F := by
    have hψ_diff : Differentiable ℂ ψ :=
      ((Complex.differentiable_exp.add (Complex.differentiable_exp.comp differentiable_neg)).const_mul
        _).const_add _
    exact f.differentiable.comp hψ_diff
  have hF_bdd : BddAbove ((norm ∘ F) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.log 2)) :=
    ⟨16 / (7 * a), by rintro _ ⟨ζ, hζ, rfl⟩; exact hF_strip ζ hζ⟩
  -- Solve Joukowsky for `u = (z - c₀) / L`
  let u : ℂ := (z - (c₀ : ℂ)) / (L : ℂ)
  have hu : ‖u‖ ≤ 1 / 3 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_iff₀ hL0]
    dsimp [c₀, L] at hz ⊢
    linarith
  obtain ⟨w, hw1, hw2, hwu⟩ := exists_joukowsky_preimage hu
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw1
    linarith
  let ζ₀ := Complex.log w
  have hζ₀_re0 : 0 ≤ ζ₀.re := by
    rw [Complex.log_re]
    exact Real.log_nonneg hw1
  have hζ₀_re1 : ζ₀.re ≤ Real.log 2 / 2 := by
    rw [Complex.log_re, ← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.log_le_log (by linarith) hw2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hζ₀_mem : ζ₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.log 2) :=
    ⟨hζ₀_re0, by linarith⟩
  have hψ_ζ₀ : ψ ζ₀ = z := by
    dsimp [ψ]
    rw [Complex.exp_neg, Complex.exp_log hw_ne]
    have h1 : (L / 2 : ℂ) * (w + w⁻¹) = (L : ℂ) * ((w + w⁻¹) / 2) := by ring
    rw [h1, hwu]
    dsimp [u]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
    field_simp [hLc]
    ring
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hlog2_pos hζ₀_mem hF_diff.diffContOnCl hF_bdd hF_left hF_right
  rw [show F ζ₀ = f.eval z by dsimp [F]; rw [hψ_ζ₀]] at hhad
  simp only [sub_zero] at hhad
  set t : ℝ := ζ₀.re / Real.log 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  set B : ℝ := 16 / (7 * a)
  have hB0 : 0 < B := by positivity
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · have h0pow : (0 : ℝ) ^ (1 - t) = 0 := Real.zero_rpow (by linarith)
    rw [h0pow, zero_mul] at hhad
    exact hhad.trans (le_max_of_le_left le_rfl)
  · rcases le_or_gt M B with hMB | hBM
    · refine hhad.trans (le_max_of_le_right ?_)
      have hratio : 1 ≤ B / M := (one_le_div hMpos).mpr hMB
      have hpow_le : (B / M) ^ t ≤ (B / M) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hratio ht1
      have hrew : M ^ (1 - t) * B ^ t = M * (B / M) ^ t := by
        rw [Real.rpow_sub hMpos, Real.rpow_one, Real.div_rpow hB0.le hMpos.le]
        have : M ^ t ≠ 0 := (Real.rpow_pos_of_pos hMpos t).ne'
        field_simp
      have hsqrt : M * (B / M) ^ (1 / 2 : ℝ) = Real.sqrt (M * B) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div hB0.le,
          show M * (Real.sqrt B / Real.sqrt M) = (M / Real.sqrt M) * Real.sqrt B by ring,
          Real.div_sqrt, ← Real.sqrt_mul hMpos.le]
      rw [hrew, ← hsqrt]
      exact mul_le_mul_of_nonneg_left hpow_le hMpos.le
    · refine hhad.trans (le_max_of_le_left ?_)
      have h1 : B ^ t ≤ M ^ t := Real.rpow_le_rpow hB0.le hBM.le ht0
      calc M ^ (1 - t) * B ^ t ≤ M ^ (1 - t) * M ^ t :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hMpos.le _)
        _ = M ^ ((1 - t) + t) := (Real.rpow_add hMpos _ _).symm
        _ = M := by simp

/-- On `[-π, π]`, `1 - cos (θ / 2) ≥ θ² / 12` (so `|cos (θ / 2)| ≤ 1 - θ² / 12`). -/
private theorem abs_cos_half_le_one_sub_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |Real.cos (θ / 2)| ≤ 1 - θ ^ 2 / 12 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hcos_nn : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_le.mp hθ).1], by linarith [(abs_le.mp hθ).2]⟩
  rw [abs_of_nonneg hcos_nn]
  have htrig : Real.cos (θ / 2) = 1 - 2 * Real.sin (θ / 4) ^ 2 := by
    have := Real.cos_two_mul_eq_one_sub (x := θ / 4)
    rw [show 2 * (θ / 4) = θ / 2 by ring] at this
    exact this
  rw [htrig]
  set u := |θ| / 4
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hsin_ge : (5 / 6) * u ≤ |Real.sin (θ / 4)| := by
    rw [show |Real.sin (θ / 4)| = Real.sin u by
      dsimp [u]
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0]
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
          ⟨by linarith, by linarith [(abs_le.mp hθ).2]⟩)
      · rw [abs_of_neg h0, show -θ / 4 = -(θ / 4) by ring, Real.sin_neg]
        have hpos : 0 ≤ -(θ / 4) := by linarith
        have hle : -(θ / 4) ≤ Real.pi := by linarith [(abs_le.mp hθ).1]
        have hsn := Real.sin_nonneg_of_mem_Icc ⟨hpos, hle⟩
        rw [Real.sin_neg] at hsn
        exact abs_of_nonpos (by linarith)]
    rcases eq_or_lt_of_le hu0 with hu0' | hupos
    · rw [← hu0']; simp
    · have h1 := Real.sin_gt_sub_cube hupos
      have hsq1 : u ^ 2 ≤ 1 := by nlinarith
      have h2 : u ^ 3 ≤ u := by nlinarith
      linarith
  have hsq : (25 / 36) * u ^ 2 ≤ Real.sin (θ / 4) ^ 2 := by
    have : ((5 / 6) * u) ^ 2 ≤ |Real.sin (θ / 4)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [sq_abs] at this
    linarith
  have hu_sq : u ^ 2 = θ ^ 2 / 16 := by dsimp [u]; rw [div_pow, sq_abs]; norm_num
  rw [hu_sq] at hsq
  have hθsq : 0 ≤ θ ^ 2 := sq_nonneg θ
  linarith

/-- Product of `(m / j)^2` over `j ∈ Icc 1 K` (`K ≤ m`) is at most `exp (2m)`. -/
private theorem prod_div_sq_le_exp {m K : ℕ} :
    ∏ j ∈ Finset.Icc 1 K, ((m : ℝ) / j) ^ 2 ≤ Real.exp (2 * m) := by
  have hfac : ∏ j ∈ Finset.Icc 1 K, (j : ℝ) = (K.factorial : ℝ) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), ih, Nat.factorial_succ]
      push_cast
      ring
  have hprod : ∏ j ∈ Finset.Icc 1 K, ((m : ℝ) / j) = (m : ℝ) ^ K / K.factorial := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, show K + 1 - 1 = K by omega,
      hfac]
  rw [Finset.prod_pow, hprod]
  have h1 : (m : ℝ) ^ K / K.factorial ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) K
  calc ((m : ℝ) ^ K / K.factorial) ^ 2 ≤ (Real.exp m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- Helper: norm of the quadratic map `h(z) = (1 - δ) (z + z²) / 2` on the unit circle. -/
private theorem bek99_quad_norm {δ : ℝ} (hδ1 : δ ≤ 1) (θ : ℝ) :
    ‖((1 - δ : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) + Complex.exp (Complex.I * θ) ^ 2) / 2‖ =
      (1 - δ) * |Real.cos (θ / 2)| := by
  have hexp : Complex.exp (Complex.I * θ) + Complex.exp (Complex.I * θ) ^ 2 =
      Complex.exp (Complex.I * ((3 * θ / 2 : ℝ) : ℂ)) * (2 * ((Real.cos (θ / 2) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_nat_mul]
    push_cast
    have h1 : Complex.exp (Complex.I * (3 * (θ : ℂ) / 2)) *
        Complex.exp ((θ : ℂ) / 2 * Complex.I) = Complex.exp (2 * (Complex.I * θ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (Complex.I * (3 * (θ : ℂ) / 2)) *
        Complex.exp (-((θ : ℂ) / 2 * Complex.I)) = Complex.exp (Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (Complex.I * θ) + Complex.exp (2 * (Complex.I * θ))
        = Complex.exp (Complex.I * (3 * (θ : ℂ) / 2)) * Complex.exp (-((θ : ℂ) / 2 * Complex.I)) +
          Complex.exp (Complex.I * (3 * (θ : ℂ) / 2)) * Complex.exp ((θ : ℂ) / 2 * Complex.I) := by
            rw [h1, h2]
      _ = _ := by ring
  rw [hexp, show ((1 - δ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((3 * θ / 2 : ℝ) : ℂ)) *
      (2 * ((Real.cos (θ / 2) : ℝ) : ℂ))) / 2 =
      ((1 - δ : ℝ) : ℂ) * Complex.exp (Complex.I * ((3 * θ / 2 : ℝ) : ℂ)) *
        ((Real.cos (θ / 2) : ℝ) : ℂ) by ring]
  rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

/-- Helper: away-from-`0` bound on `‖f(h(e^{iθ}))‖` for `2πk/m ≤ |θ| ≤ π`. -/
private theorem bek99_quad_away_bound {f : ℂ[X]} (hbd : ∀ i, ‖f.coeff i‖ ≤ 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) {θ : ℝ}
    (hlo : 2 * Real.pi * k / m ≤ |θ|) (hhi : |θ| ≤ Real.pi) :
    ‖f.eval (((1 - δ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * θ) + Complex.exp (Complex.I * θ) ^ 2) / 2)‖ ≤
      ((m : ℝ) / k) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcos := abs_cos_half_le_one_sub_sq hhi
  have hnorm : ‖((1 - δ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * θ) + Complex.exp (Complex.I * θ) ^ 2) / 2‖ ≤
      1 - θ ^ 2 / 12 := by
    rw [bek99_quad_norm hδ1 θ]
    have hnn : 0 ≤ |Real.cos (θ / 2)| := abs_nonneg _
    calc (1 - δ) * |Real.cos (θ / 2)| ≤ 1 * |Real.cos (θ / 2)| :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = |Real.cos (θ / 2)| := one_mul _
      _ ≤ 1 - θ ^ 2 / 12 := hcos
  have hsq : ((k : ℝ) / m) ^ 2 ≤ θ ^ 2 / 12 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlo2 : (2 * Real.pi * k / m) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ (by positivity) hlo 2
    have hpi_sq : (12 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith
    have hkm : 0 ≤ ((k : ℝ) / m) ^ 2 := by positivity
    calc ((k : ℝ) / m) ^ 2 = (12 * ((k : ℝ) / m) ^ 2) / 12 := by ring
      _ ≤ (4 * Real.pi ^ 2 * ((k : ℝ) / m) ^ 2) / 12 := by gcongr
      _ = (2 * Real.pi * k / m) ^ 2 / 12 := by ring
      _ ≤ θ ^ 2 / 12 := by gcongr
  have hlt1 : ‖((1 - δ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * θ) + Complex.exp (Complex.I * θ) ^ 2) / 2‖ < 1 := by
    have : (0 : ℝ) < ((k : ℝ) / m) ^ 2 := by positivity
    linarith
  calc ‖f.eval _‖ ≤ 1 / (1 - ‖((1 - δ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * θ) + Complex.exp (Complex.I * θ) ^ 2) / 2‖) :=
        norm_eval_le_inv_one_sub hbd hlt1
    _ ≤ 1 / ((k : ℝ) / m) ^ 2 := by gcongr; linarith
    _ = ((m : ℝ) / k) ^ 2 := by field_simp

/-- Helper: product over middle angles `1 ≤ j ≤ m - 2` is at most `exp (4m)`. -/
private theorem bek99_mid_prod_le_exp {f : ℂ[X]} (hbd : ∀ i, ‖f.coeff i‖ ≤ 1) {δ ψ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {m : ℕ} (hm4 : 4 ≤ m)
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ < 2 * Real.pi / m) :
    ∏ j ∈ Finset.Ico 1 (m - 1),
      ‖f.eval (((1 - δ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((j * (2 * Real.pi / m) + ψ : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((j * (2 * Real.pi / m) + ψ : ℝ) : ℂ)) ^ 2) / 2)‖ ≤
      Real.exp (4 * m) := by
  let step : ℝ := 2 * Real.pi / m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hstep_pos : 0 < step := by positivity
  let h : ℂ → ℂ := fun z => ((1 - δ : ℝ) : ℂ) * (z + z ^ 2) / 2
  let S₁ := (Finset.Ico 1 (m - 1)).filter fun j : ℕ => (j : ℝ) * step + ψ ≤ Real.pi
  let S₂ := (Finset.Ico 1 (m - 1)).filter fun j : ℕ => ¬ ((j : ℝ) * step + ψ ≤ Real.pi)
  have hsplit : ∏ j ∈ Finset.Ico 1 (m - 1),
        ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖ =
      (∏ j ∈ S₁, ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖) *
      (∏ j ∈ S₂, ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 (m / 2) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    have h1 : (j : ℝ) * (2 * Real.pi / m) ≤ Real.pi := by dsimp [step] at hj; linarith
    have h2 : (2 * j : ℝ) ≤ m := by
      have := (mul_le_mul_iff_of_pos_right hm_pos).mpr h1
      rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at this
      nlinarith [Real.pi_pos]
    have h3 : 2 * j ≤ m := by exact_mod_cast h2
    omega
  have hS₁_bd : ∏ j ∈ S₁,
      ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖ ≤ Real.exp (2 * m) := by
    calc ∏ j ∈ S₁, ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖
        ≤ ∏ j ∈ S₁, ((m : ℝ) / j) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
          rw [Finset.mem_filter, Finset.mem_Ico] at hj
          have hpos : 0 ≤ (j : ℝ) * step + ψ := by positivity
          exact bek99_quad_away_bound hbd hδ0 hδ1 (by omega) hj.1.1
            (by
              rw [abs_of_nonneg hpos]; dsimp [step]
              have : 2 * Real.pi * j / m = j * (2 * Real.pi / m) := by ring
              linarith)
            (by rw [abs_of_nonneg hpos]; exact hj.2)
      _ ≤ ∏ j ∈ Finset.Icc 1 (m / 2), ((m : ℝ) / j) ^ 2 := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ hS₁_sub (fun _ _ => by positivity)
            fun j hj _ => ?_
          rw [Finset.mem_Icc] at hj
          have h1 : (1 : ℝ) ≤ (m : ℝ) / j := by
            rw [one_le_div (by exact_mod_cast hj.1)]
            exact_mod_cast (by omega : j ≤ m)
          nlinarith
      _ ≤ Real.exp (2 * m) := prod_div_sq_le_exp
  have hS₂_bd : ∏ j ∈ S₂,
      ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖ ≤ Real.exp (2 * m) := by
    have hterm : ∀ j ∈ S₂,
        ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖ ≤
          ((m : ℝ) / ((m - 1 - j : ℕ) : ℝ)) ^ 2 := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      push Not at hj
      let θ' : ℝ := (j : ℝ) * step + ψ - 2 * Real.pi
      have hexp : Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ' : ℂ)) := by
        have harg : ((j * step + ψ : ℝ) : ℂ) = (θ' : ℂ) + 2 * Real.pi := by
          dsimp [θ']; push_cast; ring
        rw [harg, mul_add, Complex.exp_add,
          show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp]
      have hstepm : (m : ℝ) * step = 2 * Real.pi := by dsimp [step]; field_simp
      have hθ'_neg : θ' < 0 := by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
        dsimp [θ']
        nlinarith
      have hθ'_abs : |θ'| = 2 * Real.pi - ((j : ℝ) * step + ψ) := by
        rw [abs_of_neg hθ'_neg]; dsimp [θ']; ring
      have hk1 : 1 ≤ m - 1 - j := by omega
      have hkcast : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hlo : 2 * Real.pi * ((m - 1 - j : ℕ) : ℝ) / m ≤ |θ'| := by
        rw [hθ'_abs, hkcast]
        have : 2 * Real.pi * ((m : ℝ) - 1 - j) / m = ((m : ℝ) - 1 - j) * step := by
          dsimp [step]; ring
        rw [this]
        nlinarith
      exact bek99_quad_away_bound hbd hδ0 hδ1 (by omega) hk1 hlo (by rw [hθ'_abs]; linarith)
    have himg : S₂.image (fun j => m - 1 - j) ⊆ Finset.Icc 1 (m / 2) := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      push Not at hj
      rw [Finset.mem_Icc]
      have hstepm : (m : ℝ) * step = 2 * Real.pi := by dsimp [step]; field_simp
      have h1 : Real.pi < ((j : ℝ) + 1) * step := by nlinarith
      have h2 : (m : ℝ) < 2 * ((j : ℝ) + 1) := by
        have : Real.pi * m < ((j : ℝ) + 1) * (2 * Real.pi) := by
          have := (mul_lt_mul_iff_of_pos_right hm_pos).mpr h1
          dsimp [step] at this
          rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at this
          linarith
        nlinarith [Real.pi_pos]
      have h3 : m < 2 * (j + 1) := by exact_mod_cast h2
      omega
    have hinj : Set.InjOn (fun j => m - 1 - j) S₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      dsimp at heq
      omega
    calc ∏ j ∈ S₂, ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖
        ≤ ∏ j ∈ S₂, ((m : ℝ) / ((m - 1 - j : ℕ) : ℝ)) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hterm
      _ = ∏ k ∈ S₂.image (fun j => m - 1 - j), ((m : ℝ) / k) ^ 2 :=
          (Finset.prod_image (f := fun k : ℕ => ((m : ℝ) / k) ^ 2)
            (fun j₁ hj₁ j₂ hj₂ heq => hinj hj₁ hj₂ heq)).symm
      _ ≤ ∏ k ∈ Finset.Icc 1 (m / 2), ((m : ℝ) / k) ^ 2 := by
          refine Finset.prod_le_prod_of_subset_of_one_le₀ himg (fun _ _ => by positivity)
            fun k hk _ => ?_
          rw [Finset.mem_Icc] at hk
          have h1 : (1 : ℝ) ≤ (m : ℝ) / k := by
            rw [one_le_div (by exact_mod_cast hk.1)]
            exact_mod_cast (by omega : k ≤ m)
          nlinarith
      _ ≤ Real.exp (2 * m) := prod_div_sq_le_exp
  change ∏ j ∈ Finset.Ico 1 (m - 1),
    ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖ ≤ Real.exp (4 * m)
  rw [hsplit]
  calc _ ≤ Real.exp (2 * m) * Real.exp (2 * m) :=
        mul_le_mul hS₁_bd hS₂_bd (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = Real.exp (4 * m) := by rw [← Real.exp_add]; ring_nf

/-- **Product-Trick Disk Lower Bound (BEK '99 Section 5 / Maximum Modulus):** let `f : ℂ[X]`
satisfy `1 ≤ ‖f.coeff 0‖` and `‖f.coeff i‖ ≤ 1` for all `i`, and let `0 < a ≤ 1`.  Set
`m = ⌈36 π / a⌉₊ + 4`.  If `‖f.eval w‖ ≤ K` for every `w` in the closed disk
`‖w - (1 - 3a/4)‖ ≤ a/12`, then `1 ≤ K ^ 2 * exp (4m)`. -/
theorem bek99_disk_lower_bound {f : ℂ[X]} (h0 : 1 ≤ ‖f.coeff 0‖) (hbd : ∀ i, ‖f.coeff i‖ ≤ 1)
    {a K : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hK0 : 0 ≤ K)
    (hK : ∀ w : ℂ, ‖w - ((1 - 3 * a / 4 : ℝ) : ℂ)‖ ≤ a / 12 → ‖f.eval w‖ ≤ K) :
    1 ≤ K ^ 2 * Real.exp (4 * ((Nat.ceil (36 * Real.pi / a) + 4 : ℕ) : ℝ)) := by
  let δ : ℝ := 3 * a / 4
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 3 / 4 := by dsimp [δ]; linarith
  let m : ℕ := Nat.ceil (36 * Real.pi / a) + 4
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : 36 * Real.pi / a ≤ m := by
    have h1 : 36 * Real.pi / a ≤ Nat.ceil (36 * Real.pi / a) := Nat.le_ceil _
    have h2 : (Nat.ceil (36 * Real.pi / a) : ℝ) ≤ m := by exact_mod_cast (by omega : _ ≤ m)
    linarith
  have h3pi : 3 * Real.pi / m ≤ a / 12 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]
    have := (div_le_iff₀ ha0).mp hm_ge
    linarith
  let h : ℂ → ℂ := fun z => ((1 - δ : ℝ) : ℂ) * (z + z ^ 2) / 2
  let ω : ℕ → ℂ := fun j => Complex.exp (Complex.I * ((2 * Real.pi * j / m : ℝ) : ℂ))
  let g : ℂ → ℂ := fun z => ∏ j ∈ Finset.range m, f.eval (h (ω j * z))
  have hh_close : ∀ θ : ℝ, |θ| ≤ 2 * Real.pi / m →
      ‖h (Complex.exp (Complex.I * θ)) - ((1 - δ : ℝ) : ℂ)‖ ≤ a / 12 := by
    intro θ hθ
    have heq : h (Complex.exp (Complex.I * θ)) - ((1 - δ : ℝ) : ℂ) =
        ((1 - δ : ℝ) : ℂ) * ((Complex.exp (Complex.I * θ) - 1) +
          (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) - 1)) / 2 := by
      dsimp [h]
      rw [← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖Complex.exp (Complex.I * θ) - 1‖ ≤ |θ| := by
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    have h2 : ‖Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) - 1‖ ≤ 2 * |θ| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * θ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      exact this
    have htri : ‖(Complex.exp (Complex.I * θ) - 1) +
        (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) - 1)‖ ≤ 3 * |θ| :=
      (norm_add_le _ _).trans (by linarith)
    calc (1 - δ) * ‖(Complex.exp (Complex.I * θ) - 1) +
            (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) - 1)‖ / 2
        ≤ 1 * (3 * |θ|) / 2 := by gcongr; linarith
      _ ≤ 1 * (3 * (2 * Real.pi / m)) / 2 := by gcongr
      _ = 3 * Real.pi / m := by ring
      _ ≤ a / 12 := h3pi
  -- Bound `‖g z‖` on the unit circle `‖z‖ = 1`
  have hg_circle : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g z‖ ≤ K ^ 2 * Real.exp (4 * m) := by
    intro z hz
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz
    have hz_eq : z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h1
      exact h1.symm
    let ψ₀ := Complex.arg z
    let step := 2 * Real.pi / m
    have hstep_pos : 0 < step := by positivity
    let q : ℤ := ⌊ψ₀ / step⌋
    let ψ : ℝ := ψ₀ - q * step
    have hψ0 : 0 ≤ ψ := by
      have h1 : (q : ℝ) ≤ ψ₀ / step := Int.floor_le _
      have := (le_div_iff₀ hstep_pos).mp h1
      dsimp [ψ]; linarith
    have hψ1 : ψ < step := by
      have h1 : ψ₀ / step < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ hstep_pos).mp h1
      dsimp [ψ]; linarith
    -- Reindex the product by shifting `j` by `q (mod m)`
    have hshift : ‖g z‖ = ∏ j ∈ Finset.range m,
        ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖ := by
      dsimp [g]
      rw [norm_prod]
      let perm : ℕ → ℕ := fun j => (((j : ℤ) + q) % m).toNat
      have hbij : Set.BijOn perm (Finset.range m) (Finset.range m) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j _
          rw [Finset.mem_coe, Finset.mem_range]
          have hmZ : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
          have h1 := Int.emod_nonneg ((j : ℤ) + q) hmZ.ne'
          have h2 := Int.emod_lt_of_pos ((j : ℤ) + q) hmZ
          dsimp [perm]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
          have hmZ : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
          have h1 := Int.emod_nonneg ((j₁ : ℤ) + q) hmZ.ne'
          have h2 := Int.emod_nonneg ((j₂ : ℤ) + q) hmZ.ne'
          have h3 : ((j₁ : ℤ) + q) % m = ((j₂ : ℤ) + q) % m := by
            dsimp [perm] at heq
            omega
          have h4 : ((j₁ : ℤ) - j₂) % m = 0 := by
            have := Int.sub_emod ((j₁ : ℤ) + q) ((j₂ : ℤ) + q) m
            rw [h3, sub_self, Int.zero_emod,
              show ((j₁ : ℤ) + q) - ((j₂ : ℤ) + q) = (j₁ : ℤ) - j₂ by ring] at this
            exact this
          obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h4
          have htz : t = 0 := by
            have hm1 : (1 : ℤ) ≤ m := by omega
            have hj1m : (j₁ : ℤ) < m := by exact_mod_cast hj₁
            have hj2m : (j₂ : ℤ) < m := by exact_mod_cast hj₂
            nlinarith
          rw [htz, mul_zero] at ht
          omega
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_range] at hk
          let j : ℕ := (((k : ℤ) - q) % m).toNat
          have hmZ : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
          have hj_nn := Int.emod_nonneg ((k : ℤ) - q) hmZ.ne'
          have hj_lt := Int.emod_lt_of_pos ((k : ℤ) - q) hmZ
          refine ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          dsimp [perm]
          have hcast : (j : ℤ) = ((k : ℤ) - q) % m := Int.toNat_of_nonneg hj_nn
          rw [hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
            Int.emod_eq_of_lt (by omega) (by omega)]
          omega
      refine Finset.prod_nbij perm hbij.mapsTo hbij.injOn hbij.surjOn fun j _ => ?_
      have harg : ω j * z = Complex.exp (Complex.I * (((perm j : ℝ) * step + ψ : ℝ) : ℂ)) := by
        rw [hz_eq]
        dsimp [ω]
        rw [← Complex.exp_add]
        have hmZ : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
        have hnn := Int.emod_nonneg ((j : ℤ) + q) hmZ.ne'
        have hdiv : ((j : ℤ) + q) = m * (((j : ℤ) + q) / m) + (perm j : ℤ) := by
          dsimp [perm]
          rw [Int.toNat_of_nonneg hnn, Int.mul_ediv_add_emod]
        let t : ℤ := ((j : ℤ) + q) / m
        have hdiff : ((2 * Real.pi * j / m : ℝ) : ℂ) + (ψ₀ : ℂ) =
            (((perm j : ℝ) * step + ψ : ℝ) : ℂ) + (t : ℂ) * (2 * Real.pi) := by
          have hdivR : (j : ℝ) + (q : ℝ) = (m : ℝ) * (t : ℝ) + (perm j : ℝ) := by
            exact_mod_cast hdiv
          have hreal : 2 * Real.pi * j / m + ψ₀ = (perm j : ℝ) * step + ψ + t * (2 * Real.pi) := by
            dsimp [ψ, step]
            have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
            field_simp [hmne]
            linear_combination (2 * Real.pi) * hdivR
          exact_mod_cast hreal
        have heq_exp : Complex.I * ((2 * Real.pi * j / m : ℝ) : ℂ) + Complex.I * (ψ₀ : ℂ) =
            Complex.I * (((perm j : ℝ) * step + ψ : ℝ) : ℂ) +
              (t : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [← mul_add, hdiff]
          ring
        rw [heq_exp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [harg]
    rw [hshift]
    have hsplit : Finset.range m =
        insert 0 (insert (m - 1) (Finset.Ico 1 (m - 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp)]
    have h0_bd : ‖f.eval (h (Complex.exp (Complex.I * (((0 : ℕ) * step + ψ : ℝ) : ℂ))))‖ ≤ K := by
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact hK _ (hh_close ψ (by rw [abs_of_nonneg hψ0]; exact hψ1.le))
    have hm1_bd : ‖f.eval (h (Complex.exp (Complex.I *
        ((((m - 1 : ℕ) : ℝ) * step + ψ : ℝ) : ℂ))))‖ ≤ K := by
      have hexp : Complex.exp (Complex.I * ((((m - 1 : ℕ) : ℝ) * step + ψ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((ψ - step : ℝ) : ℂ)) := by
        have hstepm : (m : ℝ) * step = 2 * Real.pi := by dsimp [step]; field_simp
        have harg : ((((m - 1 : ℕ) : ℝ) * step + ψ : ℝ) : ℂ) =
            ((ψ - step : ℝ) : ℂ) + 2 * Real.pi := by
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hr : ((m - 1 : ℕ) : ℝ) * step + ψ = (ψ - step) + 2 * Real.pi := by
            rw [hm1]; linarith
          exact_mod_cast hr
        rw [harg, mul_add, Complex.exp_add,
          show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp]
      exact hK _ (hh_close (ψ - step) (by rw [abs_of_neg (by linarith)]; linarith))
    have hmid_bd : ∏ j ∈ Finset.Ico 1 (m - 1),
          ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖ ≤
        Real.exp (4 * m) :=
      bek99_mid_prod_le_exp hbd hδ0.le (by linarith) hm4 hψ0 hψ1
    calc ‖f.eval (h (Complex.exp (Complex.I * (((0 : ℕ) * step + ψ : ℝ) : ℂ))))‖ *
          (‖f.eval (h (Complex.exp (Complex.I * ((((m - 1 : ℕ) : ℝ) * step + ψ : ℝ) : ℂ))))‖ *
            ∏ j ∈ Finset.Ico 1 (m - 1),
              ‖f.eval (h (Complex.exp (Complex.I * ((j * step + ψ : ℝ) : ℂ))))‖)
        ≤ K * (K * Real.exp (4 * m)) := by
          gcongr
      _ = K ^ 2 * Real.exp (4 * m) := by ring
  -- Maximum modulus principle on the open unit ball `Metric.ball 0 1`
  have hg_diff : Differentiable ℂ g := by
    have hh_diff : Differentiable ℂ h :=
      ((differentiable_id.add (differentiable_id.pow 2)).const_mul _).div_const _
    have hfun : g = ∏ j ∈ Finset.range m, fun z => f.eval (h (ω j * z)) := by
      ext z; simp [g]
    rw [hfun]
    refine Differentiable.finsetProd fun j _ => ?_
    exact f.differentiable.comp (hh_diff.comp (differentiable_id.const_mul (ω j)))
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hg_diff.diffContOnCl hg_circle
    (subset_closure (Metric.mem_ball_self zero_lt_one))
  have hg0 : 1 ≤ ‖g 0‖ := by
    have heq : g 0 = (f.coeff 0) ^ m := by
      dsimp [g, h]
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        zero_div, Finset.prod_const, Finset.card_range, ← Polynomial.coeff_zero_eq_eval_zero]
    rw [heq, norm_pow]
    exact one_le_pow₀ h0
  exact hg0.trans hmax

/-- **Borwein–Erdélyi–Kós '99 Theorem 5.1 (Degree-Independent Interval Lower Bound):**
for any polynomial `f : ℂ[X]` with `1 ≤ ‖f.coeff 0‖` and `‖f.coeff i‖ ≤ 1` for all `i`, and any
`a ∈ (0, 1]`, if `‖f.eval x‖ ≤ M` for every real `x ∈ [1 - a, 1]`, then
`exp (-500 / a) ≤ M`. -/
theorem bek99_thm51_interval_lower_bound {f : ℂ[X]} (h0 : 1 ≤ ‖f.coeff 0‖)
    (hbd : ∀ i, ‖f.coeff i‖ ≤ 1) {a M : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hM : ∀ x : ℝ, 1 - a ≤ x → x ≤ 1 → ‖f.eval (x : ℂ)‖ ≤ M) :
    Real.exp (-500 / a) ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by linarith) le_rfl)
  rcases le_or_gt 1 M with hM1 | hM1
  · exact (Real.exp_le_one_iff.mpr (by rw [div_nonpos_iff]; right; exact ⟨by norm_num, ha0.le⟩)).trans
      hM1
  · have hMB : M ≤ 16 / (7 * a) := by
      have : (1 : ℝ) ≤ 16 / (7 * a) := by rw [one_le_div (by positivity)]; linarith
      linarith
    have hmax_eq : max M (Real.sqrt (M * (16 / (7 * a)))) = Real.sqrt (M * (16 / (7 * a))) := by
      rw [max_eq_right_iff]
      calc M = Real.sqrt (M * M) := (Real.sqrt_mul_self hM0).symm
        _ ≤ Real.sqrt (M * (16 / (7 * a))) := Real.sqrt_le_sqrt (by gcongr)
    let K := Real.sqrt (M * (16 / (7 * a)))
    have hdisk : ∀ w : ℂ, ‖w - ((1 - 3 * a / 4 : ℝ) : ℂ)‖ ≤ a / 12 → ‖f.eval w‖ ≤ K := by
      intro w hw
      have := bek99_disk_le_of_interval_bound hbd ha0 ha1 hM0 hM hw
      rwa [hmax_eq] at this
    have hlow := bek99_disk_lower_bound h0 hbd ha0 ha1 (Real.sqrt_nonneg _) hdisk
    have hKsq : K ^ 2 = M * (16 / (7 * a)) := Real.sq_sqrt (by positivity)
    rw [hKsq] at hlow
    let m : ℕ := Nat.ceil (36 * Real.pi / a) + 4
    have hm_le : (m : ℝ) ≤ 119 / a := by
      have hceil : (Nat.ceil (36 * Real.pi / a) : ℝ) ≤ 36 * Real.pi / a + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hinv : (1 : ℝ) ≤ 1 / a := (one_le_div ha0).mpr ha1
      have hcast : (m : ℝ) = (Nat.ceil (36 * Real.pi / a) : ℝ) + 4 := by dsimp [m]; push_cast; rfl
      rw [hcast]
      have h1 : 36 * Real.pi / a ≤ 114 / a := by gcongr; linarith
      have h2 : (5 : ℝ) ≤ 5 / a := by rw [le_div_iff₀ ha0]; linarith
      have hadd : (114 : ℝ) / a + 5 / a = 119 / a := by ring
      linarith
    have hcoef_le : 16 / (7 * a) ≤ Real.exp (3 / a) := by
      have h1 : 16 / (7 * a) ≤ 3 / a := by
        rw [div_le_div_iff₀ (by positivity) ha0]
        linarith
      have h2 : 3 / a ≤ Real.exp (3 / a) := by linarith [Real.add_one_le_exp (3 / a)]
      linarith
    have hprod_le : (16 / (7 * a)) * Real.exp (4 * (m : ℝ)) ≤ Real.exp (500 / a) := by
      calc (16 / (7 * a)) * Real.exp (4 * (m : ℝ))
          ≤ Real.exp (3 / a) * Real.exp (4 * (119 / a)) := by gcongr
        _ = Real.exp (479 / a) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (500 / a) := by gcongr; linarith
    have h1 : 1 ≤ M * Real.exp (500 / a) := by
      calc 1 ≤ M * (16 / (7 * a)) * Real.exp (4 * (m : ℝ)) := hlow
        _ = M * ((16 / (7 * a)) * Real.exp (4 * (m : ℝ))) := by ring
        _ ≤ M * Real.exp (500 / a) := by gcongr
    have h2 : Real.exp (-500 / a) = (Real.exp (500 / a))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h2]
    have hexp_pos : 0 < Real.exp (500 / a) := Real.exp_pos _
    rw [inv_le_iff_one_le_mul₀' hexp_pos]
    linarith

/-- Shifting out a leading factor `X^r` when `f.coeff i = 0` for all `i < r`. -/
private theorem exists_shift_polynomial {f : ℝ[X]} {r : ℕ} (hlow : ∀ i < r, f.coeff i = 0) :
    ∃ g : ℝ[X], f = X ^ r * g ∧ (∀ j, g.coeff j = f.coeff (j + r)) ∧ g.natDegree ≤ f.natDegree := by
  let g : ℝ[X] := ∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial j (f.coeff (j + r))
  have hg_coeff : ∀ j, g.coeff j = f.coeff (j + r) := by
    intro j
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < f.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro b hb
        have hlt := Finset.mem_range.mp hb
        simp [show b ≠ j by omega]
  have hf_eq : f = X ^ r * g := by
    ext i
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hri
    · rw [hg_coeff, Nat.sub_add_cancel hri]
    · exact hlow i (by omega)
  have hg_deg : g.natDegree ≤ f.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hg_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨g, hf_eq, hg_coeff, hg_deg⟩

/-- **Borwein–Erdélyi–Kós '99 Theorem 4.1 (Sharp `O(√n)` Vanishing Order at `1`, zero log
factors):** let `f ∈ ℝ[X]` have degree `≤ n` (`n ≥ 1`), coefficients in `[-1, 1]`, and lowest
nonzero coefficient at index `r` with `|f_r| ≥ 1`.  If `(X - 1)^k ∣ f`, then `k ≤ 70 √n`.

Combines our BEK '99 Theorem 5.1 (`bek99_thm51_interval_lower_bound`) on `[1 - k/(9n), 1]` with
Chase '21 Lemma 1 (`chase21_lemma1_variant`). -/
theorem bek99_thm41_sharp_vanishing_order_O_sqrt {f : ℝ[X]} {n r k : ℕ} (hn : 1 ≤ n)
    (hdeg : f.natDegree ≤ n) (hlow : ∀ i < r, f.coeff i = 0) (hr : 1 ≤ |f.coeff r|)
    (hbd : ∀ i, |f.coeff i| ≤ 1) (hdvd : (X - 1 : ℝ[X]) ^ k ∣ f) :
    (k : ℝ) ≤ 70 * Real.sqrt n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero]; positivity
  obtain ⟨g, hf_eq, hg_coeff, hg_deg⟩ := exists_shift_polynomial hlow
  have hg_deg_n : g.natDegree ≤ n := hg_deg.trans hdeg
  have hg_bd : ∀ i, |g.coeff i| ≤ 1 := fun i => by rw [hg_coeff]; exact hbd (i + r)
  have hg0 : 1 ≤ |g.coeff 0| := by rw [hg_coeff, zero_add]; exact hr
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero, abs_zero] at hg0
    linarith
  have hcop : IsCoprime ((X - 1 : ℝ[X]) ^ k) (X ^ r) := by
    have h1 : IsCoprime (X - 1 : ℝ[X]) X := ⟨-1, 1, by ring⟩
    exact (h1.pow_left).pow_right
  have hdvd_g : (X - 1 : ℝ[X]) ^ k ∣ g := by
    rw [hf_eq] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hk_le_n : k ≤ n := by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd_g hg_ne
    have h2 : ((X - 1 : ℝ[X]) ^ k).natDegree = k := by
      rw [Polynomial.natDegree_pow, show (X - 1 : ℝ[X]) = X - Polynomial.C 1 by simp,
        Polynomial.natDegree_X_sub_C, mul_one]
    omega
  by_contra hlt
  push Not at hlt
  let a : ℝ := (k : ℝ) / (9 * n)
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by positivity)]
    have : (k : ℝ) ≤ n := by exact_mod_cast hk_le_n
    linarith
  let gC : ℂ[X] := g.map (algebraMap ℝ ℂ)
  have hgC_0 : 1 ≤ ‖gC.coeff 0‖ := by
    simp only [gC, Polynomial.coeff_map, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs]
    exact hg0
  have hgC_bd : ∀ i, ‖gC.coeff i‖ ≤ 1 := fun i => by
    simp only [gC, Polynomial.coeff_map, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs]
    exact hg_bd i
  let M : ℝ := (3 / 2) * (n + 1) * (Real.exp 1 / 9) ^ k
  have hM_bd : ∀ x : ℝ, 1 - a ≤ x → x ≤ 1 → ‖gC.eval (x : ℂ)‖ ≤ M := by
    intro x hx1 hx2
    have hev : gC.eval (x : ℂ) = ((g.eval x : ℝ) : ℂ) := by
      simpa [gC] using (Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := g) (x := x))
    rw [hev, Complex.norm_real, Real.norm_eq_abs]
    exact chase21_lemma1_variant hn hg_deg_n hg_bd hdvd_g hx1 hx2
  have hlow_M := bek99_thm51_interval_lower_bound hgC_0 hgC_bd ha0 ha1 hM_bd
  -- Upper bound `M ≤ exp (3 √n - k)`
  have he_div_9 : Real.exp 1 / 9 ≤ Real.exp (-1) := by
    have he := Real.exp_one_lt_d9
    have he0 := (Real.exp_pos 1).le
    rw [Real.exp_neg, div_le_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
    nlinarith
  have hpow_le : (Real.exp 1 / 9) ^ k ≤ Real.exp (-(k : ℝ)) := by
    calc (Real.exp 1 / 9) ^ k ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by positivity) he_div_9 k
      _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hpoly_le : (3 / 2) * ((n : ℝ) + 1) ≤ Real.exp (3 * Real.sqrt n) := by
    have h1 : (3 * Real.sqrt n) ^ 2 / (2 : ℕ).factorial ≤ Real.exp (3 * Real.sqrt n) :=
      Real.pow_div_factorial_le_exp (3 * Real.sqrt n) (by positivity) 2
    have h2 : (3 * Real.sqrt n) ^ 2 / (2 : ℕ).factorial = (9 / 2) * n := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      norm_num
      ring
    linarith
  have hM_le : M ≤ Real.exp (3 * Real.sqrt n - k) := by
    dsimp [M]
    rw [Real.exp_sub, show Real.exp (3 * Real.sqrt n) / Real.exp k =
        Real.exp (3 * Real.sqrt n) * Real.exp (-(k : ℝ)) by rw [Real.exp_neg]; ring]
    exact mul_le_mul hpoly_le hpow_le (by positivity) (Real.exp_pos _).le
  have hexp_cmp : -500 / a ≤ 3 * Real.sqrt n - k := Real.exp_le_exp.mp (hlow_M.trans hM_le)
  have hdiv_eq : 500 / a = 4500 * n / k := by
    dsimp [a]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk_pos
    field_simp
    ring
  have hkey : (k : ℝ) ≤ 3 * Real.sqrt n + 4500 * n / k := by
    have : -(500 / a) = -500 / a := by ring
    linarith
  have hfrac : 4500 * (n : ℝ) / k < 4500 / 70 * Real.sqrt n := by
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk_pos
    rw [div_lt_iff₀ hkR]
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
    nlinarith
  linarith

/-- **Sharp `O(√n)` moment separation (BEK '99 Theorem 4.1 applied to `f_{A,B}`):** if
`A ≠ B ⊆ [0, n]` (`n ≥ 1`), then some `j ≤ 70 √n` has `powerMoment A j ≠ powerMoment B j`. -/
theorem bek99_sharp_exists_powerMoment_ne {A B : Finset ℕ} {n : ℕ} (hn : 1 ≤ n) (hAB : A ≠ B)
    (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) :
    ∃ j : ℕ, (j : ℝ) ≤ 70 * Real.sqrt n ∧ powerMoment A j ≠ powerMoment B j := by
  have hex : ∃ i, (sparsePoly ℝ A B).coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact sparsePoly_ne_zero ℝ hAB (Polynomial.ext (by simpa using h))
  classical
  have hlow : ∀ i < Nat.find hex, (sparsePoly ℝ A B).coeff i = 0 := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hr : 1 ≤ |(sparsePoly ℝ A B).coeff (Nat.find hex)| := by
    have h := Nat.find_spec hex
    rw [coeff_sparsePoly] at h ⊢
    by_cases hA' : Nat.find hex ∈ A <;> by_cases hB' : Nat.find hex ∈ B <;> simp_all
  have hbd : ∀ i, |(sparsePoly ℝ A B).coeff i| ≤ 1 := by
    intro i
    rw [coeff_sparsePoly]
    split_ifs <;> norm_num
  set K := ⌊70 * Real.sqrt n⌋₊ + 1 with hK
  have hnot : ¬ (X - 1 : ℝ[X]) ^ K ∣ sparsePoly ℝ A B := by
    intro hd
    have h1 := bek99_thm41_sharp_vanishing_order_O_sqrt hn (natDegree_sparsePoly_le ℝ hA hB)
      hlow hr hbd hd
    have h2 := Nat.lt_floor_add_one (70 * Real.sqrt n)
    rw [hK] at h1
    push_cast at h1
    linarith
  rw [sub_one_pow_dvd_sparsePoly_iff_powerMoment hA hB] at hnot
  push Not at hnot
  obtain ⟨j, hj, hne⟩ := hnot
  refine ⟨j, ?_, hne⟩
  have : j ≤ ⌊70 * Real.sqrt n⌋₊ := by omega
  calc (j : ℝ) ≤ (⌊70 * Real.sqrt n⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ 70 * Real.sqrt n := Nat.floor_le (by positivity)

/-- **Sharp `O(√n log n)` prime-residue separation (Chase '21 Claim 5.1 via BEK '99):** if
`A ≠ B ⊆ [0, n]` (`n ≥ 1`), there is a prime `p ≤ 4.4 (70 √n + 1) ln (n + 1)` and a residue
`i < p` with `|A_{i,p}| ≠ |B_{i,p}|`. -/
theorem chase21_sqrt_exists_prime_residue_sharp {A B : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hAB : A ≠ B) (hA : ∀ a ∈ A, a ≤ n) (hB : ∀ b ∈ B, b ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧
      (p : ℝ) ≤ (44 / 10 : ℝ) * ((70 * Real.sqrt n + 1) * Real.log ((n + 1 : ℕ) : ℝ)) ∧
      ∃ i < p, resCount A p i ≠ resCount B p i := by
  obtain ⟨j, hj, hne⟩ := bek99_sharp_exists_powerMoment_ne hn hAB hA hB
  obtain ⟨p, hp, hple, hres⟩ := exists_prime_resCount_ne_of_powerMoment_ne hn hA hB hne
  refine ⟨p, hp, hple.trans ?_, hres⟩
  have hlog : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 70 * Real.sqrt n + 1 := by push_cast; linarith
  have := mul_le_mul_of_nonneg_right hj1 hlog
  linarith

/-- **Unconditional `O(√n log² n)` separating-words bound (BEK '99 + Chase '21 §5.1 + Lemma 2):**
for any distinct binary words `x, y` of length `n ≥ 2`,
`sep(x, y) ≤ 2 · (4.4 (70 √n + 1) ln (n + 1)) · (4.4 ln n)`. -/
theorem chase21_sqrt_separating_words_sharp {x y : List Bool} (hne : x ≠ y) {n : ℕ} (hn : 2 ≤ n)
    (hx : x.length = n) (hy : y.length = n) :
    (sepNat x y hne : ℝ) ≤
      2 * ((44 / 10 : ℝ) * ((70 * Real.sqrt n + 1) * Real.log ((n + 1 : ℕ) : ℝ))) *
        ((44 / 10 : ℝ) * Real.log n) := by
  have hAB : posW [true] x ≠ posW [true] y := by
    intro hEq
    apply hne
    apply List.ext_getElem (by rw [hx, hy])
    intro j hjx hjy
    have h1 := mem_posW_true x j
    have h2 := mem_posW_true y j
    rw [hEq] at h1
    have e : x[j]? = some true ↔ y[j]? = some true :=
      ⟨fun h => (h2.mp (h1.mpr ⟨hjx, h⟩)).2, fun h => (h1.mp (h2.mpr ⟨hjy, h⟩)).2⟩
    rw [List.getElem?_eq_getElem hjx, List.getElem?_eq_getElem hjy] at e
    simp only [Option.some.injEq] at e
    exact Bool.eq_iff_iff.mpr e
  have hA : ∀ a ∈ posW [true] x, a ≤ n := fun a ha => by
    have := ((mem_posW_true x a).mp ha).1; omega
  have hB : ∀ b ∈ posW [true] y, b ≤ n := fun b hb => by
    have := ((mem_posW_true y b).mp hb).1; omega
  obtain ⟨p, hp, hple, i, hi, hres⟩ :=
    chase21_sqrt_exists_prime_residue_sharp (by omega) hAB hA hB
  have hdiff : ((posW [true] x).filter fun j => j % p = i % p).card ≠
      ((posW [true] y).filter fun j => j % p = i % p).card := by
    rw [Nat.mod_eq_of_lt hi]
    exact hres
  have hsep := chase21_sepNat_le_of_posW_residue_ne hne [true] hp.pos i le_rfl
    (by simpa using hp.one_lt.le) hn hx.le hy.le hdiff
  have hlogn : 0 ≤ (44 / 10 : ℝ) * Real.log n := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have := mul_le_mul_of_nonneg_right hple hlogn
  nlinarith

end BEK99Analytic

/-! ## Section 11: Chase '21 Lemma 7 (Circular-Lune Hadamard Three-Lines) and Chord Bound -/

section CircularLune

/-- The conformal parametrization `Φ_a(ζ) = (e^{ia} + e^{-ia} e^{iζ}) / (1 + e^{iζ})` of the
circular lune `I_0 .. I_a` from the vertical strip `0 ≤ Re ζ ≤ a` (`0 < a < π`):
- `Re ζ = 0` traces the chord `I_0` connecting `e^{ia}` and `e^{-ia}`;
- `Re ζ = a` traces the unit-circle arc `I_a = {e^{iθ} : |θ| < a}`;
- `Re ζ = t ∈ (0, a)` traces `I_t = {z : arg((e^{ia} - z)/(z - e^{-ia})) = t}`. -/
noncomputable def luneMap (a : ℝ) (ζ : ℂ) : ℂ :=
  (Complex.exp (Complex.I * a) + Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * ζ)) /
    (1 + Complex.exp (Complex.I * ζ))

/-- On the closed strip `0 ≤ Re ζ ≤ a < π`, the denominator `1 + e^{iζ}` never vanishes. -/
theorem luneMap_denom_ne_zero {a : ℝ} (ha1 : a < Real.pi) {ζ : ℂ}
    (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ a) : 1 + Complex.exp (Complex.I * ζ) ≠ 0 := by
  intro heq
  have hexp : Complex.exp (Complex.I * ζ) = -1 := by linear_combination heq
  have him : (Complex.exp (Complex.I * ζ)).im = 0 := by rw [hexp]; simp
  have hre : (Complex.exp (Complex.I * ζ)).re = -1 := by rw [hexp]; simp
  have hIz : Complex.I * ζ = (-(ζ.im) : ℂ) + (ζ.re : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hIz, Complex.exp_add, Complex.exp_mul_I] at hre him
  have hre_e : (Complex.exp (-(ζ.im : ℂ)) * (Complex.cos ζ.re + Complex.sin ζ.re * Complex.I)).re =
      Real.exp (-ζ.im) * Real.cos ζ.re := by
    rw [show (-(ζ.im : ℂ)) = ((-ζ.im : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
      add_zero]
  have him_e : (Complex.exp (-(ζ.im : ℂ)) * (Complex.cos ζ.re + Complex.sin ζ.re * Complex.I)).im =
      Real.exp (-ζ.im) * Real.sin ζ.re := by
    rw [show (-(ζ.im : ℂ)) = ((-ζ.im : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero,
      add_zero, zero_add]
  rw [hre_e] at hre
  rw [him_e] at him
  have hpos : 0 < Real.exp (-ζ.im) := Real.exp_pos _
  have hsin0 : Real.sin ζ.re = 0 := (mul_eq_zero.mp him).resolve_left hpos.ne'
  rcases eq_or_lt_of_le h0 with hre0 | hre_pos
  · rw [← hre0, Real.cos_zero, mul_one] at hre
    linarith
  · have hsin_pos : 0 < Real.sin ζ.re := Real.sin_pos_of_pos_of_lt_pi hre_pos (by linarith)
    linarith

/-- On `Re ζ = 0`, `luneMap a ζ` lies on the open chord `I_0` between `e^{ia}` and `e^{-ia}`:
specifically `luneMap a (I * y) = cos a + i * (sin a * tanh(y/2))`, with real part `cos a` and
imaginary part in `(-sin a, sin a)`. -/
theorem luneMap_left_edge {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi) {ζ : ℂ} (hre : ζ.re = 0) :
    (luneMap a ζ).re = Real.cos a ∧ |(luneMap a ζ).im| < Real.sin a := by
  have hζ : ζ = (ζ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
  have hIz : Complex.I * ζ = ((-ζ.im : ℝ) : ℂ) := by
    rw [hζ]; apply Complex.ext <;> simp
  set r : ℝ := Real.exp (-ζ.im)
  have hr : 0 < r := Real.exp_pos _
  have hval : luneMap a ζ = ((Real.cos a : ℝ) : ℂ) +
      (((1 - r) / (1 + r) * Real.sin a : ℝ) : ℂ) * Complex.I := by
    dsimp [luneMap]
    rw [hIz, show Complex.exp ((-ζ.im : ℝ) : ℂ) = (r : ℂ) by rw [← Complex.ofReal_exp]]
    have he1 : Complex.exp (Complex.I * a) = Real.cos a + Real.sin a * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have he2 : Complex.exp (-(Complex.I * a)) = Real.cos a - Real.sin a * Complex.I := by
      rw [show -(Complex.I * a) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he1, he2]
    have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast
    field_simp [h1r]
    ring
  rw [hval]
  refine ⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]; ring, ?_⟩
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 ha1
  rw [abs_mul, abs_of_pos hsin_pos]
  have hfrac : |(1 - r) / (1 + r)| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + r), div_lt_one (by linarith)]
    rw [abs_lt]
    constructor <;> linarith
  nlinarith

/-- On `Re ζ = a`, `luneMap a ζ` lies on the unit-circle arc `I_a = {e^{iθ} : |θ| < a}`. -/
theorem luneMap_right_edge {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi) {ζ : ℂ} (hre : ζ.re = a) :
    ∃ θ : ℝ, |θ| < a ∧ luneMap a ζ = Complex.exp (Complex.I * θ) := by
  have hζ : ζ = (a : ℂ) + (ζ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  set r : ℝ := Real.exp (-ζ.im)
  have hr : 0 < r := Real.exp_pos _
  -- Compute `luneMap a ζ = (e^{ia} + r) / (1 + r e^{ia})`, which has norm 1 and angle in `(-a, a)`
  have hIz : Complex.I * ζ = ((-ζ.im : ℝ) : ℂ) + Complex.I * a := by
    rw [hζ]; apply Complex.ext <;> simp
  have hval : luneMap a ζ = (Complex.exp (Complex.I * a) + (r : ℂ)) /
      (1 + (r : ℂ) * Complex.exp (Complex.I * a)) := by
    dsimp [luneMap]
    rw [hIz, Complex.exp_add, ← Complex.ofReal_exp]
    have hmul : Complex.exp (-(Complex.I * a)) * ((r : ℂ) * Complex.exp (Complex.I * a)) = (r : ℂ) := by
      calc Complex.exp (-(Complex.I * a)) * ((r : ℂ) * Complex.exp (Complex.I * a))
          = (r : ℂ) * (Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * a)) := by ring
        _ = (r : ℂ) * 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        _ = (r : ℂ) := mul_one _
    rw [hmul]
  -- Write `luneMap a ζ = e^{ia/2} * ((e^{ia/2} + r e^{-ia/2}) / (e^{-ia/2} + r e^{ia/2}))`
  -- Wait: simpler! `z = (e^{ia} + r) / (1 + r e^{ia})`, check `‖z‖ = 1` and `|arg z| < a`!
  let num : ℂ := Complex.exp (Complex.I * a) + (r : ℂ)
  let den : ℂ := 1 + (r : ℂ) * Complex.exp (Complex.I * a)
  have hden_ne : den ≠ 0 := by
    have h := luneMap_denom_ne_zero ha1 (by linarith) (le_of_eq hre)
    rwa [hIz, Complex.exp_add, ← Complex.ofReal_exp] at h
  have hnorm : ‖luneMap a ζ‖ = 1 := by
    have hval' : luneMap a ζ = num / den := hval
    rw [hval', norm_div]
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * a)) = Complex.exp (-(Complex.I * a)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    have hden_eq : den = Complex.exp (Complex.I * a) * starRingEnd ℂ num := by
      dsimp [den, num]
      rw [map_add, hconj, Complex.conj_ofReal, mul_add]
      have h1 : Complex.exp (Complex.I * a) * Complex.exp (-(Complex.I * a)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [h1]
      ring
    rw [hden_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_conj]
    have hnum_ne : num ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero] at hden_eq
      exact hden_ne hden_eq
    exact div_self (norm_ne_zero_iff.mpr hnum_ne)
  -- Express `z = e^{i θ}` using `θ = Complex.arg (luneMap a ζ)`
  refine ⟨Complex.arg (luneMap a ζ), ?_, ?_⟩
  · have hz_eq : luneMap a ζ = Complex.exp (Complex.I * (Complex.arg (luneMap a ζ) : ℂ)) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (luneMap a ζ)
      rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h1
      exact h1.symm
    have hre_z : (luneMap a ζ).re = Real.cos (Complex.arg (luneMap a ζ)) := by
      conv_lhs => rw [hz_eq]
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring
    have hre_gt : Real.cos a < (luneMap a ζ).re := by
      have hval' : luneMap a ζ = num / den := hval
      rw [hval', Complex.div_re]
      have hea : Complex.exp (Complex.I * a) = ((Real.cos a : ℝ) : ℂ) +
          ((Real.sin a : ℝ) : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hnum_re : num.re = Real.cos a + r := by
        dsimp [num]; rw [hea]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im]; ring
      have hnum_im : num.im = Real.sin a := by
        dsimp [num]; rw [hea]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re]; ring
      have hden_re : den.re = 1 + r * Real.cos a := by
        dsimp [den]; rw [hea]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]; ring
      have hden_im : den.im = r * Real.sin a := by
        dsimp [den]; rw [hea]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_re]; ring
      have hnsq : Complex.normSq den = 1 + 2 * r * Real.cos a + r ^ 2 := by
        rw [Complex.normSq_apply, hden_re, hden_im]
        have hsc := Real.sin_sq_add_cos_sq a
        nlinarith
      have hnsq_pos : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden_ne
      rw [hnum_re, hnum_im, hden_re, hden_im, ← add_div, lt_div_iff₀ hnsq_pos, hnsq]
      have hsc := Real.sin_sq_add_cos_sq a
      have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 ha1
      have hpos_diff : 0 < 2 * r * Real.sin a ^ 2 := by positivity
      nlinarith
    rw [hre_z] at hre_gt
    by_contra hge
    push Not at hge
    have harg_le : |Complex.arg (luneMap a ζ)| ≤ Real.pi := Complex.abs_arg_le_pi _
    have hcos_le : Real.cos (Complex.arg (luneMap a ζ)) ≤ Real.cos a := by
      rw [← Real.cos_abs (Complex.arg (luneMap a ζ))]
      exact Real.strictAntiOn_cos.antitoneOn ⟨ha0.le, ha1.le⟩
        ⟨abs_nonneg _, harg_le⟩ hge
    linarith
  · have h1 := Complex.norm_mul_exp_arg_mul_I (luneMap a ζ)
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h1
    exact h1.symm

/-- On the entire closed strip `0 ≤ Re ζ ≤ a < π`, `‖luneMap a ζ‖ ≤ 1`. -/
theorem norm_luneMap_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi) {ζ : ℂ}
    (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ a) : ‖luneMap a ζ‖ ≤ 1 := by
  have hden_ne := luneMap_denom_ne_zero ha1 h0 h1
  dsimp [luneMap]
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
  -- Compare `normSq num ≤ normSq den`
  have hnsq_le : Complex.normSq (Complex.exp (Complex.I * a) +
      Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * ζ)) ≤
      Complex.normSq (1 + Complex.exp (Complex.I * ζ)) := by
    let r : ℝ := Real.exp (-ζ.im)
    have hr : 0 < r := Real.exp_pos _
    have hIz : Complex.I * ζ = ((-ζ.im : ℝ) : ℂ) + (ζ.re : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hew : Complex.exp (Complex.I * ζ) =
        (r : ℂ) * (Real.cos ζ.re + Real.sin ζ.re * Complex.I) := by
      rw [hIz, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have hea : Complex.exp (Complex.I * a) = Real.cos a + Real.sin a * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hema : Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * ζ) =
        (r : ℂ) * (Real.cos (ζ.re - a) + Real.sin (ζ.re - a) * Complex.I) := by
      rw [← Complex.exp_add]
      have harg : -(Complex.I * a) + Complex.I * ζ =
          ((-ζ.im : ℝ) : ℂ) + ((ζ.re - a : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp
        · simp; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    rw [hema, hew, hea, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, zero_mul, sub_zero, add_zero, zero_add]
    have hsc1 := Real.sin_sq_add_cos_sq a
    have hsc2 := Real.sin_sq_add_cos_sq (ζ.re - a)
    have hsc3 := Real.sin_sq_add_cos_sq ζ.re
    have hcos_sub : Real.cos a * Real.cos (ζ.re - a) + Real.sin a * Real.sin (ζ.re - a) =
        Real.cos (2 * a - ζ.re) := by
      rw [← Real.cos_sub]
      congr 1
      ring
    -- `cos (2a - ζ.re) - cos ζ.re = -2 sin a sin (a - ζ.re) ≤ 0` since `a, a - ζ.re ∈ [0, π]`
    have hcos_ineq : Real.cos (2 * a - ζ.re) ≤ Real.cos ζ.re := by
      have hdiff : Real.cos ζ.re - Real.cos (2 * a - ζ.re) =
          2 * Real.sin a * Real.sin (a - ζ.re) := by
        have := Real.cos_sub_cos ζ.re (2 * a - ζ.re)
        rw [show (ζ.re + (2 * a - ζ.re)) / 2 = a by ring,
          show (ζ.re - (2 * a - ζ.re)) / 2 = -(a - ζ.re) by ring, Real.sin_neg] at this
        linarith
      have hs1 : 0 ≤ Real.sin a := (Real.sin_pos_of_pos_of_lt_pi ha0 ha1).le
      have hs2 : 0 ≤ Real.sin (a - ζ.re) := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      nlinarith
    have hdiff_nsq : ((1 + r * Real.cos ζ.re) * (1 + r * Real.cos ζ.re) +
          r * Real.sin ζ.re * (r * Real.sin ζ.re)) -
        ((Real.cos a + r * Real.cos (ζ.re - a)) * (Real.cos a + r * Real.cos (ζ.re - a)) +
          (Real.sin a + r * Real.sin (ζ.re - a)) * (Real.sin a + r * Real.sin (ζ.re - a))) =
        2 * r * (Real.cos ζ.re - Real.cos (2 * a - ζ.re)) := by
      linear_combination r ^ 2 * hsc3 - hsc1 - r ^ 2 * hsc2 - 2 * r * hcos_sub
    nlinarith
  have hsq : ‖Complex.exp (Complex.I * a) +
      Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * ζ)‖ ^ 2 ≤
      ‖1 + Complex.exp (Complex.I * ζ)‖ ^ 2 := by
    simpa [Complex.sq_norm] using hnsq_le
  nlinarith [norm_nonneg (Complex.exp (Complex.I * a) +
      Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * ζ)),
    norm_nonneg (1 + Complex.exp (Complex.I * ζ))]

/-- **Chase '21 Lemma 7 (= Borwein–Erdélyi '97 Lemma 4.3, Circular-Lune Hadamard Three-Lines):**
for any polynomial `g : ℂ[X]` and `0 < a < π`, if `‖g(z)‖ ≤ M₀` on the chord `I_0` and
`‖g(e^{iθ})‖ ≤ M_a` on the unit-circle arc `I_a = {|θ| < a}`, then for every `z = luneMap a ζ` on
the midline arc `I_{a/2}` (`Re ζ = a / 2`),
`‖g(z)‖ ≤ √(M₀ * M_a)` (and more generally `‖g(luneMap a ζ)‖ ≤ M₀ ^ (1 - t) * M_a ^ t` for
`Re ζ = t * a`, `t ∈ [0, 1]`). -/
theorem chase21_lemma7_lune_interpolation {g : ℂ[X]} {a M₀ M_a : ℝ} (ha0 : 0 < a)
    (ha1 : a < Real.pi) (hM₀ : ∀ z : ℂ, z.re = Real.cos a → |z.im| < Real.sin a → ‖g.eval z‖ ≤ M₀)
    (hMa : ∀ θ : ℝ, |θ| < a → ‖g.eval (Complex.exp (Complex.I * θ))‖ ≤ M_a)
    {ζ : ℂ} (hζ : ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 a) :
    ‖g.eval (luneMap a ζ)‖ ≤ M₀ ^ (1 - ζ.re / a) * M_a ^ (ζ.re / a) := by
  let G : ℂ → ℂ := fun w => g.eval (luneMap a w)
  have hG_diff : DiffContOnCl ℂ G (Complex.HadamardThreeLines.verticalStrip 0 a) := by
    have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 a) =
        Complex.HadamardThreeLines.verticalClosedStrip 0 a := by
      have h1 : Complex.HadamardThreeLines.verticalStrip 0 a =
          Complex.re ⁻¹' Set.Ioo 0 a := rfl
      have h2 : Complex.HadamardThreeLines.verticalClosedStrip 0 a =
          Complex.re ⁻¹' Set.Icc 0 a := rfl
      rw [h1, h2]
      have hsurj : Function.Surjective Complex.reCLM := fun r => ⟨(r : ℂ), Complex.ofReal_re r⟩
      have hopen : IsOpenMap Complex.re := Complex.reCLM.isOpenMap hsurj
      have hpre := hopen.preimage_closure_eq_closure_preimage Complex.continuous_re (Set.Ioo 0 a)
      rw [← hpre, closure_Ioo ha0.ne]
    have hdiff_on : ∀ w ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 a,
        DifferentiableAt ℂ G w := fun w hw => by
      have hden := luneMap_denom_ne_zero ha1 hw.1 hw.2
      have hnum_d : DifferentiableAt ℂ
          (fun u => Complex.exp (Complex.I * a) +
            Complex.exp (-(Complex.I * a)) * Complex.exp (Complex.I * u)) w :=
        ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).const_mul _).const_add
          _ |>.differentiableAt
      have hden_d : DifferentiableAt ℂ (fun u => 1 + Complex.exp (Complex.I * u)) w :=
        ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).const_add
          _).differentiableAt
      exact (g.differentiableAt).comp w (hnum_d.div hden_d hden)
    refine ⟨fun w hw => (hdiff_on w ⟨hw.1.le, hw.2.le⟩).differentiableWithinAt, ?_⟩
    rw [hcl]
    exact fun w hw => (hdiff_on w hw).continuousAt.continuousWithinAt
  have hG_bdd : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip 0 a) := by
    refine ⟨∑ i ∈ Finset.range (g.natDegree + 1), ‖g.coeff i‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    change ‖g.eval (luneMap a w)‖ ≤ _
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * (luneMap a w) ^ i‖
        ≤ ∑ i ∈ Finset.range (g.natDegree + 1), ‖g.coeff i * (luneMap a w) ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), ‖g.coeff i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_pow]
          have hle := norm_luneMap_le_one ha0 ha1 hw.1 hw.2
          have hpow : ‖luneMap a w‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
          calc ‖g.coeff i‖ * ‖luneMap a w‖ ^ i ≤ ‖g.coeff i‖ * 1 :=
                mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
            _ = ‖g.coeff i‖ := mul_one _
  have hleft : ∀ w ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖G w‖ ≤ M₀ := fun w hw => by
    have ⟨hre, him⟩ := luneMap_left_edge ha0 ha1 hw
    exact hM₀ _ hre him
  have hright : ∀ w ∈ Complex.re ⁻¹' {a}, ‖G w‖ ≤ M_a := fun w hw => by
    obtain ⟨θ, hθ, heq⟩ := luneMap_right_edge ha0 ha1 hw
    change ‖g.eval (luneMap a w)‖ ≤ M_a
    rw [heq]
    exact hMa θ hθ
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    ha0 hζ hG_diff hG_bdd hleft hright
  simpa only [sub_zero] using hhad

/-- **Exact chord bound (sharper than Chase '21 §7.2's `2 / sin a`):** if `f : ℂ[X]` has
`‖f.coeff i‖ ≤ 1` for all `i`, and `z` lies on the open chord `I_0` (`z.re = cos a`,
`|z.im| < sin a`), then `‖(z - e^{ia})(z - e^{-ia}) * f(z)‖ ≤ 2`. -/
theorem chase21_chord_mul_bound {f : ℂ[X]} (hbd : ∀ i, ‖f.coeff i‖ ≤ 1) {a : ℝ}
    {z : ℂ} (hre : z.re = Real.cos a) (him : |z.im| < Real.sin a) :
    ‖(z - Complex.exp (Complex.I * a)) * (z - Complex.exp (-(Complex.I * a))) * f.eval z‖ ≤ 2 := by
  have hea : Complex.exp (Complex.I * a) = Real.cos a + Real.sin a * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hema : Complex.exp (-(Complex.I * a)) = Real.cos a - Real.sin a * Complex.I := by
    rw [show -(Complex.I * a) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h1 : z - Complex.exp (Complex.I * a) = ((z.im - Real.sin a : ℝ) : ℂ) * Complex.I := by
    rw [hea]; apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, hre]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
  have h2 : z - Complex.exp (-(Complex.I * a)) = ((z.im + Real.sin a : ℝ) : ℂ) * Complex.I := by
    rw [hema]; apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, hre]; ring
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]; ring
  have hnorm_fac : ‖(z - Complex.exp (Complex.I * a)) * (z - Complex.exp (-(Complex.I * a)))‖ =
      1 - ‖z‖ ^ 2 := by
    rw [h1, h2, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlt1 : z.im - Real.sin a < 0 := by linarith [(abs_lt.mp him).2]
    have hgt2 : 0 < z.im + Real.sin a := by linarith [(abs_lt.mp him).1]
    rw [abs_of_neg hlt1, abs_of_pos hgt2]
    have hzn : ‖z‖ ^ 2 = Real.cos a ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre]; ring
    have hsc := Real.sin_sq_add_cos_sq a
    nlinarith
  have hzn_lt : ‖z‖ < 1 := by
    have hzn : ‖z‖ ^ 2 = Real.cos a ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre]; ring
    have hsc := Real.sin_sq_add_cos_sq a
    have hsq_lt : ‖z‖ ^ 2 < 1 := by
      have : z.im ^ 2 < Real.sin a ^ 2 := by
        rw [← sq_abs z.im]
        exact sq_lt_sq' (by linarith [abs_nonneg z.im]) him
      nlinarith
    nlinarith [norm_nonneg z]
  rw [norm_mul, hnorm_fac]
  calc (1 - ‖z‖ ^ 2) * ‖f.eval z‖ ≤ (1 - ‖z‖ ^ 2) * (1 / (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left (norm_eval_le_inv_one_sub hbd hzn_lt) (by nlinarith [norm_nonneg z])
    _ = 1 + ‖z‖ := by
        have hne : 1 - ‖z‖ ≠ 0 := by linarith
        field_simp [hne]
        ring
    _ ≤ 2 := by linarith

/-- **Chase '21 §7.2 (Theorem 5 from a Lower Bound on the Lune `G_a`):** let `f : ℂ[X]` satisfy
`‖f.coeff i‖ ≤ 1`, `0 < a < π`, and `g(X) = (X - e^{ia})(X - e^{-ia}) f(X)`.  If
`‖f(e^{iθ})‖ ≤ L` on the arc `I_a = {|θ| < a}`, then on the entire closed lune `G_a`
(`luneMap a ζ` for `a/2 ≤ Re ζ ≤ a`), `‖g(z)‖ ≤ max (4 * L) (√(8 * L))`. -/
theorem chase21_thm5_from_lune_bound {f : ℂ[X]} (hbd : ∀ i, ‖f.coeff i‖ ≤ 1) {a L : ℝ}
    (ha0 : 0 < a) (ha1 : a < Real.pi) (hL0 : 0 ≤ L)
    (hL : ∀ θ : ℝ, |θ| < a → ‖f.eval (Complex.exp (Complex.I * θ))‖ ≤ L)
    {ζ : ℂ} (hζ1 : a / 2 ≤ ζ.re) (hζ2 : ζ.re ≤ a) :
    let g : ℂ[X] := (X - Polynomial.C (Complex.exp (Complex.I * a))) *
      (X - Polynomial.C (Complex.exp (-(Complex.I * a)))) * f
    ‖g.eval (luneMap a ζ)‖ ≤ max (4 * L) (Real.sqrt (8 * L)) := by
  intro g
  have hM₀ : ∀ z : ℂ, z.re = Real.cos a → |z.im| < Real.sin a → ‖g.eval z‖ ≤ 2 := by
    intro z hre him
    dsimp [g]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact chase21_chord_mul_bound hbd hre him
  have hMa : ∀ θ : ℝ, |θ| < a → ‖g.eval (Complex.exp (Complex.I * θ))‖ ≤ 4 * L := by
    intro θ hθ
    dsimp [g]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      norm_mul]
    have h1 : ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * a)‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (Complex.I * θ)‖ + ‖Complex.exp (Complex.I * a)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num
    have h2 : ‖Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * a))‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (Complex.I * θ)‖ + ‖Complex.exp (-(Complex.I * a))‖ := norm_sub_le _ _
        _ = 2 := by
            rw [Complex.norm_exp_I_mul_ofReal,
              show -(Complex.I * a) = Complex.I * ((-a : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_exp_I_mul_ofReal]
            norm_num
    calc ‖Complex.exp (Complex.I * θ) - Complex.exp (Complex.I * a)‖ *
          ‖Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * a))‖ *
          ‖f.eval (Complex.exp (Complex.I * θ))‖
        ≤ 2 * 2 * L := by gcongr; exact hL θ hθ
      _ = 4 * L := by ring
  have hζ_mem : ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 a := ⟨by linarith, hζ2⟩
  have hhad := chase21_lemma7_lune_interpolation ha0 ha1 hM₀ hMa hζ_mem
  set t : ℝ := ζ.re / a
  have ht1 : 1 / 2 ≤ t := by rw [div_le_div_iff₀ (by norm_num) ha0]; linarith
  have ht2 : t ≤ 1 := (div_le_one ha0).mpr hζ2
  rcases eq_or_lt_of_le hL0 with rfl | hLpos
  · have h0pow : (4 * (0 : ℝ)) ^ t = 0 := by rw [mul_zero]; exact Real.zero_rpow (by linarith)
    rw [h0pow, mul_zero] at hhad
    exact hhad.trans (le_max_of_le_left (by norm_num))
  · rcases le_or_gt (4 * L) 2 with h4L | h4L
    · refine hhad.trans (le_max_of_le_right ?_)
      have hratio : 1 ≤ 2 / (4 * L) := (one_le_div (by positivity)).mpr h4L
      have hpow : (2 / (4 * L)) ^ (1 - t) ≤ (2 / (4 * L)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hratio (by linarith)
      have hrew : (2 : ℝ) ^ (1 - t) * (4 * L) ^ t = (4 * L) * (2 / (4 * L)) ^ (1 - t) := by
        rw [Real.div_rpow (by norm_num) (by positivity)]
        have hpos4L : 0 < 4 * L := by positivity
        have hne : (4 * L) ^ (1 - t) ≠ 0 := (Real.rpow_pos_of_pos hpos4L (1 - t)).ne'
        have hadd : (4 * L) ^ t * (4 * L) ^ (1 - t) = 4 * L := by
          rw [← Real.rpow_add hpos4L, add_sub_cancel, Real.rpow_one]
        field_simp [hne]
        exact hadd
      have hsqrt : (4 * L) * (2 / (4 * L)) ^ (1 / 2 : ℝ) = Real.sqrt (8 * L) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
          show (4 * L) * (Real.sqrt 2 / Real.sqrt (4 * L)) =
            (4 * L / Real.sqrt (4 * L)) * Real.sqrt 2 by ring,
          Real.div_sqrt, ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      rw [hrew, ← hsqrt]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    · refine hhad.trans (le_max_of_le_left ?_)
      have h1 : (2 : ℝ) ^ (1 - t) ≤ (4 * L) ^ (1 - t) :=
        Real.rpow_le_rpow (by norm_num) h4L.le (by linarith)
      calc (2 : ℝ) ^ (1 - t) * (4 * L) ^ t ≤ (4 * L) ^ (1 - t) * (4 * L) ^ t :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
        _ = (4 * L) ^ ((1 - t) + t) := (Real.rpow_add (by positivity) _ _).symm
        _ = 4 * L := by simp

end CircularLune

end PNP.Chase21SparsePolynomialSeparatingWordsCore
