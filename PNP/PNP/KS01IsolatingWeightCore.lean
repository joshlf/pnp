/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev

/-!
# Klivans–Spielman (STOC 2001) Isolating Weight Vectors & Modular Monomial Separation

This module formalizes the monomial-isolation foundations of Adam R. Klivans and Daniel Spielman,
*"Randomness efficient identity testing of multivariate polynomials"*, *Proceedings of the
Thirty-Third Annual ACM Symposium on Theory of Computing (STOC 2001)*, pp. 216–223, 2001,
`doi:10.1145/380752.380801`.

Specifically, we establish:

1. **Multivariate Sparsity, Degree Bounds, and Weight-Vector Substitution (`Section 1`):**
   - Defines monomial weights `monomialWeight w m = ∑ i, m i * w i`, individual and total degree
     predicates (`IsIndivDegLe`, `IsTotalDegLe`), sparsity (`IsSparse`), full monomial isolation
     (`IsIsolatingWeight`), single-monomial isolation (`HasIsolatedMonomial`), and the univariate
     weight-substitution homomorphism `substWeights w P = P(t^{w_0}, ..., t^{w_{n-1}})`.
   - Proves the exact coefficient-projection formula `coeff_substWeights`, showing that an isolated
     monomial `u ∈ P.support` survives cancellation with exact coefficient `P.coeff u ≠ 0`, and
     proving degree bounds `natDegree_substWeights_le_totalDeg` and
     `natDegree_substWeights_le_indivDeg`.

2. **Kronecker Substitution & Exponential Degree Blowup (`Section 2`):**
   - Defines the base-`(d + 1)` Kronecker encoding `kroneckerEncode d m = ∑ i, m i * (d + 1)^i`
     and univariate substitution `kroneckerSubst d P`.
   - Proves injectivity on individual-degree-`≤ d` monomials (`kronecker_injective`), exact
     zero-testing equivalence (`kroneckerSubst_eq_zero_iff`), strict upper bound
     `kroneckerEncode_lt_pow`, and an explicit exponential-degree witness
     `kroneckerSubst_natDegree_exp_witness` (`natDegree = (d + 1)^n - 1`) explaining why naive
     Kronecker substitution incurs exponential univariate degree `O((d + 1)^n)`.

3. **Explicit Chebyshev Prime Lower Bound & Kronecker-mod-`p` Isolation (`Section 3`):**
   - Derives a pure-`ℕ` explicit `O(K log K)` prime-counting lower bound `card_primesLE_gt` from
     Mathlib's Chebyshev `lcmUpto` / central-binomial divisibility (`K < (Nat.primesLE P).card`
     for `P = 8 * K * (Nat.log 2 K + 4)`).
   - Defines modular Kronecker weights `modKroneckerWeight d p i = (d + 1)^i % p` and proves
     `ks01_prime_mod_isolation`: for any set `M` of at most `s` distinct monomials of individual
     degree `≤ d`, there exists a prime `p ≤ P(n, d, s) = O(n s^2 log(d + 2) log(n s log(d + 2)))`
     not dividing the pairwise Kronecker difference product, so `modKroneckerWeight d p` strictly
     separates every pair of monomials in `M` with polynomial univariate degree `O(n d p)`.

4. **Klivans–Spielman Geometric `(1, k, k^2, ...) mod p` Isolating Family (`Section 4`):**
   - Uses Bertrand's postulate to define a computable prime selector `ksPrimeAbove m` with
     `m < ksPrimeAbove m ≤ 2 * max m 1`.
   - Uses univariate root counting over the prime field `ZMod p` on the difference polynomial
     `Q_{u, v}(Y) = ∑ i, (u_i - v_i) * Y^i` (`natDegree ≤ n - 1`) to prove BOTH:
     * **Single-monomial isolation (`ks01_geom_single_isolation`):** for any prime `p > d`, at most
       `(n - 1) * (M.card - 1)` values `k < p` fail to isolate a fixed `u ∈ M`, yielding an
       `O(n s)`-size geometric weight family with univariate degree `poly(n, d, s)`;
     * **All-pairs isolation (`ks01_geom_all_pairs_isolation`):** for any prime `p > d`, at most
       `(n - 1) * M.card.choose 2` values `k < p` fail to separate all pairs in `M`;
     * **Simultaneous multi-set isolation (`ks01_geom_simultaneous_isolation`):** for any family
       `M_1, ..., M_r` of nonempty sets of size `≤ s`, at most `r * (n - 1) * (s - 1)` values
       `k < p` fail to isolate at least one monomial in every `M_j` simultaneously.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KS01IsolatingWeightCore

open scoped BigOperators Polynomial

/-! ## Section 1: Monomial Weights, Sparsity, Isolation, and Univariate Substitution -/

section MonomialWeights

/-- Weighted degree of an exponent vector `m : Fin n →₀ ℕ` under weight vector `w : Fin n → ℕ`. -/
def monomialWeight {n : ℕ} (w : Fin n → ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, m i * w i

/-- Monomial weight of the zero exponent vector is `0`. -/
@[simp] theorem monomialWeight_zero {n : ℕ} (w : Fin n → ℕ) :
    monomialWeight w 0 = 0 := by
  simp [monomialWeight]

/-- Monomial weight is additive in the exponent vector. -/
theorem monomialWeight_add {n : ℕ} (w : Fin n → ℕ) (u v : Fin n →₀ ℕ) :
    monomialWeight w (u + v) = monomialWeight w u + monomialWeight w v := by
  simp only [monomialWeight, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Monomial weight of a single basis vector `Finsupp.single i k` equals `k * w i`. -/
@[simp] theorem monomialWeight_single {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    monomialWeight w (Finsupp.single i k) = k * w i := by
  classical
  simp [monomialWeight, Finsupp.single_apply]

/-- Monomial weight upper bound from total degree `∑ i, m i ≤ d` and `∀ i, w i ≤ W`. -/
theorem monomialWeight_le_of_sum_le {n d W : ℕ} {w : Fin n → ℕ} {m : Fin n →₀ ℕ}
    (hm : ∑ i : Fin n, m i ≤ d) (hw : ∀ i : Fin n, w i ≤ W) :
    monomialWeight w m ≤ d * W := by
  calc
    monomialWeight w m = ∑ i : Fin n, m i * w i := rfl
    _ ≤ ∑ i : Fin n, m i * W := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ = (∑ i : Fin n, m i) * W := (Finset.sum_mul Finset.univ (fun i => m i) W).symm
    _ ≤ d * W := Nat.mul_le_mul_right W hm

/-- Monomial weight upper bound from individual degree `∀ i, m i ≤ d` and `∀ i, w i ≤ W`. -/
theorem monomialWeight_le_of_indiv_le {n d W : ℕ} {w : Fin n → ℕ} {m : Fin n →₀ ℕ}
    (hm : ∀ i : Fin n, m i ≤ d) (hw : ∀ i : Fin n, w i ≤ W) :
    monomialWeight w m ≤ n * d * W := by
  calc
    monomialWeight w m = ∑ i : Fin n, m i * w i := rfl
    _ ≤ ∑ _i : Fin n, d * W := Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hm i) (hw i)
    _ = n * (d * W) := by simp
    _ = n * d * W := (Nat.mul_assoc n d W).symm

/-- Predicate stating that every monomial in `P.support` has individual degree at most `d`
in every variable `i : Fin n`. -/
def IsIndivDegLe {F : Type*} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (d : ℕ) : Prop :=
  ∀ m ∈ P.support, ∀ i : Fin n, m i ≤ d

/-- Predicate stating that `P` has total degree at most `d`. -/
def IsTotalDegLe {F : Type*} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (d : ℕ) : Prop :=
  P.totalDegree ≤ d

/-- Predicate stating that `P` is `s`-sparse, i.e., has at most `s` nonzero monomials. -/
def IsSparse {F : Type*} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (s : ℕ) : Prop :=
  P.support.card ≤ s

/-- For any monomial `m ∈ P.support`, the sum of exponents `∑ i, m i` is at most `P.totalDegree`. -/
theorem sum_le_totalDegree_of_mem_support {F : Type*} [CommSemiring F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} {m : Fin n →₀ ℕ} (hm : m ∈ P.support) :
    ∑ i : Fin n, m i ≤ P.totalDegree := by
  have h1 : m.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  have h2 : m.sum (fun _ e => e) = ∑ i : Fin n, m i := by
    rw [Finsupp.sum_fintype]
    intro _
    rfl
  omega

/-- Every polynomial of total degree `≤ d` also has individual degree `≤ d`. -/
theorem isIndivDegLe_of_isTotalDegLe {F : Type*} [CommSemiring F] {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (h : IsTotalDegLe P d) : IsIndivDegLe P d := by
  intro m hm i
  have hle : m i ≤ ∑ j : Fin n, m j :=
    Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_trans hle (le_trans (sum_le_totalDegree_of_mem_support hm) h)

/-- Full all-pairs monomial isolation: `w` assigns strictly distinct weights to all monomials
in `M`. -/
def IsIsolatingWeight {n : ℕ} (w : Fin n → ℕ) (M : Finset (Fin n →₀ ℕ)) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, monomialWeight w u = monomialWeight w v → u = v

/-- Single-monomial isolation: `w` isolates a particular monomial `u ∈ M` from every other
monomial in `M`. -/
def IsolatesMonomial {n : ℕ} (w : Fin n → ℕ) (M : Finset (Fin n →₀ ℕ))
    (u : Fin n →₀ ℕ) : Prop :=
  u ∈ M ∧ ∀ v ∈ M, v ≠ u → monomialWeight w v ≠ monomialWeight w u

/-- Existence of at least one isolated monomial in `M` under `w`. -/
def HasIsolatedMonomial {n : ℕ} (w : Fin n → ℕ) (M : Finset (Fin n →₀ ℕ)) : Prop :=
  ∃ u ∈ M, ∀ v ∈ M, v ≠ u → monomialWeight w v ≠ monomialWeight w u

/-- Full isolation on a nonempty set `M` yields an isolated monomial (in fact, a unique
maximizer of `monomialWeight w`). -/
theorem hasIsolatedMonomial_of_isIsolatingWeight {n : ℕ} {w : Fin n → ℕ}
    {M : Finset (Fin n →₀ ℕ)} (hne : M.Nonempty) (hiso : IsIsolatingWeight w M) :
    HasIsolatedMonomial w M := by
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, hu, fun v hv hvu heq => hvu (hiso v hv u hu heq)⟩

/-- Full isolation on a nonempty set `M` guarantees a unique maximum-weight monomial in `M`. -/
theorem exists_unique_max_of_isIsolatingWeight {n : ℕ} {w : Fin n → ℕ}
    {M : Finset (Fin n →₀ ℕ)} (hne : M.Nonempty) (hiso : IsIsolatingWeight w M) :
    ∃ u ∈ M, (∀ v ∈ M, monomialWeight w v ≤ monomialWeight w u) ∧
      (∀ v ∈ M, v ≠ u → monomialWeight w v < monomialWeight w u) := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image M (monomialWeight w) hne
  refine ⟨u, hu, hmax, fun v hv hvu => ?_⟩
  have hle := hmax v hv
  have hne_w : monomialWeight w v ≠ monomialWeight w u := fun heq => hvu (hiso v hv u hu heq)
  omega

/-- Univariate weight-vector substitution homomorphism `P(t^{w_0}, ..., t^{w_{n-1}}) ∈ F[t]`. -/
noncomputable def substWeightsHom {F : Type*} [CommSemiring F] {n : ℕ}
    (w : Fin n → ℕ) : MvPolynomial (Fin n) F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X ^ w i)

/-- Univariate polynomial `P_w(t) := P(t^{w_0}, ..., t^{w_{n-1}})` obtained by substituting
monomial powers `t^{w_i}` for variables `X_i`. -/
noncomputable def substWeights {F : Type*} [CommSemiring F] {n : ℕ}
    (w : Fin n → ℕ) (P : MvPolynomial (Fin n) F) : Polynomial F :=
  substWeightsHom w P

/-- `substWeights w` sends `0` to `0`. -/
@[simp] theorem substWeights_zero {F : Type*} [CommSemiring F] {n : ℕ} (w : Fin n → ℕ) :
    substWeights w (0 : MvPolynomial (Fin n) F) = 0 :=
  map_zero (substWeightsHom w)

/-- `substWeights w` sends `1` to `1`. -/
@[simp] theorem substWeights_one {F : Type*} [CommSemiring F] {n : ℕ} (w : Fin n → ℕ) :
    substWeights w (1 : MvPolynomial (Fin n) F) = 1 :=
  map_one (substWeightsHom w)

/-- `substWeights w` preserves addition. -/
@[simp] theorem substWeights_add {F : Type*} [CommSemiring F] {n : ℕ} (w : Fin n → ℕ)
    (P Q : MvPolynomial (Fin n) F) :
    substWeights w (P + Q) = substWeights w P + substWeights w Q :=
  map_add (substWeightsHom w) P Q

/-- `substWeights w` preserves multiplication. -/
@[simp] theorem substWeights_mul {F : Type*} [CommSemiring F] {n : ℕ} (w : Fin n → ℕ)
    (P Q : MvPolynomial (Fin n) F) :
    substWeights w (P * Q) = substWeights w P * substWeights w Q :=
  map_mul (substWeightsHom w) P Q

/-- `substWeights w` preserves finite products. -/
theorem substWeights_prod {F : Type*} [CommSemiring F] {n : ℕ} {ι : Type*}
    (w : Fin n → ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    substWeights w (∏ j ∈ s, f j) = ∏ j ∈ s, substWeights w (f j) :=
  map_prod (substWeightsHom w) f s

/-- `substWeights w` sends a single multivariate monomial `c * X^m` to the univariate monomial
`c * t^{monomialWeight w m}`. -/
theorem substWeights_monomial {F : Type*} [CommSemiring F] {n : ℕ}
    (w : Fin n → ℕ) (m : Fin n →₀ ℕ) (c : F) :
    substWeights w (MvPolynomial.monomial m c) = Polynomial.monomial (monomialWeight w m) c := by
  unfold substWeights substWeightsHom
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have hprod : m.prod (fun i e => (Polynomial.X ^ w i : Polynomial F) ^ e) =
      Polynomial.X ^ (monomialWeight w m) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Nat.mul_comm (w i) (m i)
  rw [hprod, Polynomial.C_mul_X_pow_eq_monomial]

/-- Exact coefficient projection formula: the `t^e` coefficient of `substWeights w P` equals the
sum of `P.coeff m` over all `m ∈ P.support` with `monomialWeight w m = e`. -/
theorem coeff_substWeights {F : Type*} [CommSemiring F] {n : ℕ}
    (w : Fin n → ℕ) (P : MvPolynomial (Fin n) F) (e : ℕ) :
    (substWeights w P).coeff e =
      ∑ m ∈ P.support with monomialWeight w m = e, P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [substWeights, map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m : Fin n →₀ ℕ,
      (substWeightsHom w (MvPolynomial.monomial m (P.coeff m))).coeff e =
        if monomialWeight w m = e then P.coeff m else 0 := by
    intro m
    change (substWeights w (MvPolynomial.monomial m (P.coeff m))).coeff e = _
    rw [substWeights_monomial, Polynomial.coeff_monomial]
  simp_rw [hterm, Finset.sum_filter]

/-- If `w` isolates a monomial `u ∈ P.support`, then `(substWeights w P).coeff (monomialWeight w u)`
equals `P.coeff u` with zero cancellation. -/
theorem coeff_substWeights_of_isolates {F : Type*} [CommSemiring F] {n : ℕ}
    {w : Fin n → ℕ} {P : MvPolynomial (Fin n) F} {u : Fin n →₀ ℕ}
    (hiso : IsolatesMonomial w P.support u) :
    (substWeights w P).coeff (monomialWeight w u) = P.coeff u := by
  classical
  rw [coeff_substWeights]
  have hfilt : (P.support.filter fun m => monomialWeight w m = monomialWeight w u) = {u} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, heq⟩
      by_contra hne
      exact hiso.2 m hm hne heq
    · rintro rfl
      exact ⟨hiso.1, rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- Existence of an isolated monomial in `P.support` guarantees `substWeights w P ≠ 0`. -/
theorem substWeights_ne_zero_of_hasIsolatedMonomial {F : Type*} [CommSemiring F] {n : ℕ}
    {w : Fin n → ℕ} {P : MvPolynomial (Fin n) F}
    (hiso : HasIsolatedMonomial w P.support) :
    substWeights w P ≠ 0 := by
  obtain ⟨u, hu, hsep⟩ := hiso
  intro h0
  have hcoeff : (substWeights w P).coeff (monomialWeight w u) = P.coeff u :=
    coeff_substWeights_of_isolates ⟨hu, hsep⟩
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hu) hcoeff.symm

/-- Full isolation on `P.support` guarantees `substWeights w P ≠ 0` whenever `P ≠ 0`. -/
theorem substWeights_ne_zero_of_isIsolatingWeight {F : Type*} [CommSemiring F] {n : ℕ}
    {w : Fin n → ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P ≠ 0) (hiso : IsIsolatingWeight w P.support) :
    substWeights w P ≠ 0 := by
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (MvPolynomial.support_eq_empty.mp hemp)
  exact substWeights_ne_zero_of_hasIsolatedMonomial
    (hasIsolatedMonomial_of_isIsolatingWeight hne hiso)

/-- Under full isolation on `P.support`, the unique maximum-weight monomial `u ∈ P.support`
determines the exact `natDegree` and `leadingCoeff` of `substWeights w P`. -/
theorem substWeights_natDegree_and_leadingCoeff_of_isIsolatingWeight
    {F : Type*} [CommSemiring F] {n : ℕ}
    {w : Fin n → ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P ≠ 0) (hiso : IsIsolatingWeight w P.support) :
    ∃ u ∈ P.support,
      (∀ v ∈ P.support, monomialWeight w v ≤ monomialWeight w u) ∧
      (substWeights w P).natDegree = monomialWeight w u ∧
      (substWeights w P).leadingCoeff = P.coeff u := by
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨u, hu, hmax, hstrict⟩ := exists_unique_max_of_isIsolatingWeight hne hiso
  have hcoeff_u : (substWeights w P).coeff (monomialWeight w u) = P.coeff u :=
    coeff_substWeights_of_isolates ⟨hu, fun v hv hvu => (hstrict v hv hvu).ne⟩
  have hne_coeff : (substWeights w P).coeff (monomialWeight w u) ≠ 0 := by
    rw [hcoeff_u]
    exact MvPolynomial.mem_support_iff.mp hu
  have hle : (substWeights w P).natDegree ≤ monomialWeight w u := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun e he => ?_
    rw [coeff_substWeights]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_filter] at hm
    have := hmax m hm.1
    omega
  have hge : monomialWeight w u ≤ (substWeights w P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne_coeff
  have hdeg : (substWeights w P).natDegree = monomialWeight w u := le_antisymm hle hge
  refine ⟨u, hu, hmax, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_u]

/-- General univariate degree bound for `substWeights w P`: if every monomial in `P.support` has
`monomialWeight w m ≤ D`, then `(substWeights w P).natDegree ≤ D`. -/
theorem natDegree_substWeights_le {F : Type*} [CommSemiring F] {n D : ℕ}
    {w : Fin n → ℕ} {P : MvPolynomial (Fin n) F}
    (hbound : ∀ m ∈ P.support, monomialWeight w m ≤ D) :
    (substWeights w P).natDegree ≤ D := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun e he => ?_
  rw [coeff_substWeights]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_filter] at hm
  have := hbound m hm.1
  omega

/-- Univariate degree bound from total degree `P.totalDegree ≤ d` and `∀ i, w i ≤ W`. -/
theorem natDegree_substWeights_le_totalDeg {F : Type*} [CommSemiring F] {n d W : ℕ}
    {w : Fin n → ℕ} {P : MvPolynomial (Fin n) F}
    (hdeg : IsTotalDegLe P d) (hw : ∀ i : Fin n, w i ≤ W) :
    (substWeights w P).natDegree ≤ d * W :=
  natDegree_substWeights_le fun _ hm =>
    monomialWeight_le_of_sum_le (le_trans (sum_le_totalDegree_of_mem_support hm) hdeg) hw

/-- Univariate degree bound from individual degree `IsIndivDegLe P d` and `∀ i, w i ≤ W`. -/
theorem natDegree_substWeights_le_indivDeg {F : Type*} [CommSemiring F] {n d W : ℕ}
    {w : Fin n → ℕ} {P : MvPolynomial (Fin n) F}
    (hdeg : IsIndivDegLe P d) (hw : ∀ i : Fin n, w i ≤ W) :
    (substWeights w P).natDegree ≤ n * d * W :=
  natDegree_substWeights_le fun m hm => monomialWeight_le_of_indiv_le (hdeg m hm) hw

/-- Evaluation compatibility: evaluating `substWeights w P` at `α : F` equals evaluating `P` at
the monomial-curve point `(α^{w_0}, ..., α^{w_{n-1}})`. -/
theorem eval_substWeights {F : Type*} [CommSemiring F] {n : ℕ}
    (w : Fin n → ℕ) (P : MvPolynomial (Fin n) F) (α : F) :
    (substWeights w P).eval α = MvPolynomial.eval (fun i => α ^ w i) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp [substWeights, substWeightsHom]
  | add p q hp hq =>
      simp [hp, hq]
  | mul_X p i hp =>
      simp [substWeights, substWeightsHom] at hp ⊢
      rw [hp]

end MonomialWeights

/-! ## Section 2: Kronecker Substitution & Exponential Degree Blowup -/

section KroneckerSubstitution

/-- Base-`(d + 1)` Kronecker weight vector `i ↦ (d + 1)^i`. -/
def kroneckerWeight (n d : ℕ) : Fin n → ℕ :=
  fun i => (d + 1) ^ (i : ℕ)

/-- Base-`(d + 1)` Kronecker integer encoding of a monomial `m : Fin n →₀ ℕ`. -/
def kroneckerEncode {n : ℕ} (d : ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  monomialWeight (kroneckerWeight n d) m

/-- Univariate Kronecker substitution `x_i ↦ t^{(d + 1)^i}` on `MvPolynomial (Fin n) F`. -/
noncomputable def kroneckerSubst {F : Type*} [CommSemiring F] {n : ℕ}
    (d : ℕ) (P : MvPolynomial (Fin n) F) : Polynomial F :=
  substWeights (kroneckerWeight n d) P

/-- Helper: partial sum of base-`B` digits `< B` over indices `< k` is strictly less than `B^k`. -/
private theorem sum_range_mul_pow_lt {d : ℕ} (f : ℕ → ℕ) (k : ℕ)
    (hf : ∀ j < k, f j ≤ d) :
    ∑ j ∈ Finset.range k, f j * (d + 1) ^ j < (d + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hprev : ∑ j ∈ Finset.range k, f j * (d + 1) ^ j < (d + 1) ^ k :=
        ih fun j hj => hf j (Nat.lt_succ_of_lt hj)
      have hfk : f k ≤ d := hf k (Nat.lt_succ_self k)
      have hmul : f k * (d + 1) ^ k ≤ d * (d + 1) ^ k := Nat.mul_le_mul_right _ hfk
      have hpow : (d + 1) ^ (k + 1) = (d + 1) ^ k + d * (d + 1) ^ k := by
        rw [pow_succ]
        ring
      omega

/-- Helper: rewrite a `Fin n` sum as a `Finset.range n` sum via a guarded `ℕ → ℕ` function. -/
private theorem sum_fin_eq_sum_range_dite {n : ℕ} (g : Fin n → ℕ) :
    ∑ i : Fin n, g i = ∑ j ∈ Finset.range n, if h : j < n then g ⟨j, h⟩ else 0 := by
  have h1 : ∑ i : Fin n, g i = ∑ i : Fin n, (if h : (i : ℕ) < n then g ⟨i, h⟩ else 0) :=
    Finset.sum_congr rfl fun i _ => by simp [i.2]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => if h : j < n then g ⟨j, h⟩ else 0) n]

/-- Every monomial of individual degree `≤ d` has Kronecker encoding strictly less than
`(d + 1)^n`. -/
theorem kroneckerEncode_lt_pow {n d : ℕ} {m : Fin n →₀ ℕ} (hm : ∀ i : Fin n, m i ≤ d) :
    kroneckerEncode d m < (d + 1) ^ n := by
  unfold kroneckerEncode monomialWeight kroneckerWeight
  rw [sum_fin_eq_sum_range_dite]
  have hcongr :
      ∑ j ∈ Finset.range n, (if h : j < n then m ⟨j, h⟩ * (d + 1) ^ j else 0) =
      ∑ j ∈ Finset.range n, (if h : j < n then m ⟨j, h⟩ else 0) * (d + 1) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hcongr]
  exact sum_range_mul_pow_lt (fun j => if h : j < n then m ⟨j, h⟩ else 0) n fun j hj => by
    simp [hj, hm ⟨j, hj⟩]

/-- Helper: base-`(d + 1)` representation is injective on bounded digit functions `Fin n → ℕ`. -/
private theorem sum_range_mul_pow_inj {d : ℕ} :
    ∀ (k : ℕ) (f g : ℕ → ℕ),
      (∀ j < k, f j ≤ d) →
      (∀ j < k, g j ≤ d) →
      (∑ j ∈ Finset.range k, f j * (d + 1) ^ j = ∑ j ∈ Finset.range k, g j * (d + 1) ^ j) →
      ∀ j < k, f j = g j := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ hj; exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
      intro f g hf hg heq
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
      have hsf : ∑ j ∈ Finset.range k, f j * (d + 1) ^ j < (d + 1) ^ k :=
        sum_range_mul_pow_lt f k fun j hj => hf j (Nat.lt_succ_of_lt hj)
      have hsg : ∑ j ∈ Finset.range k, g j * (d + 1) ^ j < (d + 1) ^ k :=
        sum_range_mul_pow_lt g k fun j hj => hg j (Nat.lt_succ_of_lt hj)
      have hfk : f k = g k := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : (f k + 1) * (d + 1) ^ k ≤ g k * (d + 1) ^ k :=
            Nat.mul_le_mul_right _ hlt
          rw [add_mul, one_mul] at hstep
          omega
        · have hstep : (g k + 1) * (d + 1) ^ k ≤ f k * (d + 1) ^ k :=
            Nat.mul_le_mul_right _ hgt
          rw [add_mul, one_mul] at hstep
          omega
      have hrem : ∑ j ∈ Finset.range k, f j * (d + 1) ^ j =
          ∑ j ∈ Finset.range k, g j * (d + 1) ^ j := by
        rw [hfk] at heq
        omega
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ih f g (fun i hi => hf i (Nat.lt_succ_of_lt hi))
          (fun i hi => hg i (Nat.lt_succ_of_lt hi)) hrem j hlt
      · exact hfk

/-- **Kronecker Injectivity (`kronecker_injective`):** On monomials of individual degree `≤ d`,
the base-`(d + 1)` Kronecker encoding `kroneckerEncode d` is strictly injective. -/
theorem kronecker_injective {n d : ℕ} {u v : Fin n →₀ ℕ}
    (hu : ∀ i : Fin n, u i ≤ d) (hv : ∀ i : Fin n, v i ≤ d)
    (heq : kroneckerEncode d u = kroneckerEncode d v) : u = v := by
  unfold kroneckerEncode monomialWeight kroneckerWeight at heq
  let f : ℕ → ℕ := fun j => if h : j < n then u ⟨j, h⟩ else 0
  let g : ℕ → ℕ := fun j => if h : j < n then v ⟨j, h⟩ else 0
  have heq' : ∑ j ∈ Finset.range n, f j * (d + 1) ^ j =
      ∑ j ∈ Finset.range n, g j * (d + 1) ^ j := by
    have h1 : ∑ i : Fin n, u i * (d + 1) ^ (i : ℕ) =
        ∑ j ∈ Finset.range n, f j * (d + 1) ^ j := by
      rw [sum_fin_eq_sum_range_dite]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]; split_ifs <;> simp
    have h2 : ∑ i : Fin n, v i * (d + 1) ^ (i : ℕ) =
        ∑ j ∈ Finset.range n, g j * (d + 1) ^ j := by
      rw [sum_fin_eq_sum_range_dite]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]; split_ifs <;> simp
    omega
  have hfg := sum_range_mul_pow_inj n f g
    (fun j hj => by simp [f, hj, hu ⟨j, hj⟩])
    (fun j hj => by simp [g, hj, hv ⟨j, hj⟩])
    heq'
  ext i
  have hi := hfg i.1 i.2
  simpa [f, g, i.2] using hi

/-- On any finite set `M` of individual-degree-`≤ d` monomials, `kroneckerWeight n d` is
all-pairs isolating. -/
theorem kroneckerWeight_isIsolating {n d : ℕ} {M : Finset (Fin n →₀ ℕ)}
    (hM : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d) :
    IsIsolatingWeight (kroneckerWeight n d) M :=
  fun u hu v hv heq => kronecker_injective (hM u hu) (hM v hv) heq

/-- **Kronecker Zero-Testing Equivalence (`kroneckerSubst_eq_zero_iff`):** For any polynomial
`P` of individual degree `≤ d`, `P = 0` iff its univariate Kronecker image `kroneckerSubst d P = 0`. -/
theorem kroneckerSubst_eq_zero_iff {F : Type*} [CommSemiring F] {n d : ℕ}
    {P : MvPolynomial (Fin n) F} (hdeg : IsIndivDegLe P d) :
    kroneckerSubst d P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    by_contra hP
    exact substWeights_ne_zero_of_isIsolatingWeight hP (kroneckerWeight_isIsolating hdeg) h0
  · rintro rfl
    exact substWeights_zero _

/-- Helper: exact geometric sum `∑_{j < n} d * (d + 1)^j + 1 = (d + 1)^n`. -/
private theorem sum_range_const_mul_pow_succ (d n : ℕ) :
    (∑ j ∈ Finset.range n, d * (d + 1) ^ j) + 1 = (d + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hring : (d + 1) ^ n * (d + 1) = (d + 1) ^ n + d * (d + 1) ^ n := by ring
      omega

/-- **Exponential Degree Blowup Witness (`kroneckerSubst_natDegree_exp_witness`):**
The single-monomial polynomial `∏ i : Fin n, X_i^d` has individual degree `d`, sparsity `1`,
and Kronecker substitution `natDegree` equal to `(d + 1)^n - 1` (exponential in `n`),
demonstrating why naive Kronecker substitution cannot directly yield polynomial-size hitting sets. -/
theorem kroneckerSubst_natDegree_exp_witness {F : Type*} [CommSemiring F] [Nontrivial F]
    (n d : ℕ) :
    let mMax : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d)
    let P : MvPolynomial (Fin n) F := MvPolynomial.monomial mMax 1
    IsIndivDegLe P d ∧ IsSparse P 1 ∧
      (kroneckerSubst d P).natDegree + 1 = (d + 1) ^ n := by
  intro mMax P
  classical
  have hmMax_apply : ∀ i : Fin n, mMax i = d := fun i => rfl
  have hsupp : P.support = {mMax} := by
    ext m
    simp [P, MvPolynomial.coeff_monomial, eq_comm]
  have hindiv : IsIndivDegLe P d := by
    intro m hm i
    rw [hsupp, Finset.mem_singleton] at hm
    subst hm
    exact le_rfl
  have hsparse : IsSparse P 1 := by
    unfold IsSparse
    rw [hsupp, Finset.card_singleton]
  have hweight : kroneckerEncode d mMax + 1 = (d + 1) ^ n := by
    unfold kroneckerEncode monomialWeight kroneckerWeight
    have hsum : ∑ i : Fin n, mMax i * (d + 1) ^ (i : ℕ) =
        ∑ j ∈ Finset.range n, d * (d + 1) ^ j := by
      rw [sum_fin_eq_sum_range_dite]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp [hj, hmMax_apply]
    rw [hsum]
    exact sum_range_const_mul_pow_succ d n
  have hdeg : (kroneckerSubst d P).natDegree = kroneckerEncode d mMax := by
    unfold kroneckerSubst
    rw [substWeights_monomial, Polynomial.natDegree_monomial]
    simp [kroneckerEncode]
  exact ⟨hindiv, hsparse, hdeg ▸ hweight⟩

end KroneckerSubstitution

/-! ## Section 3: Explicit Chebyshev Prime Bound & Kronecker-mod-`p` Isolation -/

section KroneckerModPrime

/-- Helper: `2^n ≤ (n + 1) * choose n (n / 2)` from the binomial expansion `(1 + 1)^n`. -/
private theorem two_pow_le_succ_mul_central_choose (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n := Nat.sum_range_choose n
  rw [← hsum]
  calc
    ∑ k ∈ Finset.range (n + 1), Nat.choose n k
        ≤ ∑ _k ∈ Finset.range (n + 1), Nat.choose n (n / 2) :=
      Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
    _ = (n + 1) * Nat.choose n (n / 2) := by simp

/-- Helper: pure-`ℕ` Chebyshev prime-counting inequality
`n ≤ (Nat.log 2 n + 1) * ((Nat.primesLE n).card + 1)` for every `n ≥ 1`. -/
theorem nat_le_log_mul_primesLE_succ {n : ℕ} (hn : 1 ≤ n) :
    n ≤ (Nat.log 2 n + 1) * ((Nat.primesLE n).card + 1) := by
  have hdvd : Nat.choose n (n / 2) ∣ Nat.lcmUpto n :=
    Chebyshev.choose_dvd_lcmUpto (Nat.div_le_self n 2)
  have hlcm_pos : 0 < Nat.lcmUpto n := Nat.lcmUpto_pos n
  have hchoose_le : Nat.choose n (n / 2) ≤ Nat.lcmUpto n := Nat.le_of_dvd hlcm_pos hdvd
  have hlcm_le : Nat.lcmUpto n ≤ n ^ (Nat.primesLE n).card := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    calc
      ∏ p ∈ Nat.primesLE n, p ^ Nat.log p n
          ≤ ∏ _p ∈ Nat.primesLE n, n := by
        refine Finset.prod_le_prod fun p _ => ?_
        exact Nat.pow_log_le_self p (by omega)
      _ = n ^ (Nat.primesLE n).card := by simp
  have h2pow : 2 ^ n ≤ (n + 1) * n ^ (Nat.primesLE n).card :=
    le_trans (two_pow_le_succ_mul_central_choose n)
      (Nat.mul_le_mul_left (n + 1) (le_trans hchoose_le hlcm_le))
  set b : ℕ := Nat.log 2 n + 1
  have hn_lt : n < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hn1_le : n + 1 ≤ 2 ^ b := hn_lt
  have hn_le : n ≤ 2 ^ b := le_of_lt hn_lt
  have hbound : 2 ^ n ≤ 2 ^ (b * ((Nat.primesLE n).card + 1)) := by
    calc
      2 ^ n ≤ (n + 1) * n ^ (Nat.primesLE n).card := h2pow
      _ ≤ 2 ^ b * (2 ^ b) ^ (Nat.primesLE n).card :=
        Nat.mul_le_mul hn1_le (Nat.pow_le_pow_left hn_le _)
      _ = (2 ^ b) ^ ((Nat.primesLE n).card + 1) := (pow_succ' (2 ^ b) _).symm
      _ = 2 ^ (b * ((Nat.primesLE n).card + 1)) := (pow_mul 2 b _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound

/-- Explicit `O(K log K)` prime search ceiling `8 * K * (Nat.log 2 K + 4)` guaranteeing strictly
more than `K` primes up to this ceiling. -/
def primeSearchBound (K : ℕ) : ℕ :=
  8 * K * (Nat.log 2 K + 4)

/-- Helper: `Nat.log 2 K + 4 ≤ 4 * K` for all `K ≥ 1`. -/
private theorem log_add_four_le_four_mul {K : ℕ} (hK : 1 ≤ K) :
    Nat.log 2 K + 4 ≤ 4 * K := by
  have hlog : Nat.log 2 K < K := Nat.log_lt_self 2 (by omega)
  omega

/-- **Explicit `O(K log K)` Chebyshev Prime Lower Bound (`card_primesLE_gt`):**
For every `K ≥ 1`, there are strictly more than `K` primes `≤ 8 * K * (Nat.log 2 K + 4)`. -/
theorem card_primesLE_gt {K : ℕ} (hK : 1 ≤ K) :
    K < (Nat.primesLE (primeSearchBound K)).card := by
  set L : ℕ := Nat.log 2 K + 4
  set N : ℕ := primeSearchBound K
  have hN_eq : N = 8 * K * L := rfl
  have hN_pos : 1 ≤ N := by
    have : 4 ≤ L := by omega
    nlinarith
  have hK_lt : K < 2 ^ (Nat.log 2 K + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  have hL_le : L ≤ 4 * K := log_add_four_le_four_mul hK
  have hN_lt_pow : N < 2 ^ (2 * L) := by
    have h1 : N ≤ 32 * K * K := by
      calc
        N = 8 * K * L := rfl
        _ ≤ 8 * K * (4 * K) := Nat.mul_le_mul_left _ hL_le
        _ = 32 * K * K := by ring
    have h2 : K * K < 2 ^ (2 * Nat.log 2 K + 2) := by
      calc
        K * K < 2 ^ (Nat.log 2 K + 1) * 2 ^ (Nat.log 2 K + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt hK_lt hK_lt
        _ = 2 ^ (2 * Nat.log 2 K + 2) := by rw [← pow_add]; congr 1; omega
    have h3 : 32 * (K * K) < 64 * 2 ^ (2 * Nat.log 2 K + 2) := by omega
    have h4 : 64 * 2 ^ (2 * Nat.log 2 K + 2) = 2 ^ (2 * L) := by
      have : (64 : ℕ) = 2 ^ 6 := by decide
      rw [this, ← pow_add]
      congr 1
      omega
    have h5 : 32 * K * K = 32 * (K * K) := by ring
    omega
  have hlogN_lt : Nat.log 2 N < 2 * L :=
    Nat.log_lt_of_lt_pow (by omega) hN_lt_pow
  have hlogN_le : Nat.log 2 N + 1 ≤ 2 * L := hlogN_lt
  have hcheb := nat_le_log_mul_primesLE_succ hN_pos
  by_contra hle
  push Not at hle
  have hK1 : (Nat.primesLE N).card + 1 ≤ 2 * K := by omega
  have hprod : (Nat.log 2 N + 1) * ((Nat.primesLE N).card + 1) ≤ (2 * L) * (2 * K) :=
    Nat.mul_le_mul hlogN_le hK1
  have h4KL : (2 * L) * (2 * K) = 4 * (K * L) := by ring
  have h8KL : N = 8 * (K * L) := by rw [hN_eq]; ring
  have hposKL : 0 < K * L := by
    have : 4 ≤ L := by omega
    exact Nat.mul_pos (by omega) (by omega)
  omega

/-- Helper: if every prime in a finite set `S` divides `D`, then their product divides `D`. -/
private theorem prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {D : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ D) :
    (∏ p ∈ S, p) ∣ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
      have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hp_dvd : p ∣ D := hdvd p (Finset.mem_insert_self p s)
      have hs_dvd : (∏ q ∈ s, q) ∣ D := ih hs_prime fun q hq => hdvd q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hne : p ≠ q := fun h => hp (h ▸ hq)
        exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

/-- Prime pigeonhole lemma: if a finite set of primes `S` satisfies `D < 2 ^ S.card` for `D > 0`,
then some prime `p ∈ S` does not divide `D`. -/
theorem exists_prime_not_dvd_of_lt_two_pow {S : Finset ℕ} {D : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hD_pos : 0 < D) (hD_lt : D < 2 ^ S.card) :
    ∃ p ∈ S, ¬ p ∣ D := by
  by_contra hall
  push Not at hall
  have hdvd_prod : (∏ p ∈ S, p) ∣ D := prod_primes_dvd_of_forall_dvd hS hall
  have hprod_le : ∏ p ∈ S, p ≤ D := Nat.le_of_dvd hD_pos hdvd_prod
  have h2_le : 2 ^ S.card ≤ ∏ p ∈ S, p := by
    calc
      2 ^ S.card = ∏ _p ∈ S, 2 := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => (hS p hp).two_le
  omega

/-- Modular Kronecker weight vector `i ↦ ((d + 1)^i) % p`. -/
def modKroneckerWeight (n d p : ℕ) : Fin n → ℕ :=
  fun i => (d + 1) ^ (i : ℕ) % p

/-- Every coordinate of `modKroneckerWeight n d p` is strictly less than `p` (for `p > 0`). -/
theorem modKroneckerWeight_lt {n d p : ℕ} (hp : 0 < p) (i : Fin n) :
    modKroneckerWeight n d p i < p :=
  Nat.mod_lt _ hp

/-- Helper: `Nat.ModEq` is preserved under finite sums. -/
private theorem nat_modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {p : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD p]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a t)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Congruence invariance: `monomialWeight (modKroneckerWeight n d p) m ≡ kroneckerEncode d m [MOD p]`. -/
theorem monomialWeight_modKronecker_modEq {n d p : ℕ} (m : Fin n →₀ ℕ) :
    monomialWeight (modKroneckerWeight n d p) m ≡ kroneckerEncode d m [MOD p] := by
  unfold monomialWeight kroneckerEncode modKroneckerWeight kroneckerWeight
  exact nat_modEq_sum fun i _ =>
    Nat.ModEq.mul_left (m i) (Nat.mod_modEq ((d + 1) ^ (i : ℕ)) p)

/-- Ordered pairs `(u, v)` of monomials in `M` with `kroneckerEncode d u < kroneckerEncode d v`. -/
def kroneckerOrderedPairs {n : ℕ} (d : ℕ) (M : Finset (Fin n →₀ ℕ)) :
    Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) :=
  (M ×ˢ M).filter fun uv => kroneckerEncode d uv.1 < kroneckerEncode d uv.2

/-- Product of all strictly positive pairwise Kronecker differences over `M`. -/
def kroneckerDiffProd {n : ℕ} (d : ℕ) (M : Finset (Fin n →₀ ℕ)) : ℕ :=
  ∏ uv ∈ kroneckerOrderedPairs d M, (kroneckerEncode d uv.2 - kroneckerEncode d uv.1)

/-- `kroneckerDiffProd d M` is strictly positive. -/
theorem kroneckerDiffProd_pos {n : ℕ} (d : ℕ) (M : Finset (Fin n →₀ ℕ)) :
    0 < kroneckerDiffProd d M := by
  unfold kroneckerDiffProd
  refine Finset.prod_pos fun uv huv => ?_
  rw [kroneckerOrderedPairs, Finset.mem_filter] at huv
  omega

/-- Number of ordered Kronecker pairs is at most `M.card ^ 2`. -/
theorem card_kroneckerOrderedPairs_le {n : ℕ} (d : ℕ) (M : Finset (Fin n →₀ ℕ)) :
    (kroneckerOrderedPairs d M).card ≤ M.card ^ 2 := by
  calc
    (kroneckerOrderedPairs d M).card ≤ (M ×ˢ M).card := Finset.card_filter_le _ _
    _ = M.card * M.card := Finset.card_product M M
    _ = M.card ^ 2 := (sq M.card).symm

/-- Upper bound on the pairwise Kronecker difference product:
`kroneckerDiffProd d M < 2 ^ (n * s^2 * (Nat.log 2 (d + 1) + 1) + 1)` whenever `M.card ≤ s`
and all monomials in `M` have individual degree `≤ d`. -/
theorem kroneckerDiffProd_lt_two_pow {n d s : ℕ} {M : Finset (Fin n →₀ ℕ)}
    (hcard : M.card ≤ s) (hdeg : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d) :
    kroneckerDiffProd d M < 2 ^ (n * s ^ 2 * (Nat.log 2 (d + 1) + 1) + 1) := by
  set b : ℕ := Nat.log 2 (d + 1) + 1
  have hd_le : d + 1 ≤ 2 ^ b := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d + 1))
  have hprod_le : kroneckerDiffProd d M ≤ ((d + 1) ^ n) ^ (kroneckerOrderedPairs d M).card := by
    unfold kroneckerDiffProd
    calc
      ∏ uv ∈ kroneckerOrderedPairs d M, (kroneckerEncode d uv.2 - kroneckerEncode d uv.1)
          ≤ ∏ _uv ∈ kroneckerOrderedPairs d M, (d + 1) ^ n := by
        refine Finset.prod_le_prod fun uv huv => ?_
        rw [kroneckerOrderedPairs, Finset.mem_filter, Finset.mem_product] at huv
        have hv : kroneckerEncode d uv.2 < (d + 1) ^ n :=
          kroneckerEncode_lt_pow (hdeg uv.2 huv.1.2)
        omega
      _ = ((d + 1) ^ n) ^ (kroneckerOrderedPairs d M).card := by simp
  have hpairs : (kroneckerOrderedPairs d M).card ≤ s ^ 2 :=
    le_trans (card_kroneckerOrderedPairs_le d M) (Nat.pow_le_pow_left hcard 2)
  have hstep1 : ((d + 1) ^ n) ^ (kroneckerOrderedPairs d M).card ≤ ((d + 1) ^ n) ^ (s ^ 2) :=
    Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos d)) hpairs
  have hstep2 : ((d + 1) ^ n) ^ (s ^ 2) ≤ ((2 ^ b) ^ n) ^ (s ^ 2) :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left hd_le n) (s ^ 2)
  have hstep3 : ((2 ^ b) ^ n) ^ (s ^ 2) = 2 ^ (n * s ^ 2 * b) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hlt : 2 ^ (n * s ^ 2 * b) < 2 ^ (n * s ^ 2 * b + 1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  omega

/-- If `p` does not divide `kroneckerDiffProd d M`, then `modKroneckerWeight n d p` isolates all
pairs of individual-degree-`≤ d` monomials in `M`. -/
theorem modKroneckerWeight_isIsolating_of_not_dvd {n d p : ℕ} {M : Finset (Fin n →₀ ℕ)}
    (hdeg : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d)
    (hndvd : ¬ p ∣ kroneckerDiffProd d M) :
    IsIsolatingWeight (modKroneckerWeight n d p) M := by
  intro u hu v hv heq
  by_contra huv
  have hkne : kroneckerEncode d u ≠ kroneckerEncode d v :=
    fun h => huv (kronecker_injective (hdeg u hu) (hdeg v hv) h)
  have hmod : kroneckerEncode d u ≡ kroneckerEncode d v [MOD p] :=
    (monomialWeight_modKronecker_modEq u).symm.trans
      (heq ▸ monomialWeight_modKronecker_modEq v)
  rcases Nat.lt_or_gt_of_ne hkne with hlt | hgt
  · have hpair : (u, v) ∈ kroneckerOrderedPairs d M := by
      simp [kroneckerOrderedPairs, hu, hv, hlt]
    have hdvd_diff : p ∣ kroneckerEncode d v - kroneckerEncode d u :=
      (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
    have hdvd_prod : (kroneckerEncode d v - kroneckerEncode d u) ∣ kroneckerDiffProd d M :=
      Finset.dvd_prod_of_mem
        (f := fun uv : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
          kroneckerEncode d uv.2 - kroneckerEncode d uv.1) hpair
    exact hndvd (dvd_trans hdvd_diff hdvd_prod)
  · have hpair : (v, u) ∈ kroneckerOrderedPairs d M := by
      simp [kroneckerOrderedPairs, hu, hv, hgt]
    have hdvd_diff : p ∣ kroneckerEncode d u - kroneckerEncode d v :=
      (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmod.symm
    have hdvd_prod : (kroneckerEncode d u - kroneckerEncode d v) ∣ kroneckerDiffProd d M :=
      Finset.dvd_prod_of_mem
        (f := fun uv : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
          kroneckerEncode d uv.2 - kroneckerEncode d uv.1) hpair
    exact hndvd (dvd_trans hdvd_diff hdvd_prod)

/-- Explicit prime-count threshold `n * s^2 * (Nat.log 2 (d + 1) + 1) + 1` for Kronecker-mod-`p`
all-pairs isolation. -/
def ks01KroneckerPrimeCount (n d s : ℕ) : ℕ :=
  n * s ^ 2 * (Nat.log 2 (d + 1) + 1) + 1

/-- Explicit polynomial upper bound `primeSearchBound (ks01KroneckerPrimeCount n d s)` on the
isolating prime for Kronecker-mod-`p` separation. -/
def ks01KroneckerPrimeBound (n d s : ℕ) : ℕ :=
  primeSearchBound (ks01KroneckerPrimeCount n d s)

/-- **Klivans–Spielman Modular Kronecker Isolation Lemma (`ks01_prime_mod_isolation`):**
For any set `M` of at most `s` distinct `n`-variate monomials of individual degree `≤ d`, there
exists a prime `p ≤ ks01KroneckerPrimeBound n d s = O(n s^2 log(d + 2) log(n s log(d + 2)))` such
that `modKroneckerWeight n d p` strictly separates every pair of monomials in `M`, with all weights
`< p` (hence univariate degree `≤ n * d * p = poly(n, d, s)`). -/
theorem ks01_prime_mod_isolation {n d s : ℕ} {M : Finset (Fin n →₀ ℕ)}
    (hcard : M.card ≤ s) (hdeg : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d) :
    ∃ p ∈ Nat.primesLE (ks01KroneckerPrimeBound n d s),
      p.Prime ∧ p ≤ ks01KroneckerPrimeBound n d s ∧
      IsIsolatingWeight (modKroneckerWeight n d p) M := by
  set K : ℕ := ks01KroneckerPrimeCount n d s
  set P : ℕ := ks01KroneckerPrimeBound n d s
  have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hcard_gt : K < (Nat.primesLE P).card := card_primesLE_gt hK_pos
  have hD_lt : kroneckerDiffProd d M < 2 ^ (Nat.primesLE P).card :=
    lt_trans (kroneckerDiffProd_lt_two_pow hcard hdeg)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hcard_gt)
  obtain ⟨p, hp_mem, hndvd⟩ := exists_prime_not_dvd_of_lt_two_pow
    (fun q hq => Nat.prime_of_mem_primesLE hq)
    (kroneckerDiffProd_pos d M) hD_lt
  exact ⟨p, hp_mem, Nat.prime_of_mem_primesLE hp_mem, Nat.le_of_mem_primesLE hp_mem,
    modKroneckerWeight_isIsolating_of_not_dvd hdeg hndvd⟩

end KroneckerModPrime

/-! ## Section 4: Klivans–Spielman Geometric `(1, k, k^2, ...) mod p` Isolating Family -/

section GeometricIsolation

/-- Computable Bertrand prime selector returning the least prime `p > m` (always satisfying
`m < ksPrimeAbove m ≤ 2 * max m 1`). -/
def ksPrimeAbove (m : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (max m 1) (by omega))

/-- `ksPrimeAbove m` is always prime. -/
theorem ksPrimeAbove_prime (m : ℕ) : (ksPrimeAbove m).Prime :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (max m 1) (by omega))).1

/-- `ksPrimeAbove m` is strictly greater than `m`. -/
theorem lt_ksPrimeAbove (m : ℕ) : m < ksPrimeAbove m :=
  lt_of_le_of_lt (le_max_left m 1)
    (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (max m 1) (by omega))).2.1

/-- `ksPrimeAbove m` is at least `2`. -/
theorem two_le_ksPrimeAbove (m : ℕ) : 2 ≤ ksPrimeAbove m :=
  (ksPrimeAbove_prime m).two_le

/-- Bertrand upper bound: `ksPrimeAbove m ≤ 2 * max m 1`. -/
theorem ksPrimeAbove_le (m : ℕ) : ksPrimeAbove m ≤ 2 * max m 1 :=
  (Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (max m 1) (by omega))).2.2

/-- Convenient linear Bertrand upper bound: `ksPrimeAbove m ≤ 2 * m + 2`. -/
theorem ksPrimeAbove_le_two_mul_add_two (m : ℕ) : ksPrimeAbove m ≤ 2 * m + 2 := by
  have h := ksPrimeAbove_le m
  omega

/-- Klivans–Spielman geometric weight vector `i ↦ (k^i) % p`. -/
def geomWeight (n k p : ℕ) : Fin n → ℕ :=
  fun i => k ^ (i : ℕ) % p

/-- Every coordinate of `geomWeight n k p` is strictly less than `p` (for `p > 0`). -/
theorem geomWeight_lt {n k p : ℕ} (hp : 0 < p) (i : Fin n) :
    geomWeight n k p i < p :=
  Nat.mod_lt _ hp

/-- Every coordinate of `geomWeight n k p` is at most `p - 1`. -/
theorem geomWeight_le_pred {n k p : ℕ} (hp : 0 < p) (i : Fin n) :
    geomWeight n k p i ≤ p - 1 :=
  Nat.le_pred_of_lt (geomWeight_lt hp i)

/-- Univariate difference polynomial `Q_{u, v}(Y) = ∑ i : Fin n, ((u i : ZMod p) - (v i : ZMod p)) * Y^i`
associated to two exponent vectors `u, v : Fin n →₀ ℕ` over the prime field `ZMod p`. -/
noncomputable def geomDiffPoly {n : ℕ} (p : ℕ) (u v : Fin n →₀ ℕ) : Polynomial (ZMod p) :=
  ∑ i : Fin n, Polynomial.monomial (i : ℕ) ((u i : ZMod p) - (v i : ZMod p))

/-- The `j`-th coefficient of `geomDiffPoly p u v` is `(u ⟨j, hj⟩ - v ⟨j, hj⟩ : ZMod p)` for
`j < n` and `0` otherwise. -/
theorem coeff_geomDiffPoly {n : ℕ} (p : ℕ) (u v : Fin n →₀ ℕ) (j : ℕ) :
    (geomDiffPoly p u v).coeff j =
      if h : j < n then (u ⟨j, h⟩ : ZMod p) - (v ⟨j, h⟩ : ZMod p) else 0 := by
  unfold geomDiffPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hne
      have hval : (i : ℕ) ≠ j := fun heq => hne (Fin.ext heq)
      simp [hval]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro i _
    have hval : (i : ℕ) ≠ j := fun heq => h (heq ▸ i.2)
    simp [hval]

/-- Degree bound: `(geomDiffPoly p u v).natDegree ≤ n - 1`. -/
theorem natDegree_geomDiffPoly_le {n : ℕ} (p : ℕ) (u v : Fin n →₀ ℕ) :
    (geomDiffPoly p u v).natDegree ≤ n - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coeff_geomDiffPoly]
  have hnot : ¬ j < n := by omega
  simp [hnot]

/-- Evaluation formula: `(geomDiffPoly p u v).eval (k : ZMod p)` equals the modular difference of
the geometric monomial weights of `u` and `v`. -/
theorem eval_geomDiffPoly {n : ℕ} (p k : ℕ) (u v : Fin n →₀ ℕ) :
    (geomDiffPoly p u v).eval (k : ZMod p) =
      (monomialWeight (geomWeight n k p) u : ZMod p) -
      (monomialWeight (geomWeight n k p) v : ZMod p) := by
  unfold geomDiffPoly monomialWeight geomWeight
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmod : ((k ^ (i : ℕ) % p : ℕ) : ZMod p) = (k : ZMod p) ^ (i : ℕ) := by
    rw [ZMod.natCast_mod, Nat.cast_pow]
  rw [hmod]
  ring

/-- Non-vanishing of `geomDiffPoly p u v`: if `u ≠ v` both have individual degree `≤ d < p`,
then `geomDiffPoly p u v ≠ 0` in `(ZMod p)[Y]`. -/
theorem geomDiffPoly_ne_zero {n d p : ℕ} {u v : Fin n →₀ ℕ}
    (hp : d < p) (hu : ∀ i : Fin n, u i ≤ d) (hv : ∀ i : Fin n, v i ≤ d) (huv : u ≠ v) :
    geomDiffPoly p u v ≠ 0 := by
  have hex : ∃ i : Fin n, u i ≠ v i := by
    by_contra hall
    push Not at hall
    exact huv (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  intro h0
  have hcoeff : (geomDiffPoly p u v).coeff (i : ℕ) = 0 := by
    rw [h0, Polynomial.coeff_zero]
  rw [coeff_geomDiffPoly] at hcoeff
  simp only [i.2, ↓reduceDIte, sub_eq_zero] at hcoeff
  have heq_mod : u i % p = v i % p := by
    have hval := congrArg ZMod.val hcoeff
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (hu i) hp),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (hv i) hp)] at heq_mod
  exact hi heq_mod

/-- Collision-to-root bridge: if `geomWeight n k p` collides `u` and `v`, then `(k : ZMod p)` is
a root of `geomDiffPoly p u v`. -/
theorem eval_geomDiffPoly_eq_zero_of_weight_eq {n p k : ℕ} {u v : Fin n →₀ ℕ}
    (heq : monomialWeight (geomWeight n k p) u = monomialWeight (geomWeight n k p) v) :
    (geomDiffPoly p u v).eval (k : ZMod p) = 0 := by
  rw [eval_geomDiffPoly, heq, sub_self]

/-- Helper: `ZMod p` is an integral domain whenever `p` is prime. -/
private theorem zmod_isDomain_of_prime {p : ℕ} (hp : p.Prime) : IsDomain (ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Nontrivial (ZMod p) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv
    omega
  have : NoZeroDivisors (ZMod p) := ⟨fun {a b} hab => by
    have hv : (a * b).val = 0 := by rw [hab, ZMod.val_zero]
    rw [ZMod.val_mul] at hv
    have hdvd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hv
    rcases hp.dvd_mul.mp hdvd with ha | hb
    · exact Or.inl ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt ha (ZMod.val_lt a)))
    · exact Or.inr ((ZMod.val_eq_zero b).mp (Nat.eq_zero_of_dvd_of_lt hb (ZMod.val_lt b)))⟩
  exact NoZeroDivisors.to_isDomain (ZMod p)

/-- Cardinality of the set of bad parameters `k ∈ Finset.range B` (with `B ≤ p`) where `geomWeight n k p`
collides two distinct individual-degree-`≤ d` monomials `u ≠ v` is at most `n - 1`. -/
theorem card_bad_geom_pair_le {n d p B : ℕ} {u v : Fin n →₀ ℕ}
    (hp_prime : p.Prime) (hp_gt : d < p) (hBp : B ≤ p)
    (hu : ∀ i : Fin n, u i ≤ d) (hv : ∀ i : Fin n, v i ≤ d) (huv : u ≠ v) :
    ((Finset.range B).filter fun k =>
        monomialWeight (geomWeight n k p) u = monomialWeight (geomWeight n k p) v).card ≤
      n - 1 := by
  have : IsDomain (ZMod p) := zmod_isDomain_of_prime hp_prime
  let Q := geomDiffPoly p u v
  have hQ_ne : Q ≠ 0 := geomDiffPoly_ne_zero hp_gt hu hv huv
  let bad := (Finset.range B).filter fun k =>
    monomialWeight (geomWeight n k p) u = monomialWeight (geomWeight n k p) v
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p)) (bad : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt : a < p := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hBp
    have hb_lt : b < p := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hBp
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hval
    exact hval
  have hsub : bad.image (fun k : ℕ => (k : ZMod p)) ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    exact eval_geomDiffPoly_eq_zero_of_weight_eq (Finset.mem_filter.mp hk).2
  calc
    bad.card = (bad.image (fun k : ℕ => (k : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ n - 1 := natDegree_geomDiffPoly_le p u v

/-- Counting bad parameters `k < B` (with `B ≤ p`) that fail to isolate a fixed monomial `u ∈ M`:
at most `(n - 1) * (M.card - 1)` bad values exist. -/
theorem card_bad_geom_single_le {n d p B : ℕ} {M : Finset (Fin n →₀ ℕ)} {u : Fin n →₀ ℕ}
    (hp_prime : p.Prime) (hp_gt : d < p) (hBp : B ≤ p)
    (hu_mem : u ∈ M) (hdeg : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d) :
    ((Finset.range B).filter fun k =>
        ∃ v ∈ M, v ≠ u ∧ monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) u).card ≤
      (n - 1) * (M.card - 1) := by
  classical
  let bad := (Finset.range B).filter fun k =>
    ∃ v ∈ M, v ≠ u ∧ monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) u
  have hsub : bad ⊆ (M.erase u).biUnion (fun v =>
      (Finset.range B).filter fun k =>
        monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) u) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkB, v, hvM, hvu, heq⟩ := hk
    rw [Finset.mem_biUnion]
    exact ⟨v, Finset.mem_erase.mpr ⟨hvu, hvM⟩, Finset.mem_filter.mpr ⟨hkB, heq⟩⟩
  calc
    bad.card ≤ ((M.erase u).biUnion (fun v =>
        (Finset.range B).filter fun k =>
          monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) u)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ M.erase u,
        ((Finset.range B).filter fun k =>
          monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) u).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ M.erase u, (n - 1) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hv_mem : v ∈ M := Finset.mem_of_mem_erase hv
      have hvu : v ≠ u := Finset.ne_of_mem_erase hv
      exact card_bad_geom_pair_le hp_prime hp_gt hBp (hdeg v hv_mem) (hdeg u hu_mem) hvu
    _ = (M.erase u).card * (n - 1) := by simp
    _ = (n - 1) * (M.card - 1) := by rw [Finset.card_erase_of_mem hu_mem, Nat.mul_comm]

/-- **Klivans–Spielman Geometric Single-Monomial Isolation (`ks01_geom_single_isolation`):**
For any nonempty set `M` of at most `s` distinct monomials of individual degree `≤ d` and any prime
`p > max d ((n - 1) * (s - 1))`, there exists `k ≤ (n - 1) * (s - 1)` such that
`geomWeight n k p` isolates a monomial in `M` (only `(n - 1) * (s - 1) + 1 = O(n s)` candidates!). -/
theorem ks01_geom_single_isolation {n d s p : ℕ} {M : Finset (Fin n →₀ ℕ)}
    (hp_prime : p.Prime) (hp_d : d < p) (hp_ns : (n - 1) * (s - 1) < p)
    (hne : M.Nonempty) (hcard : M.card ≤ s) (hdeg : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d) :
    ∃ k < (n - 1) * (s - 1) + 1, HasIsolatedMonomial (geomWeight n k p) M := by
  classical
  obtain ⟨u, hu⟩ := hne
  set B : ℕ := (n - 1) * (s - 1) + 1
  have hBp : B ≤ p := hp_ns
  let bad := (Finset.range B).filter fun k =>
    ∃ v ∈ M, v ≠ u ∧ monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) u
  have hbad_le : bad.card ≤ (n - 1) * (M.card - 1) :=
    card_bad_geom_single_le hp_prime hp_d hBp hu hdeg
  have hbad_lt : bad.card < (Finset.range B).card := by
    rw [Finset.card_range]
    have hmono : (n - 1) * (M.card - 1) ≤ (n - 1) * (s - 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hcard 1)
    omega
  have hne_sdiff : (Finset.range B \ bad).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub => absurd (Finset.card_le_card hsub) (not_le.mpr hbad_lt)
  obtain ⟨k, hk⟩ := hne_sdiff
  rw [Finset.mem_sdiff] at hk
  refine ⟨k, Finset.mem_range.mp hk.1, u, hu, fun v hv hvu heq => ?_⟩
  exact hk.2 (Finset.mem_filter.mpr ⟨hk.1, v, hv, hvu, heq⟩)

/-- **Klivans–Spielman Geometric All-Pairs Isolation (`ks01_geom_all_pairs_isolation`):**
For any set `M` of at most `s` distinct monomials of individual degree `≤ d` and any prime
`p > max d ((n - 1) * s^2)`, there exists `k ≤ (n - 1) * s^2` such that `geomWeight n k p`
strictly separates EVERY pair of distinct monomials in `M` (`IsIsolatingWeight`). -/
theorem ks01_geom_all_pairs_isolation {n d s p : ℕ} {M : Finset (Fin n →₀ ℕ)}
    (hp_prime : p.Prime) (hp_d : d < p) (hp_ns2 : (n - 1) * s ^ 2 < p)
    (hcard : M.card ≤ s) (hdeg : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d) :
    ∃ k < (n - 1) * s ^ 2 + 1, IsIsolatingWeight (geomWeight n k p) M := by
  classical
  set B : ℕ := (n - 1) * s ^ 2 + 1
  have hBp : B ≤ p := hp_ns2
  let bad := (Finset.range B).filter fun k =>
    ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧
      monomialWeight (geomWeight n k p) u = monomialWeight (geomWeight n k p) v
  have hsub : bad ⊆ (M.offDiag).biUnion (fun uv =>
      (Finset.range B).filter fun k =>
        monomialWeight (geomWeight n k p) uv.1 = monomialWeight (geomWeight n k p) uv.2) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkB, u, hu, v, hv, huv, heq⟩ := hk
    rw [Finset.mem_biUnion]
    exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, Finset.mem_filter.mpr ⟨hkB, heq⟩⟩
  have hbad_le : bad.card ≤ (n - 1) * s ^ 2 := by
    calc
      bad.card ≤ ((M.offDiag).biUnion (fun uv =>
          (Finset.range B).filter fun k =>
            monomialWeight (geomWeight n k p) uv.1 = monomialWeight (geomWeight n k p) uv.2)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ uv ∈ M.offDiag,
          ((Finset.range B).filter fun k =>
            monomialWeight (geomWeight n k p) uv.1 = monomialWeight (geomWeight n k p) uv.2).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _uv ∈ M.offDiag, (n - 1) := by
        refine Finset.sum_le_sum fun uv huv => ?_
        rw [Finset.mem_offDiag] at huv
        exact card_bad_geom_pair_le hp_prime hp_d hBp (hdeg uv.1 huv.1) (hdeg uv.2 huv.2.1) huv.2.2
      _ = M.offDiag.card * (n - 1) := by simp
      _ ≤ (M.card * M.card) * (n - 1) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _
      _ ≤ s ^ 2 * (n - 1) := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hcard hcard)
      _ = (n - 1) * s ^ 2 := Nat.mul_comm _ _
  have hbad_lt : bad.card < (Finset.range B).card := by
    rw [Finset.card_range]
    omega
  have hne_sdiff : (Finset.range B \ bad).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub' => absurd (Finset.card_le_card hsub') (not_le.mpr hbad_lt)
  obtain ⟨k, hk⟩ := hne_sdiff
  rw [Finset.mem_sdiff] at hk
  refine ⟨k, Finset.mem_range.mp hk.1, fun u hu v hv heq => ?_⟩
  by_contra huv
  exact hk.2 (Finset.mem_filter.mpr ⟨hk.1, u, hu, v, hv, huv, heq⟩)

/-- **Simultaneous Multi-Set Geometric Isolation (`ks01_geom_simultaneous_isolation`):**
Given `r` nonempty sets `M : Fin r → Finset (Fin n →₀ ℕ)` each of size `≤ s` and individual degree
`≤ d`, and any prime `p > max d (r * (n - 1) * (s - 1))`, there exists `k ≤ r * (n - 1) * (s - 1)`
such that the SINGLE weight vector `geomWeight n k p` simultaneously isolates at least one monomial
in EVERY `M j` (`∀ j : Fin r, HasIsolatedMonomial (geomWeight n k p) (M j)`). This is the core
engine behind Klivans–Spielman's deterministic `ΠΣΠ` product-of-sparse hitting set. -/
theorem ks01_geom_simultaneous_isolation {n d s r p : ℕ}
    {M : Fin r → Finset (Fin n →₀ ℕ)}
    (hp_prime : p.Prime) (hp_d : d < p) (hp_rns : r * ((n - 1) * (s - 1)) < p)
    (hne : ∀ j : Fin r, (M j).Nonempty)
    (hcard : ∀ j : Fin r, (M j).card ≤ s)
    (hdeg : ∀ j : Fin r, ∀ m ∈ M j, ∀ i : Fin n, m i ≤ d) :
    ∃ k < r * ((n - 1) * (s - 1)) + 1,
      ∀ j : Fin r, HasIsolatedMonomial (geomWeight n k p) (M j) := by
  classical
  let u : Fin r → (Fin n →₀ ℕ) := fun j => (hne j).choose
  have hu_mem : ∀ j : Fin r, u j ∈ M j := fun j => (hne j).choose_spec
  set B : ℕ := r * ((n - 1) * (s - 1)) + 1
  have hBp : B ≤ p := hp_rns
  let badAt : Fin r → Finset ℕ := fun j =>
    (Finset.range B).filter fun k =>
      ∃ v ∈ M j, v ≠ u j ∧
        monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) (u j)
  let bad := (Finset.univ : Finset (Fin r)).biUnion badAt
  have hbad_le : bad.card ≤ r * ((n - 1) * (s - 1)) := by
    calc
      bad.card ≤ ∑ j : Fin r, (badAt j).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin r, (n - 1) * ((M j).card - 1) :=
        Finset.sum_le_sum fun j _ =>
          card_bad_geom_single_le hp_prime hp_d hBp (hu_mem j) (hdeg j)
      _ ≤ ∑ _j : Fin r, (n - 1) * (s - 1) :=
        Finset.sum_le_sum fun j _ =>
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hcard j) 1)
      _ = r * ((n - 1) * (s - 1)) := by simp
  have hbad_lt : bad.card < (Finset.range B).card := by
    rw [Finset.card_range]
    omega
  have hne_sdiff : (Finset.range B \ bad).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub => absurd (Finset.card_le_card hsub) (not_le.mpr hbad_lt)
  obtain ⟨k, hk⟩ := hne_sdiff
  rw [Finset.mem_sdiff] at hk
  refine ⟨k, Finset.mem_range.mp hk.1, fun j => ⟨u j, hu_mem j, fun v hv hvu heq => ?_⟩⟩
  apply hk.2
  rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hk.1, v, hv, hvu, heq⟩⟩

/-- Canonical Klivans–Spielman prime for single-monomial geometric isolation of `s`-sparse
degree-`≤ d` polynomials in `n` variables. -/
def ks01GeomPrime (n d s : ℕ) : ℕ :=
  ksPrimeAbove (max d ((n - 1) * (s - 1)))

/-- `ks01GeomPrime n d s` is prime. -/
theorem ks01GeomPrime_prime (n d s : ℕ) : (ks01GeomPrime n d s).Prime :=
  ksPrimeAbove_prime _

/-- `d < ks01GeomPrime n d s`. -/
theorem lt_ks01GeomPrime_of_deg (n d s : ℕ) : d < ks01GeomPrime n d s :=
  lt_of_le_of_lt (le_max_left _ _) (lt_ksPrimeAbove _)

/-- `(n - 1) * (s - 1) < ks01GeomPrime n d s`. -/
theorem lt_ks01GeomPrime_of_ns (n d s : ℕ) : (n - 1) * (s - 1) < ks01GeomPrime n d s :=
  lt_of_le_of_lt (le_max_right _ _) (lt_ksPrimeAbove _)

/-- Linear-in-`max(d, n s)` upper bound on `ks01GeomPrime n d s`. -/
theorem ks01GeomPrime_le (n d s : ℕ) :
    ks01GeomPrime n d s ≤ 2 * max d ((n - 1) * (s - 1)) + 2 :=
  ksPrimeAbove_le_two_mul_add_two _

/-- Canonical single-monomial geometric isolation corollary with the explicit computable prime
`ks01GeomPrime n d s`: at most `(n - 1) * (s - 1) + 1` candidate weight vectors suffice. -/
theorem ks01_geom_isolation_explicit {n d s : ℕ} {M : Finset (Fin n →₀ ℕ)}
    (hne : M.Nonempty) (hcard : M.card ≤ s) (hdeg : ∀ m ∈ M, ∀ i : Fin n, m i ≤ d) :
    ∃ k < (n - 1) * (s - 1) + 1,
      HasIsolatedMonomial (geomWeight n k (ks01GeomPrime n d s)) M :=
  ks01_geom_single_isolation (ks01GeomPrime_prime n d s)
    (lt_ks01GeomPrime_of_deg n d s) (lt_ks01GeomPrime_of_ns n d s) hne hcard hdeg

end GeometricIsolation

end PNP.KS01IsolatingWeightCore
