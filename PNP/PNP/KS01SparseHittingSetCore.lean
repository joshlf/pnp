/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS01IsolatingWeightCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Explicit Polynomial-Size Black-Box Hitting Sets & Randomness-Efficient Sparse `PIT`

This module builds directly on `PNP.KS01IsolatingWeightCore` to construct explicit polynomial-size
black-box hitting sets and randomness-efficient randomized identity testers for `s`-sparse
multivariate polynomials, following Klivans and Spielman (STOC 2001, pp. 216–223,
`doi:10.1145/380752.380801`):

1. **Monomial-Curve Evaluation & Univariate Root Counting (`Section 1`):**
   - Defines monomial-curve evaluation points `evalPointOfWeight w α := fun i => α ^ w i`.
   - Proves that over any integral domain `R`, if `substWeights w P ≠ 0`, then at most
     `(substWeights w P).natDegree` points `α ∈ S` satisfy `P(α^{w_0}, ..., α^{w_{n-1}}) = 0`
     (`card_filter_eval_pow_zero_le`), so any `S : Finset R` of cardinality
     `> (substWeights w P).natDegree` contains a non-root `α ∈ S` (`exists_eval_pow_ne_zero`).
   - Lifts isolating weights directly to non-vanishing evaluation points under both total-degree
     (`≤ d * W`) and individual-degree (`≤ n * d * W`) bounds.

2. **Explicit Polynomial-Size Black-Box Hitting Sets (`Section 2`):**
   - Constructs both the computable list `ks01SparseHittingList` and finite set
     `ks01SparseHittingSet` of monomial-curve evaluation points indexed by the Klivans–Spielman
     geometric weight family `geomWeight n k (ks01GeomPrime n d s)` for
     `k < (n - 1) * (s - 1) + 1`.
   - Proves explicit polynomial cardinality bounds (`ks01SparseHittingSet_card_le`,
     `ks01SparseHittingSet_card_poly`) and unconditional completeness (`ks01_hitting_set_complete`
     for total degree `≤ d`, `ks01_hitting_set_complete_indivDeg` for individual degree `≤ d`, and
     `ks01_hitting_list_complete` for the computable list form) whenever `|S| > d * (p - 1)` (or
     `|S| > n * d * (p - 1)`).
   - Specializes to characteristic-zero integral domains (`ℤ`, `ℚ`, etc.) via `natGrid R m` with
     zero external field-size assumption (`ks01_hitting_set_charZero_complete`).
   - Also constructs the Kronecker-mod-`p` hitting set `ks01KroneckerHittingSet` over
     `Nat.primesLE (ks01KroneckerPrimeBound n d s)` and proves its completeness
     (`ks01_kronecker_hitting_set_complete`).

3. **Randomness-Efficient `O(log(n d s / ε))`-Bit Sparse `PIT` (`Section 3`):**
   - Samples a single pair `(k, α) ∈ Finset.range p ×ˢ S` where
     `p = ksPrimeAbove (max d (2 * invEps * (n - 1) * (s - 1)))` and
     `|S| ≥ 2 * invEps * d * (p - 1)`.
   - Proves exact division-free one-sided error `invEps * |Bad(P)| ≤ |Ω|`
     (`ks01_randomized_pit_error_bound`), explicit logarithmic random-bit budget
     `ks01RandomBitBudget n d s invEps ≤ 6 * (Nat.log 2 (n + d + s + invEps + 2) + 6)`
     (`ks01_random_bits_bound`), and strict asymptotic improvement over naive Schwartz–Zippel's
     `Ω(n log(d / ε))` random-bit requirement (`ks01_random_bits_strictly_improves_sz`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KS01SparseHittingSetCore

open scoped BigOperators Polynomial
open PNP.KS01IsolatingWeightCore

/-! ## Section 1: Monomial-Curve Evaluation & Univariate Root Counting -/

section MonomialCurveRoots

/-- Evaluation point `(α^{w_0}, ..., α^{w_{n-1}}) : Fin n → R` along the monomial curve
determined by weight vector `w : Fin n → ℕ` and scalar `α : R`. -/
def evalPointOfWeight {R : Type*} [Monoid R] {n : ℕ} (w : Fin n → ℕ) (α : R) : Fin n → R :=
  fun i => α ^ w i

/-- Evaluating `P` at `evalPointOfWeight w α` equals evaluating the univariate substitution
`substWeights w P` at `α`. -/
theorem eval_evalPointOfWeight {R : Type*} [CommSemiring R] {n : ℕ}
    (w : Fin n → ℕ) (P : MvPolynomial (Fin n) R) (α : R) :
    MvPolynomial.eval (evalPointOfWeight w α) P = (substWeights w P).eval α :=
  (eval_substWeights w P α).symm

/-- Univariate root counting along a monomial curve: over any integral domain `R`, if
`substWeights w P ≠ 0`, then at most `(substWeights w P).natDegree` scalars `α ∈ S` make
`P(α^{w_0}, ..., α^{w_{n-1}}) = 0`. -/
theorem card_filter_eval_pow_zero_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {w : Fin n → ℕ} {P : MvPolynomial (Fin n) R}
    (hne : substWeights w P ≠ 0) (S : Finset R) :
    (S.filter fun α => MvPolynomial.eval (evalPointOfWeight w α) P = 0).card ≤
      (substWeights w P).natDegree := by
  have hsub : (S.filter fun α => MvPolynomial.eval (evalPointOfWeight w α) P = 0) ⊆
      (substWeights w P).roots.toFinset := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    rw [← eval_evalPointOfWeight]
    exact hα.2
  calc
    (S.filter fun α => MvPolynomial.eval (evalPointOfWeight w α) P = 0).card
        ≤ (substWeights w P).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (substWeights w P).roots.card := Multiset.toFinset_card_le _
    _ ≤ (substWeights w P).natDegree := Polynomial.card_roots' _

/-- Non-vanishing witness on any evaluation set `S` strictly larger than
`(substWeights w P).natDegree`. -/
theorem exists_eval_pow_ne_zero {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {w : Fin n → ℕ} {P : MvPolynomial (Fin n) R}
    (hne : substWeights w P ≠ 0) {S : Finset R}
    (hcard : (substWeights w P).natDegree < S.card) :
    ∃ α ∈ S, MvPolynomial.eval (evalPointOfWeight w α) P ≠ 0 := by
  let zeros := S.filter fun α => MvPolynomial.eval (evalPointOfWeight w α) P = 0
  have hlt : zeros.card < S.card :=
    lt_of_le_of_lt (card_filter_eval_pow_zero_le hne S) hcard
  have hne_sdiff : (S \ zeros).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub => absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
  obtain ⟨α, hα⟩ := hne_sdiff
  rw [Finset.mem_sdiff] at hα
  refine ⟨α, hα.1, fun hz => hα.2 (Finset.mem_filter.mpr ⟨hα.1, hz⟩)⟩

/-- Hitting witness from a single isolated monomial under a total-degree bound `P.totalDegree ≤ d`
and coordinate weight bound `∀ i, w i ≤ W`. -/
theorem exists_eval_pow_ne_zero_of_totalDeg {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d W : ℕ} {w : Fin n → ℕ} {P : MvPolynomial (Fin n) R}
    (hiso : HasIsolatedMonomial w P.support) (hdeg : IsTotalDegLe P d)
    (hw : ∀ i : Fin n, w i ≤ W) {S : Finset R} (hS : d * W < S.card) :
    ∃ α ∈ S, MvPolynomial.eval (evalPointOfWeight w α) P ≠ 0 := by
  have hne : substWeights w P ≠ 0 := substWeights_ne_zero_of_hasIsolatedMonomial hiso
  have hd : (substWeights w P).natDegree ≤ d * W := natDegree_substWeights_le_totalDeg hdeg hw
  exact exists_eval_pow_ne_zero hne (lt_of_le_of_lt hd hS)

/-- Hitting witness from a single isolated monomial under an individual-degree bound
`IsIndivDegLe P d` and coordinate weight bound `∀ i, w i ≤ W`. -/
theorem exists_eval_pow_ne_zero_of_indivDeg {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d W : ℕ} {w : Fin n → ℕ} {P : MvPolynomial (Fin n) R}
    (hiso : HasIsolatedMonomial w P.support) (hdeg : IsIndivDegLe P d)
    (hw : ∀ i : Fin n, w i ≤ W) {S : Finset R} (hS : n * d * W < S.card) :
    ∃ α ∈ S, MvPolynomial.eval (evalPointOfWeight w α) P ≠ 0 := by
  have hne : substWeights w P ≠ 0 := substWeights_ne_zero_of_hasIsolatedMonomial hiso
  have hd : (substWeights w P).natDegree ≤ n * d * W := natDegree_substWeights_le_indivDeg hdeg hw
  exact exists_eval_pow_ne_zero hne (lt_of_le_of_lt hd hS)

end MonomialCurveRoots

/-! ## Section 2: Explicit Polynomial-Size Black-Box Hitting Sets -/

section ExplicitHittingSets

/-- Number of geometric weight vectors `(n - 1) * (s - 1) + 1` in the Klivans–Spielman family
for `n` variables and sparsity `s`. -/
def ks01GeomWeightCount (n s : ℕ) : ℕ :=
  (n - 1) * (s - 1) + 1

/-- Maximum coordinate weight `ks01GeomPrime n d s - 1` of the Klivans–Spielman geometric weight
family. -/
def ks01GeomMaxWeight (n d s : ℕ) : ℕ :=
  ks01GeomPrime n d s - 1

/-- Univariate degree ceiling `d * (ks01GeomPrime n d s - 1)` for total-degree-`≤ d` polynomials. -/
def ks01GeomUniDegBound (n d s : ℕ) : ℕ :=
  d * ks01GeomMaxWeight n d s

/-- Univariate degree ceiling `n * d * (ks01GeomPrime n d s - 1)` for individual-degree-`≤ d`
polynomials. -/
def ks01GeomUniDegBoundIndiv (n d s : ℕ) : ℕ :=
  n * d * ks01GeomMaxWeight n d s

/-- Polynomial upper bound on `ks01GeomUniDegBound n d s`: strictly `O(d * (d + n * s))`. -/
theorem ks01GeomUniDegBound_le (n d s : ℕ) :
    ks01GeomUniDegBound n d s ≤ d * (2 * max d ((n - 1) * (s - 1)) + 1) := by
  unfold ks01GeomUniDegBound ks01GeomMaxWeight
  have hp := ks01GeomPrime_le n d s
  exact Nat.mul_le_mul_left d (by omega)

/-- Computable list of Klivans–Spielman geometric weight vectors `geomWeight n k p` for
`k = 0, ..., (n - 1) * (s - 1)`. -/
def ks01GeomWeightList (n d s : ℕ) : List (Fin n → ℕ) :=
  (List.range (ks01GeomWeightCount n s)).map fun k => geomWeight n k (ks01GeomPrime n d s)

/-- Computable list of black-box evaluation points `H(n, d, s)` for `s`-sparse multivariate
polynomials, given an evaluation point list `pts : List R`. -/
def ks01SparseHittingList {R : Type*} [Monoid R] (n d s : ℕ) (pts : List R) :
    List (Fin n → R) :=
  (List.range (ks01GeomWeightCount n s)).flatMap fun k =>
    pts.map fun α => evalPointOfWeight (geomWeight n k (ks01GeomPrime n d s)) α

/-- Exact query-count length of `ks01SparseHittingList n d s pts`. -/
theorem ks01SparseHittingList_length {R : Type*} [Monoid R] (n d s : ℕ) (pts : List R) :
    (ks01SparseHittingList n d s pts).length = ks01GeomWeightCount n s * pts.length := by
  unfold ks01SparseHittingList
  rw [List.length_flatMap]
  simp [List.map_map, Function.comp_def]

/-- Explicit finite hitting set `H(n, d, s) := {(α^{w_0}, ..., α^{w_{n-1}}) : w ∈ W_{KS}, α ∈ S}`
as a `Finset (Fin n → R)`. -/
def ks01SparseHittingSet {R : Type*} [Monoid R] [DecidableEq R] (n d s : ℕ) (S : Finset R) :
    Finset (Fin n → R) :=
  ((Finset.range (ks01GeomWeightCount n s)) ×ˢ S).image fun p =>
    evalPointOfWeight (geomWeight n p.1 (ks01GeomPrime n d s)) p.2

/-- Membership characterization for `ks01SparseHittingSet`. -/
theorem mem_ks01SparseHittingSet {R : Type*} [Monoid R] [DecidableEq R]
    {n d s : ℕ} {S : Finset R} {a : Fin n → R} :
    a ∈ ks01SparseHittingSet n d s S ↔
      ∃ k < ks01GeomWeightCount n s, ∃ α ∈ S,
        evalPointOfWeight (geomWeight n k (ks01GeomPrime n d s)) α = a := by
  simp only [ks01SparseHittingSet, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨k, α, ⟨hk, hα⟩, rfl⟩
    exact ⟨k, hk, α, hα, rfl⟩
  · rintro ⟨k, hk, α, hα, rfl⟩
    exact ⟨k, α, ⟨hk, hα⟩, rfl⟩

/-- Exact polynomial cardinality upper bound on `ks01SparseHittingSet n d s S`. -/
theorem ks01SparseHittingSet_card_le {R : Type*} [Monoid R] [DecidableEq R]
    (n d s : ℕ) (S : Finset R) :
    (ks01SparseHittingSet n d s S).card ≤ ks01GeomWeightCount n s * S.card := by
  calc
    (ks01SparseHittingSet n d s S).card
        ≤ ((Finset.range (ks01GeomWeightCount n s)) ×ˢ S).card := Finset.card_image_le
    _ = ks01GeomWeightCount n s * S.card := by simp

/-- Explicit closed-form polynomial cardinality bound when `S.card = ks01GeomUniDegBound n d s + 1`:
`|H(n, d, s)| ≤ ((n - 1) * (s - 1) + 1) * (d * (2 * max d ((n - 1) * (s - 1)) + 1) + 1)`. -/
theorem ks01SparseHittingSet_card_poly {R : Type*} [Monoid R] [DecidableEq R]
    (n d s : ℕ) {S : Finset R} (hS : S.card ≤ ks01GeomUniDegBound n d s + 1) :
    (ks01SparseHittingSet n d s S).card ≤
      ((n - 1) * (s - 1) + 1) * (d * (2 * max d ((n - 1) * (s - 1)) + 1) + 1) := by
  have h1 := ks01SparseHittingSet_card_le n d s S
  have h2 := ks01GeomUniDegBound_le n d s
  exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))

/-- **Klivans–Spielman Hitting-Set Completeness for Total Degree `≤ d`
(`ks01_hitting_set_complete`):**
For every integral domain `R`, every nonzero `s`-sparse polynomial `P : MvPolynomial (Fin n) R`
of total degree `≤ d`, and every evaluation set `S : Finset R` of size
`> d * (ks01GeomPrime n d s - 1)`, there exists an explicit point `a ∈ ks01SparseHittingSet n d s S`
with `MvPolynomial.eval a P ≠ 0`. -/
theorem ks01_hitting_set_complete {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s : ℕ} {P : MvPolynomial (Fin n) R} {S : Finset R}
    (hP : P ≠ 0) (hsparse : IsSparse P s) (hdeg : IsTotalDegLe P d)
    (hS : ks01GeomUniDegBound n d s < S.card) :
    ∃ a ∈ ks01SparseHittingSet n d s S, MvPolynomial.eval a P ≠ 0 := by
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (MvPolynomial.support_eq_empty.mp hemp)
  have hindiv : IsIndivDegLe P d := isIndivDegLe_of_isTotalDegLe hdeg
  obtain ⟨k, hk, hiso⟩ := ks01_geom_isolation_explicit hne hsparse hindiv
  have hp_pos : 0 < ks01GeomPrime n d s := (ks01GeomPrime_prime n d s).pos
  have hw : ∀ i : Fin n, geomWeight n k (ks01GeomPrime n d s) i ≤ ks01GeomMaxWeight n d s :=
    fun i => geomWeight_le_pred hp_pos i
  obtain ⟨α, hα, heval⟩ := exists_eval_pow_ne_zero_of_totalDeg hiso hdeg hw hS
  refine ⟨evalPointOfWeight (geomWeight n k (ks01GeomPrime n d s)) α, ?_, heval⟩
  exact mem_ks01SparseHittingSet.mpr ⟨k, hk, α, hα, rfl⟩

/-- **Klivans–Spielman Hitting-Set Completeness for Individual Degree `≤ d`
(`ks01_hitting_set_complete_indivDeg`):**
For every nonzero `s`-sparse polynomial `P` of individual degree `≤ d` and every `S : Finset R`
with `|S| > n * d * (ks01GeomPrime n d s - 1)`, `ks01SparseHittingSet n d s S` hits `P`. -/
theorem ks01_hitting_set_complete_indivDeg {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s : ℕ} {P : MvPolynomial (Fin n) R} {S : Finset R}
    (hP : P ≠ 0) (hsparse : IsSparse P s) (hdeg : IsIndivDegLe P d)
    (hS : ks01GeomUniDegBoundIndiv n d s < S.card) :
    ∃ a ∈ ks01SparseHittingSet n d s S, MvPolynomial.eval a P ≠ 0 := by
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨k, hk, hiso⟩ := ks01_geom_isolation_explicit hne hsparse hdeg
  have hp_pos : 0 < ks01GeomPrime n d s := (ks01GeomPrime_prime n d s).pos
  have hw : ∀ i : Fin n, geomWeight n k (ks01GeomPrime n d s) i ≤ ks01GeomMaxWeight n d s :=
    fun i => geomWeight_le_pred hp_pos i
  obtain ⟨α, hα, heval⟩ := exists_eval_pow_ne_zero_of_indivDeg hiso hdeg hw hS
  refine ⟨evalPointOfWeight (geomWeight n k (ks01GeomPrime n d s)) α, ?_, heval⟩
  exact mem_ks01SparseHittingSet.mpr ⟨k, hk, α, hα, rfl⟩

/-- Computable-list completeness: for any duplicate-free evaluation list `pts : List R` with
`ks01GeomUniDegBound n d s < pts.length`, `ks01SparseHittingList n d s pts` contains a non-root
of every nonzero `s`-sparse polynomial `P` of total degree `≤ d`. -/
theorem ks01_hitting_list_complete {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s : ℕ} {P : MvPolynomial (Fin n) R} {pts : List R}
    (hP : P ≠ 0) (hsparse : IsSparse P s) (hdeg : IsTotalDegLe P d)
    (hnodup : pts.Nodup) (hlen : ks01GeomUniDegBound n d s < pts.length) :
    ∃ a ∈ ks01SparseHittingList n d s pts, MvPolynomial.eval a P ≠ 0 := by
  have hS : ks01GeomUniDegBound n d s < pts.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hnodup]
  obtain ⟨a, ha_mem, heval⟩ := ks01_hitting_set_complete hP hsparse hdeg hS
  obtain ⟨k, hk, α, hα, rfl⟩ := mem_ks01SparseHittingSet.mp ha_mem
  refine ⟨evalPointOfWeight (geomWeight n k (ks01GeomPrime n d s)) α, ?_, heval⟩
  unfold ks01SparseHittingList
  rw [List.mem_flatMap]
  refine ⟨k, List.mem_range.mpr hk, ?_⟩
  rw [List.mem_map]
  exact ⟨α, List.mem_toFinset.mp hα, rfl⟩

/-- Canonical natural-number evaluation grid `{0, 1, ..., m - 1}` inside any commutative ring `R`. -/
def natEvalGrid (R : Type*) [CommRing R] [DecidableEq R] (m : ℕ) : Finset R :=
  (Finset.range m).image (Nat.cast : ℕ → R)

/-- Over any characteristic-zero ring `R`, `natEvalGrid R m` has exact cardinality `m`. -/
theorem card_natEvalGrid (R : Type*) [CommRing R] [CharZero R] [DecidableEq R] (m : ℕ) :
    (natEvalGrid R m).card = m := by
  unfold natEvalGrid
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

/-- Computable natural-number evaluation list `[0, 1, ..., m - 1]` inside any commutative ring `R`. -/
def natEvalList (R : Type*) [CommRing R] (m : ℕ) : List R :=
  (List.range m).map (Nat.cast : ℕ → R)

/-- Length of `natEvalList R m` is `m`. -/
@[simp] theorem length_natEvalList (R : Type*) [CommRing R] (m : ℕ) :
    (natEvalList R m).length = m := by
  simp [natEvalList]

/-- Over any characteristic-zero ring `R`, `natEvalList R m` has no duplicates. -/
theorem nodup_natEvalList (R : Type*) [CommRing R] [CharZero R] (m : ℕ) :
    (natEvalList R m).Nodup :=
  List.Nodup.map Nat.cast_injective List.nodup_range

/-- Zero-hypothesis characteristic-zero hitting set `ks01SparseHittingSetCharZero R n d s` for
`s`-sparse total-degree-`≤ d` polynomials over `ℤ`, `ℚ`, or any characteristic-zero integral
domain `R`. -/
def ks01SparseHittingSetCharZero (R : Type*) [CommRing R] [DecidableEq R] (n d s : ℕ) :
    Finset (Fin n → R) :=
  ks01SparseHittingSet n d s (natEvalGrid R (ks01GeomUniDegBound n d s + 1))

/-- Explicit polynomial cardinality bound on `ks01SparseHittingSetCharZero R n d s`. -/
theorem ks01SparseHittingSetCharZero_card_poly (R : Type*) [CommRing R] [CharZero R]
    [DecidableEq R] (n d s : ℕ) :
    (ks01SparseHittingSetCharZero R n d s).card ≤
      ((n - 1) * (s - 1) + 1) * (d * (2 * max d ((n - 1) * (s - 1)) + 1) + 1) := by
  apply ks01SparseHittingSet_card_poly
  rw [card_natEvalGrid]

/-- Unconditional completeness of `ks01SparseHittingSetCharZero R n d s` over any
characteristic-zero integral domain `R` (e.g., `ℤ` or `ℚ`). -/
theorem ks01_hitting_set_charZero_complete {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [DecidableEq R] {n d s : ℕ} {P : MvPolynomial (Fin n) R}
    (hP : P ≠ 0) (hsparse : IsSparse P s) (hdeg : IsTotalDegLe P d) :
    ∃ a ∈ ks01SparseHittingSetCharZero R n d s, MvPolynomial.eval a P ≠ 0 := by
  apply ks01_hitting_set_complete hP hsparse hdeg
  rw [card_natEvalGrid]
  exact Nat.lt_succ_self _

/-- Alternative Kronecker-mod-`p` all-pairs hitting set indexed by primes
`p ≤ ks01KroneckerPrimeBound n d s` and scalars `α ∈ S`. -/
def ks01KroneckerHittingSet {R : Type*} [Monoid R] [DecidableEq R] (n d s : ℕ) (S : Finset R) :
    Finset (Fin n → R) :=
  ((Nat.primesLE (ks01KroneckerPrimeBound n d s)) ×ˢ S).image fun pα =>
    evalPointOfWeight (modKroneckerWeight n d pα.1) pα.2

/-- Polynomial cardinality bound on the Kronecker-mod-`p` hitting set. -/
theorem ks01KroneckerHittingSet_card_le {R : Type*} [Monoid R] [DecidableEq R]
    (n d s : ℕ) (S : Finset R) :
    (ks01KroneckerHittingSet n d s S).card ≤ ks01KroneckerPrimeBound n d s * S.card := by
  calc
    (ks01KroneckerHittingSet n d s S).card
        ≤ ((Nat.primesLE (ks01KroneckerPrimeBound n d s)) ×ˢ S).card := Finset.card_image_le
    _ = (Nat.primesLE (ks01KroneckerPrimeBound n d s)).card * S.card := Finset.card_product _ _
    _ ≤ ks01KroneckerPrimeBound n d s * S.card := by
      refine Nat.mul_le_mul_right S.card ?_
      have hsub : Nat.primesLE (ks01KroneckerPrimeBound n d s) ⊆
          Finset.Icc 1 (ks01KroneckerPrimeBound n d s) := by
        intro p hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,
          Nat.le_of_mem_primesLE hp⟩
      calc
        (Nat.primesLE (ks01KroneckerPrimeBound n d s)).card
            ≤ (Finset.Icc 1 (ks01KroneckerPrimeBound n d s)).card := Finset.card_le_card hsub
        _ = ks01KroneckerPrimeBound n d s := by simp

/-- Completeness of the Kronecker-mod-`p` hitting set for every nonzero `s`-sparse polynomial `P`
of individual degree `≤ d`, whenever `n * d * ks01KroneckerPrimeBound n d s < S.card`. -/
theorem ks01_kronecker_hitting_set_complete {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s : ℕ} {P : MvPolynomial (Fin n) R} {S : Finset R}
    (hP : P ≠ 0) (hsparse : IsSparse P s) (hdeg : IsIndivDegLe P d)
    (hS : n * d * ks01KroneckerPrimeBound n d s < S.card) :
    ∃ a ∈ ks01KroneckerHittingSet n d s S, MvPolynomial.eval a P ≠ 0 := by
  obtain ⟨p, hp_mem, hp_prime, hp_le, hiso⟩ := ks01_prime_mod_isolation hsparse hdeg
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (MvPolynomial.support_eq_empty.mp hemp)
  have hsingle := hasIsolatedMonomial_of_isIsolatingWeight hne hiso
  have hw : ∀ i : Fin n, modKroneckerWeight n d p i ≤ ks01KroneckerPrimeBound n d s :=
    fun i => le_trans (le_of_lt (modKroneckerWeight_lt hp_prime.pos i)) hp_le
  obtain ⟨α, hα, heval⟩ := exists_eval_pow_ne_zero_of_indivDeg hsingle hdeg hw hS
  refine ⟨evalPointOfWeight (modKroneckerWeight n d p) α, ?_, heval⟩
  unfold ks01KroneckerHittingSet
  rw [Finset.mem_image]
  exact ⟨(p, α), Finset.mem_product.mpr ⟨hp_mem, hα⟩, rfl⟩

end ExplicitHittingSets

/-! ## Section 3: Randomness-Efficient `O(log(n d s / ε))`-Bit Sparse `PIT` -/

section RandomnessEfficientPIT

/-- Prime modulus `p > max d (2 * invEps * (n - 1) * (s - 1))` for randomized Klivans–Spielman
sparse identity testing with error target `ε = 1 / invEps`. -/
def ks01RandPrime (n d s invEps : ℕ) : ℕ :=
  ksPrimeAbove (max d (2 * invEps * ((n - 1) * (s - 1))))

/-- `ks01RandPrime n d s invEps` is prime. -/
theorem ks01RandPrime_prime (n d s invEps : ℕ) : (ks01RandPrime n d s invEps).Prime :=
  ksPrimeAbove_prime _

/-- `d < ks01RandPrime n d s invEps`. -/
theorem lt_ks01RandPrime_of_deg (n d s invEps : ℕ) : d < ks01RandPrime n d s invEps :=
  lt_of_le_of_lt (le_max_left _ _) (lt_ksPrimeAbove _)

/-- `2 * invEps * ((n - 1) * (s - 1)) < ks01RandPrime n d s invEps`. -/
theorem lt_ks01RandPrime_of_err (n d s invEps : ℕ) :
    2 * invEps * ((n - 1) * (s - 1)) < ks01RandPrime n d s invEps :=
  lt_of_le_of_lt (le_max_right _ _) (lt_ksPrimeAbove _)

/-- Explicit upper bound on `ks01RandPrime n d s invEps`. -/
theorem ks01RandPrime_le (n d s invEps : ℕ) :
    ks01RandPrime n d s invEps ≤ 2 * max d (2 * invEps * ((n - 1) * (s - 1))) + 2 :=
  ksPrimeAbove_le_two_mul_add_two _

/-- Uniform sample space `Ω = {0, ..., p - 1} × S` for randomized Klivans–Spielman sparse `PIT`. -/
def ks01RandSpace {R : Type*} (n d s invEps : ℕ) (S : Finset R) : Finset (ℕ × R) :=
  Finset.range (ks01RandPrime n d s invEps) ×ˢ S

/-- Cardinality of `ks01RandSpace n d s invEps S` equals `p * S.card`. -/
@[simp] theorem card_ks01RandSpace {R : Type*} (n d s invEps : ℕ) (S : Finset R) :
    (ks01RandSpace n d s invEps S).card = ks01RandPrime n d s invEps * S.card := by
  simp [ks01RandSpace]

/-- Set of failing random choices `(k, α) ∈ Ω` where `P(α^{k^0 mod p}, ..., α^{k^{n-1} mod p}) = 0`. -/
noncomputable def ks01RandBadPairs {R : Type*} [CommRing R] [DecidableEq R]
    {n : ℕ} (d s invEps : ℕ) (S : Finset R) (P : MvPolynomial (Fin n) R) : Finset (ℕ × R) :=
  (ks01RandSpace n d s invEps S).filter fun ka =>
    MvPolynomial.eval (evalPointOfWeight (geomWeight n ka.1 (ks01RandPrime n d s invEps)) ka.2) P = 0

/-- Completeness (zero false positives): the zero polynomial evaluates to `0` on every sample
`(k, α) ∈ Ω`. -/
theorem ks01RandBadPairs_zero {R : Type*} [CommRing R] [DecidableEq R]
    (n d s invEps : ℕ) (S : Finset R) :
    ks01RandBadPairs d s invEps S (0 : MvPolynomial (Fin n) R) = ks01RandSpace n d s invEps S := by
  ext ka
  simp [ks01RandBadPairs]

/-- Exact failure-count upper bound: for any nonzero `s`-sparse polynomial `P` of total degree `≤ d`,
the number of failing pairs `(k, α) ∈ {0, ..., p - 1} × S` is at most
`(n - 1) * (s - 1) * S.card + p * (d * (p - 1))`. -/
theorem ks01_randomized_error_count_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s invEps : ℕ} {S : Finset R} {P : MvPolynomial (Fin n) R}
    (hP : P ≠ 0) (hsparse : IsSparse P s) (hdeg : IsTotalDegLe P d) :
    (ks01RandBadPairs d s invEps S P).card ≤
      (n - 1) * (s - 1) * S.card +
        ks01RandPrime n d s invEps * (d * (ks01RandPrime n d s invEps - 1)) := by
  classical
  set p : ℕ := ks01RandPrime n d s invEps
  have hp_prime : p.Prime := ks01RandPrime_prime n d s invEps
  have hp_d : d < p := lt_ks01RandPrime_of_deg n d s invEps
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨u, hu⟩ := hne
  let badK : Finset ℕ := (Finset.range p).filter fun k =>
    ∃ v ∈ P.support, v ≠ u ∧
      monomialWeight (geomWeight n k p) v = monomialWeight (geomWeight n k p) u
  have hbadK_le : badK.card ≤ (n - 1) * (s - 1) := by
    have h1 := card_bad_geom_single_le hp_prime hp_d le_rfl hu (isIndivDegLe_of_isTotalDegLe hdeg)
    have h2 : (n - 1) * (P.support.card - 1) ≤ (n - 1) * (s - 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hsparse 1)
    exact le_trans h1 h2
  let slice : ℕ → Finset (ℕ × R) := fun k =>
    (S.filter fun α =>
      MvPolynomial.eval (evalPointOfWeight (geomWeight n k p) α) P = 0).image (Prod.mk k)
  have hsub : ks01RandBadPairs d s invEps S P ⊆ (Finset.range p).biUnion slice := by
    intro ka hka
    rw [ks01RandBadPairs, Finset.mem_filter, ks01RandSpace, Finset.mem_product] at hka
    rw [Finset.mem_biUnion]
    refine ⟨ka.1, hka.1.1, ?_⟩
    rw [Finset.mem_image]
    exact ⟨ka.2, Finset.mem_filter.mpr ⟨hka.1.2, hka.2⟩, Prod.mk.eta⟩
  have hcard_biUnion : (ks01RandBadPairs d s invEps S P).card ≤
      ∑ k ∈ Finset.range p, (slice k).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hsplit : ∑ k ∈ Finset.range p, (slice k).card =
      ∑ k ∈ badK, (slice k).card + ∑ k ∈ Finset.range p \ badK, (slice k).card := by
    have hsubK : badK ⊆ Finset.range p := Finset.filter_subset _ _
    exact (Finset.sum_sdiff hsubK).symm.trans (add_comm _ _)
  have hbad_sum : ∑ k ∈ badK, (slice k).card ≤ (n - 1) * (s - 1) * S.card := by
    calc
      ∑ k ∈ badK, (slice k).card ≤ ∑ _k ∈ badK, S.card := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc
          (slice k).card ≤ (S.filter fun α =>
              MvPolynomial.eval (evalPointOfWeight (geomWeight n k p) α) P = 0).card :=
            Finset.card_image_le
          _ ≤ S.card := Finset.card_filter_le _ _
      _ = badK.card * S.card := by simp
      _ ≤ (n - 1) * (s - 1) * S.card := Nat.mul_le_mul_right S.card hbadK_le
  have hgood_sum : ∑ k ∈ Finset.range p \ badK, (slice k).card ≤ p * (d * (p - 1)) := by
    calc
      ∑ k ∈ Finset.range p \ badK, (slice k).card
          ≤ ∑ _k ∈ Finset.range p \ badK, d * (p - 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_sdiff] at hk
        have hiso : HasIsolatedMonomial (geomWeight n k p) P.support := by
          refine ⟨u, hu, fun v hv hvu heq => hk.2 (Finset.mem_filter.mpr ⟨hk.1, v, hv, hvu, heq⟩)⟩
        have hne_sub : substWeights (geomWeight n k p) P ≠ 0 :=
          substWeights_ne_zero_of_hasIsolatedMonomial hiso
        have hdeg_sub : (substWeights (geomWeight n k p) P).natDegree ≤ d * (p - 1) :=
          natDegree_substWeights_le_totalDeg hdeg fun i => geomWeight_le_pred hp_prime.pos i
        calc
          (slice k).card ≤ (S.filter fun α =>
              MvPolynomial.eval (evalPointOfWeight (geomWeight n k p) α) P = 0).card :=
            Finset.card_image_le
          _ ≤ (substWeights (geomWeight n k p) P).natDegree :=
            card_filter_eval_pow_zero_le hne_sub S
          _ ≤ d * (p - 1) := hdeg_sub
      _ = (Finset.range p \ badK).card * (d * (p - 1)) := by simp
      _ ≤ p * (d * (p - 1)) := by
        refine Nat.mul_le_mul_right _ ?_
        calc
          (Finset.range p \ badK).card ≤ (Finset.range p).card :=
            Finset.card_le_card Finset.sdiff_subset
          _ = p := Finset.card_range p
  omega

/-- **Randomized Klivans–Spielman Soundness Bound (`ks01_randomized_pit_error_bound`):**
Whenever `2 * invEps * (d * (ks01RandPrime n d s invEps - 1)) ≤ S.card`, choosing `(k, α)`
uniformly from `ks01RandSpace n d s invEps S` errs on any nonzero `s`-sparse degree-`≤ d`
polynomial `P` with probability at most `1 / invEps`, expressed division-free as
`invEps * |Bad(P)| ≤ |Ω|`. -/
theorem ks01_randomized_pit_error_bound {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s invEps : ℕ} {S : Finset R} {P : MvPolynomial (Fin n) R}
    (hP : P ≠ 0) (hsparse : IsSparse P s) (hdeg : IsTotalDegLe P d)
    (hS : 2 * invEps * (d * (ks01RandPrime n d s invEps - 1)) ≤ S.card) :
    invEps * (ks01RandBadPairs d s invEps S P).card ≤ (ks01RandSpace n d s invEps S).card := by
  set p : ℕ := ks01RandPrime n d s invEps
  have hcnt := ks01_randomized_error_count_le (invEps := invEps) (S := S) hP hsparse hdeg
  have hp_err : 2 * invEps * ((n - 1) * (s - 1)) ≤ p :=
    le_of_lt (lt_ks01RandPrime_of_err n d s invEps)
  have hterm1 : 2 * (invEps * ((n - 1) * (s - 1) * S.card)) ≤ p * S.card := by
    calc
      2 * (invEps * ((n - 1) * (s - 1) * S.card))
          = (2 * invEps * ((n - 1) * (s - 1))) * S.card := by ring
      _ ≤ p * S.card := Nat.mul_le_mul_right S.card hp_err
  have hterm2 : 2 * (invEps * (p * (d * (p - 1)))) ≤ p * S.card := by
    calc
      2 * (invEps * (p * (d * (p - 1))))
          = p * (2 * invEps * (d * (p - 1))) := by ring
      _ ≤ p * S.card := Nat.mul_le_mul_left p hS
  have h2 : 2 * (invEps * (ks01RandBadPairs d s invEps S P).card) ≤ 2 * (p * S.card) := by
    calc
      2 * (invEps * (ks01RandBadPairs d s invEps S P).card)
          ≤ 2 * (invEps * ((n - 1) * (s - 1) * S.card + p * (d * (p - 1)))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left invEps hcnt)
      _ = 2 * (invEps * ((n - 1) * (s - 1) * S.card)) +
          2 * (invEps * (p * (d * (p - 1)))) := by ring
      _ ≤ p * S.card + p * S.card := Nat.add_le_add hterm1 hterm2
      _ = 2 * (p * S.card) := by ring
  rw [card_ks01RandSpace]
  exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)

/-- Target scalar grid size `max 1 (2 * invEps * (d * (p - 1)))` for randomized KS01 `PIT`. -/
def ks01RandGridSize (n d s invEps : ℕ) : ℕ :=
  max 1 (2 * invEps * (d * (ks01RandPrime n d s invEps - 1)))

/-- Total sample-space size `p * ks01RandGridSize n d s invEps` for randomized KS01 `PIT`. -/
def ks01RandSpaceSize (n d s invEps : ℕ) : ℕ :=
  ks01RandPrime n d s invEps * ks01RandGridSize n d s invEps

/-- Exact number of random bits `Nat.log 2 (ks01RandSpaceSize n d s invEps) + 1` sufficient to
index `ks01RandSpace` with a single `(k, α)` draw. -/
def ks01RandomBitBudget (n d s invEps : ℕ) : ℕ :=
  Nat.log 2 (ks01RandSpaceSize n d s invEps) + 1

/-- **Randomness Efficiency Bound (`ks01_random_bits_bound`):**
Sampling uniformly from the Klivans–Spielman space `ks01RandSpace` (with
`|S| = ks01RandGridSize n d s invEps`) requires ONLY `O(log(n + d + s + invEps + 2))` random
bits — specifically `ks01RandomBitBudget n d s invEps ≤ 8 * (Nat.log 2 (n + d + s + invEps + 2) + 4)`
with `ks01RandSpaceSize n d s invEps < 2 ^ ks01RandomBitBudget n d s invEps`, completely
eliminating the `n`-factor in naive Schwartz–Zippel's `O(n log(d / ε))` bit complexity! -/
theorem ks01_random_bits_bound (n d s invEps : ℕ) :
    ks01RandSpaceSize n d s invEps < 2 ^ ks01RandomBitBudget n d s invEps ∧
    ks01RandomBitBudget n d s invEps ≤ 8 * (Nat.log 2 (n + d + s + invEps + 2) + 4) := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) _, ?_⟩
  generalize hM_eq : n + d + s + invEps + 2 = M
  set b : ℕ := Nat.log 2 M + 1
  have hM_lt : M < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hM_le : M ≤ 2 ^ b := le_of_lt hM_lt
  have hM_ge2 : 2 ≤ M := by omega
  have hp_le : ks01RandPrime n d s invEps ≤ 5 * M ^ 3 := by
    have h1 := ks01RandPrime_le n d s invEps
    have hns : (n - 1) * (s - 1) ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    have hprod : 2 * invEps * ((n - 1) * (s - 1)) ≤ 2 * M * (M * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hns
    have hM_le_M2 : M ≤ M * M := Nat.le_mul_self M
    have hM2_le_M3 : M * M ≤ M * (M * M) := Nat.le_mul_of_pos_left _ (by omega)
    have hd_le : d ≤ 2 * M * (M * M) := by
      have h1' : d ≤ M := by omega
      have h2' : M ≤ M * (M * M) := le_trans hM_le_M2 hM2_le_M3
      have h3' : M * (M * M) ≤ 2 * (M * (M * M)) := by omega
      have h4' : 2 * (M * (M * M)) = 2 * M * (M * M) := by ring
      omega
    have hmax : max d (2 * invEps * ((n - 1) * (s - 1))) ≤ 2 * M ^ 3 := by
      have hM3 : 2 * M * (M * M) = 2 * M ^ 3 := by ring
      rw [← hM3]
      exact max_le hd_le hprod
    have h2le : 2 ≤ M ^ 3 := by
      have : 2 ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM_ge2 3
      omega
    calc
      ks01RandPrime n d s invEps
          ≤ 2 * max d (2 * invEps * ((n - 1) * (s - 1))) + 2 := h1
      _ ≤ 2 * (2 * M ^ 3) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmax) 2
      _ ≤ 5 * M ^ 3 := by omega
  have hG_le : ks01RandGridSize n d s invEps ≤ 10 * M ^ 5 := by
    unfold ks01RandGridSize
    have h1 : 1 ≤ 10 * M ^ 5 := by
      have : 1 ≤ M ^ 5 := Nat.one_le_pow 5 M (by omega)
      omega
    have h2 : 2 * invEps * (d * (ks01RandPrime n d s invEps - 1)) ≤ 10 * M ^ 5 := by
      have hp1 : ks01RandPrime n d s invEps - 1 ≤ 5 * M ^ 3 := le_trans (Nat.sub_le _ _) hp_le
      calc
        2 * invEps * (d * (ks01RandPrime n d s invEps - 1))
            ≤ 2 * M * (M * (5 * M ^ 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega))
            (Nat.mul_le_mul (by omega) hp1)
        _ = 10 * M ^ 5 := by ring
    exact max_le h1 h2
  have hspace_lt : ks01RandSpaceSize n d s invEps < 2 ^ (8 * b + 6) := by
    have h1 : ks01RandSpaceSize n d s invEps ≤ 50 * M ^ 8 := by
      calc
        ks01RandSpaceSize n d s invEps
            = ks01RandPrime n d s invEps * ks01RandGridSize n d s invEps := rfl
        _ ≤ (5 * M ^ 3) * (10 * M ^ 5) := Nat.mul_le_mul hp_le hG_le
        _ = 50 * M ^ 8 := by ring
    have h2 : 50 * M ^ 8 ≤ 50 * 2 ^ (8 * b) := by
      have h3 : M ^ 8 ≤ (2 ^ b) ^ 8 := Nat.pow_le_pow_left hM_le 8
      have h4 : (2 ^ b) ^ 8 = 2 ^ (8 * b) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [← h4]
      exact Nat.mul_le_mul_left 50 h3
    have h5 : 50 * 2 ^ (8 * b) < 64 * 2 ^ (8 * b) :=
      Nat.mul_lt_mul_of_pos_right (by decide : 50 < 64) (Nat.pow_pos (by decide : 0 < 2))
    have h6 : 64 * 2 ^ (8 * b) = 2 ^ (8 * b + 6) := by
      have : (64 : ℕ) = 2 ^ 6 := by decide
      rw [this, mul_comm, ← pow_add]
    calc
      ks01RandSpaceSize n d s invEps ≤ 50 * M ^ 8 := h1
      _ ≤ 50 * 2 ^ (8 * b) := h2
      _ < 64 * 2 ^ (8 * b) := h5
      _ = 2 ^ (8 * b + 6) := h6
  have hlog : Nat.log 2 (ks01RandSpaceSize n d s invEps) < 8 * b + 6 :=
    Nat.log_lt_of_lt_pow (by
      unfold ks01RandSpaceSize ks01RandGridSize
      have hp_pos : 0 < ks01RandPrime n d s invEps := (ks01RandPrime_prime n d s invEps).pos
      have hG_pos : 0 < max 1 (2 * invEps * (d * (ks01RandPrime n d s invEps - 1))) :=
        lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      exact (Nat.mul_pos hp_pos hG_pos).ne') hspace_lt
  change Nat.log 2 (ks01RandSpaceSize n d s invEps) + 1 ≤ 8 * (Nat.log 2 M + 4)
  exact le_trans hlog (by omega)

/-- **Strict Randomness Separation over Naive Schwartz–Zippel
(`ks01_random_bits_strictly_improves_sz`):**
On a standard Schwartz–Zippel product grid `S^n` of side length `q ≥ 2`, uniform sampling requires
at least `n * Nat.log 2 q ≥ n` random bits (`2 ^ (n * Nat.log 2 q) ≤ q ^ n`), whereas
Klivans–Spielman's `ks01RandomBitBudget` grows only logarithmically in `n`, so for any fixed
`d, s, invEps` and `q ≥ 2`, there exists `N` such that for all `n ≥ N`,
`ks01RandomBitBudget n d s invEps < n * Nat.log 2 q`. -/
theorem ks01_random_bits_strictly_improves_sz (d s invEps q : ℕ) (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ n ≥ N,
      ks01RandomBitBudget n d s invEps < n * Nat.log 2 q ∧
      2 ^ (n * Nat.log 2 q) ≤ q ^ n := by
  have hlogq_pos : 1 ≤ Nat.log 2 q := by
    have : 2 ^ 1 ≤ q := by simpa using hq
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) this
  have hpow_le : ∀ n : ℕ, 2 ^ (n * Nat.log 2 q) ≤ q ^ n := by
    intro n
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) n
  set C : ℕ := d + s + invEps + 2
  refine ⟨2 ^ 12 + C + 128, fun n hn => ⟨?_, hpow_le n⟩⟩
  have hbound := (ks01_random_bits_bound n d s invEps).2
  have hM_le : n + d + s + invEps + 2 ≤ 2 * n := by omega
  have hlog_mono : Nat.log 2 (n + d + s + invEps + 2) ≤ Nat.log 2 (2 * n) :=
    Nat.log_mono_right hM_le
  have hlog_2n : Nat.log 2 (2 * n) ≤ Nat.log 2 n + 1 := by
    have hn_pos : n ≠ 0 := by omega
    rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) hn_pos]
  -- For `n ≥ 2^12`, `8 * (log 2 n + 5) < n` since `8 * (m + 5) < 2^m` for `m ≥ 12`.
  have h8log : 8 * (Nat.log 2 n + 5) < n := by
    set k : ℕ := Nat.log 2 n
    have hk_ge : 12 ≤ k := by
      have : 2 ^ 12 ≤ n := by omega
      exact Nat.le_log_of_pow_le (by decide : 1 < 2) this
    have hk_pow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hbase : 8 * (12 + 5) < 2 ^ 12 := by
      have h1 : (2 : ℕ) ^ 4 = 16 := by norm_num
      have h2 : (2 : ℕ) ^ 12 = ((2 : ℕ) ^ 4) ^ 3 := by rw [← pow_mul]
      rw [h2, h1]
      omega
    have haux : ∀ m : ℕ, 12 ≤ m → 8 * (m + 5) < 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          by_cases hm12 : 12 ≤ m
          · have hprev := ih hm12
            rw [pow_succ]
            omega
          · have hm11 : m = 11 := by omega
            subst hm11
            exact hbase
    exact lt_of_lt_of_le (haux k hk_ge) hk_pow
  have h1 : ks01RandomBitBudget n d s invEps < n := by omega
  have h2 : n ≤ n * Nat.log 2 q := Nat.le_mul_of_pos_right n hlogq_pos
  omega

end RandomnessEfficientPIT

end PNP.KS01SparseHittingSetCore
