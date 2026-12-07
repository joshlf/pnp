/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS01SparseHittingSetCore
import PNP.SchwartzZippelAndPITCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Deterministic Black-Box Sparse `PIT`, Product-of-Sparse Closure (`ΠΣΠ`), & Sparsity Necessity

This module proves the main deterministic black-box polynomial identity testing (`PIT`) theorems of
Adam R. Klivans and Daniel Spielman (*"Randomness efficient identity testing of multivariate
polynomials"*, STOC 2001, pp. 216–223, `doi:10.1145/380752.380801`), together with product-of-sparse
closure and an unconditional linear-algebraic sparsity-necessity lower bound:

1. **Deterministic Polynomial-Query Black-Box `PIT` for `s`-Sparse Polynomials & `ΣΠ` Circuits
   (`Section 1`):**
   - Defines the concrete computable black-box oracle tester `ks01BlackBoxPIT n d s pts evalP`
     (and its zero-hypothesis characteristic-zero specialization `ks01BlackBoxPITCharZero`).
   - Proves exact decision equivalence `ks01_blackbox_sparse_pit_iff`:
     `ks01BlackBoxPIT n d s pts (fun a => MvPolynomial.eval a P) = true ↔ P = 0`
     for every `s`-sparse degree-`≤ d` polynomial `P` over an integral domain `R`, using an
     explicit polynomial number of black-box queries (`ks01_blackbox_query_count_poly`).
   - Formalizes explicit depth-2 sparse `ΣΠ` circuits (`SigmaPiCircuit`) and lifts black-box `PIT`
     to both `SigmaPiCircuit` (`ks01_blackbox_sigmapi_pit_iff`) and sparse `AlgCircuit`
     (`ks01_blackbox_algCircuit_sparse_pit_iff`).

2. **`ΠΣΠ` Product-of-Sparse Closure & Product-of-Linear-Forms Corollary (`Section 2`):**
   - Constructs the explicit polynomial-size hitting set `ks01ProdHittingSet n d s r S` (and
     computable black-box tester `ks01ProdBlackBoxPIT`) using `ks01_geom_simultaneous_isolation`.
   - Proves `ks01_product_of_sparse_hitting_set` and `ks01_blackbox_product_of_sparse_pit_iff`:
     for ANY product `∏ j : Fin r, Q j` of `r` `s`-sparse degree-`≤ d` polynomials, the polynomial-size
     hitting set `ks01ProdHittingSet n d s r S` hits every nonzero product — even though expanding
     the product can create `s^r` monomials!
   - Proves the concrete exponential-expansion witness `prod_one_add_X_support_card`:
     `∏ j : Fin r, (1 + X_j)` is a product of `r` `2`-sparse degree-`1` factors whose expanded
     support has exact cardinality `2^r`, yet `ks01ProdHittingSet` hits it in `poly(r)` points.
   - Proves `isSparse_of_totalDeg_le_one` (`L.totalDegree ≤ 1 → L.support.card ≤ n + 1`) and
     derives the deterministic polynomial-size black-box hitting set for products of `r` linear
     forms (`ΠΣ`, `ks01_product_of_linear_forms_hitting_set`).

3. **Unconditional Sparsity-Necessity Lower Bound via Linear Algebra (`Section 3`):**
   - Proves `exists_nonzero_vanishing_poly_of_card_lt`: over any field `F`, for ANY finite set of
     monomials `E : Finset (Fin n →₀ ℕ)` and ANY candidate hitting set `H : Finset (Fin n → F)`
     with `H.card < E.card`, rank-nullity (`LinearMap.finrank_le_finrank_of_injective`) produces a
     nonzero polynomial `P` with `P.support ⊆ E` vanishing identically on `H`.
   - Instantiates three explicit lower bounds proving that sparsity or structural restrictions are
     necessary for polynomial-size hitting sets:
     * `dense_indivDeg_vanishing_poly_exists` (`H.card < (d + 1)^n` fails for individual degree `≤ d`);
     * `dense_multilinear_vanishing_poly_exists` (`H.card < 2^n` fails for multilinear polynomials);
     * `dense_totalDeg_vanishing_poly_exists` (`H.card < Nat.choose n d` fails for total degree `≤ d`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KS01DeterministicSparsePITTheorem

open scoped BigOperators Polynomial
open PNP.KS01IsolatingWeightCore
open PNP.KS01SparseHittingSetCore
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT

/-! ## Section 1: Deterministic Polynomial-Query Black-Box `PIT` for `s`-Sparse Polynomials -/

section BlackBoxSparsePIT

/-- Computable black-box polynomial identity tester for `s`-sparse degree-`≤ d` `n`-variate
polynomials: queries the black-box oracle `evalP : (Fin n → R) → R` on every point of
`ks01SparseHittingList n d s pts` and returns `true` iff all evaluations are `0`. -/
def ks01BlackBoxPIT {R : Type*} [CommRing R] [DecidableEq R]
    (n d s : ℕ) (pts : List R) (evalP : (Fin n → R) → R) : Bool :=
  (ks01SparseHittingList n d s pts).all fun a => decide (evalP a = 0)

/-- Zero-hypothesis characteristic-zero specialization of `ks01BlackBoxPIT` using the canonical
integer point list `[0, 1, ..., d * (ks01GeomPrime n d s - 1)]`. -/
def ks01BlackBoxPITCharZero (R : Type*) [CommRing R] [DecidableEq R]
    (n d s : ℕ) (evalP : (Fin n → R) → R) : Bool :=
  ks01BlackBoxPIT n d s (natEvalList R (ks01GeomUniDegBound n d s + 1)) evalP

/-- Exact query-count bound for `ks01BlackBoxPIT`: when `pts.length ≤ ks01GeomUniDegBound n d s + 1`,
the oracle makes at most `((n - 1) * (s - 1) + 1) * (d * (2 * max d ((n - 1) * (s - 1)) + 1) + 1)`
black-box queries (an explicit degree-4 polynomial in `n, d, s`). -/
theorem ks01_blackbox_query_count_poly {R : Type*} [Monoid R]
    (n d s : ℕ) {pts : List R} (hlen : pts.length ≤ ks01GeomUniDegBound n d s + 1) :
    (ks01SparseHittingList n d s pts).length ≤
      ((n - 1) * (s - 1) + 1) * (d * (2 * max d ((n - 1) * (s - 1)) + 1) + 1) := by
  rw [ks01SparseHittingList_length]
  have hd := ks01GeomUniDegBound_le n d s
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Main Theorem 1 (`ks01_blackbox_sparse_pit_iff`):**
Over any integral domain `R`, for any duplicate-free evaluation list `pts : List R` with
`d * (ks01GeomPrime n d s - 1) < pts.length` and every `s`-sparse polynomial `P` of total degree
`≤ d`, the computable black-box tester `ks01BlackBoxPIT` returns `true` iff `P = 0`. -/
theorem ks01_blackbox_sparse_pit_iff {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s : ℕ} {pts : List R} {P : MvPolynomial (Fin n) R}
    (hsparse : IsSparse P s) (hdeg : IsTotalDegLe P d)
    (hnodup : pts.Nodup) (hlen : ks01GeomUniDegBound n d s < pts.length) :
    ks01BlackBoxPIT n d s pts (fun a => MvPolynomial.eval a P) = true ↔ P = 0 := by
  unfold ks01BlackBoxPIT
  rw [List.all_eq_true]
  constructor
  · intro hall
    by_contra hP
    obtain ⟨a, ha_mem, ha_ne⟩ := ks01_hitting_list_complete hP hsparse hdeg hnodup hlen
    have hdec := hall a ha_mem
    simp only [decide_eq_true_eq] at hdec
    exact ha_ne hdec
  · rintro rfl a _
    simp

/-- Zero-hypothesis characteristic-zero black-box `PIT` equivalence over `ℤ`, `ℚ`, or any
characteristic-zero integral domain `R`. -/
theorem ks01_blackbox_sparse_pit_charZero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [DecidableEq R] {n d s : ℕ} {P : MvPolynomial (Fin n) R}
    (hsparse : IsSparse P s) (hdeg : IsTotalDegLe P d) :
    ks01BlackBoxPITCharZero R n d s (fun a => MvPolynomial.eval a P) = true ↔ P = 0 := by
  unfold ks01BlackBoxPITCharZero
  exact ks01_blackbox_sparse_pit_iff hsparse hdeg (nodup_natEvalList R _) (by simp)

/-- Explicit depth-2 sparse `ΣΠ` arithmetic circuit: a finite list `terms` of weighted variable
products `(coeff, exp)` computing `∑ t ∈ terms, t.1 * ∏ i : Fin n, X_i^{t.2 i}`. -/
structure SigmaPiCircuit (R : Type*) (n : ℕ) where
  terms : List (R × (Fin n → ℕ))

namespace SigmaPiCircuit

/-- Concrete black-box evaluation of a `SigmaPiCircuit` at `a : Fin n → R`. -/
def eval {R : Type*} [CommSemiring R] {n : ℕ} (C : SigmaPiCircuit R n) (a : Fin n → R) : R :=
  (C.terms.map fun t => t.1 * ∏ i : Fin n, a i ^ t.2 i).sum

/-- Formal multivariate polynomial computed by a `SigmaPiCircuit`. -/
noncomputable def toMvPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (C : SigmaPiCircuit R n) : MvPolynomial (Fin n) R :=
  (C.terms.map fun t => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).sum

/-- Syntactic sparsity (number of monomial terms) of a `SigmaPiCircuit`. -/
def sparsity {R : Type*} {n : ℕ} (C : SigmaPiCircuit R n) : ℕ :=
  C.terms.length

/-- Syntactic total-degree bound of a `SigmaPiCircuit` (maximum sum of exponents across terms). -/
def degBound {R : Type*} {n : ℕ} (C : SigmaPiCircuit R n) : ℕ :=
  (C.terms.map fun t => ∑ i : Fin n, t.2 i).foldr max 0

/-- Black-box evaluation of a `SigmaPiCircuit` agrees identically with `MvPolynomial.eval` of its
formal polynomial `C.toMvPoly`. -/
theorem eval_eq_eval_toMvPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (C : SigmaPiCircuit R n) (a : Fin n → R) :
    C.eval a = MvPolynomial.eval a C.toMvPoly := by
  rcases C with ⟨ts⟩
  unfold eval toMvPoly
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]
      congr 1
      rw [MvPolynomial.eval_monomial]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl

/-- Every `SigmaPiCircuit` denotes a polynomial with at most `C.sparsity` nonzero monomials. -/
theorem isSparse {R : Type*} [CommSemiring R] {n : ℕ} (C : SigmaPiCircuit R n) :
    IsSparse C.toMvPoly C.sparsity := by
  classical
  rcases C with ⟨ts⟩
  unfold IsSparse toMvPoly sparsity
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hsub : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1 +
          (ts.map fun u => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u.2) u.1).sum).support ⊆
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).support ∪
          ((ts.map fun u => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u.2) u.1).sum).support :=
        MvPolynomial.support_add
      have hmon : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).support.card ≤ 1 := by
        have hs : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).support ⊆
            {Finsupp.equivFunOnFinite.symm t.2} := MvPolynomial.support_monomial_subset
        exact le_trans (Finset.card_le_card hs) (by simp)
      calc
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1 +
            (ts.map fun u => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u.2) u.1).sum).support.card
            ≤ ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).support ∪
              ((ts.map fun u => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u.2) u.1).sum).support).card :=
          Finset.card_le_card hsub
        _ ≤ (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).support.card +
            ((ts.map fun u => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u.2) u.1).sum).support.card :=
          Finset.card_union_le _ _
        _ ≤ 1 + ts.length := Nat.add_le_add hmon ih
        _ = ts.length + 1 := Nat.add_comm 1 ts.length

/-- Every `SigmaPiCircuit` has formal total degree at most `C.degBound`. -/
theorem isTotalDegLe {R : Type*} [CommSemiring R] {n : ℕ} (C : SigmaPiCircuit R n) :
    IsTotalDegLe C.toMvPoly C.degBound := by
  rcases C with ⟨ts⟩
  unfold IsTotalDegLe toMvPoly degBound
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have hmon : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).totalDegree ≤
          ∑ i : Fin n, t.2 i := by
        refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.equivFunOnFinite.symm t.2) t.1) ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rfl
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_trans hmon (le_max_left _ _)) (le_trans ih (le_max_right _ _)))

end SigmaPiCircuit

/-- **Deterministic Black-Box `PIT` for Depth-2 `ΣΠ` Circuits (`ks01_blackbox_sigmapi_pit_iff`):**
For any `SigmaPiCircuit` `C` with `C.sparsity ≤ s`, `C.degBound ≤ d`, and any duplicate-free
evaluation list `pts` with `ks01GeomUniDegBound n d s < pts.length`, `ks01BlackBoxPIT` decides
`C.toMvPoly = 0` using only black-box queries to `C.eval`. -/
theorem ks01_blackbox_sigmapi_pit_iff {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s : ℕ} {pts : List R} (C : SigmaPiCircuit R n)
    (hs : C.sparsity ≤ s) (hd : C.degBound ≤ d)
    (hnodup : pts.Nodup) (hlen : ks01GeomUniDegBound n d s < pts.length) :
    ks01BlackBoxPIT n d s pts C.eval = true ↔ C.toMvPoly = 0 := by
  have heval_eq : C.eval = fun a => MvPolynomial.eval a C.toMvPoly :=
    funext fun a => C.eval_eq_eval_toMvPoly a
  rw [heval_eq]
  exact ks01_blackbox_sparse_pit_iff (le_trans C.isSparse hs) (le_trans C.isTotalDegLe hd)
    hnodup hlen

/-- **Deterministic Black-Box `PIT` for Sparse `AlgCircuit`s
(`ks01_blackbox_algCircuit_sparse_pit_iff`):**
For any `AlgCircuit R n` whose formal polynomial `C.toMvPoly` is `s`-sparse and has degree `≤ d`,
`ks01BlackBoxPIT` decides `C.IsZeroPoly` using only black-box queries to `C.eval`. -/
theorem ks01_blackbox_algCircuit_sparse_pit_iff {R : Type} [CommRing R] [IsDomain R]
    [DecidableEq R] {n d s : ℕ} {pts : List R} (C : AlgCircuit R n)
    (hsparse : IsSparse C.toMvPoly s) (hdeg : IsTotalDegLe C.toMvPoly d)
    (hnodup : pts.Nodup) (hlen : ks01GeomUniDegBound n d s < pts.length) :
    ks01BlackBoxPIT n d s pts C.eval = true ↔ C.IsZeroPoly := by
  have heval_eq : C.eval = fun a => MvPolynomial.eval a C.toMvPoly :=
    funext fun a => (eval_toMvPoly_eq_eval C a).symm
  rw [heval_eq, C.isZeroPoly_iff_toMvPoly_eq_zero]
  exact ks01_blackbox_sparse_pit_iff hsparse hdeg hnodup hlen

end BlackBoxSparsePIT

/-! ## Section 2: `ΠΣΠ` Product-of-Sparse Closure & Products of Linear Forms -/

section ProductOfSparseClosure

/-- Prime modulus `p > max d (r * ((n - 1) * (s - 1)))` for simultaneous geometric isolation of
`r` `s`-sparse degree-`≤ d` factors. -/
def ks01ProdPrime (n d s r : ℕ) : ℕ :=
  ksPrimeAbove (max d (r * ((n - 1) * (s - 1))))

/-- `ks01ProdPrime n d s r` is prime. -/
theorem ks01ProdPrime_prime (n d s r : ℕ) : (ks01ProdPrime n d s r).Prime :=
  ksPrimeAbove_prime _

/-- `d < ks01ProdPrime n d s r`. -/
theorem lt_ks01ProdPrime_of_deg (n d s r : ℕ) : d < ks01ProdPrime n d s r :=
  lt_of_le_of_lt (le_max_left _ _) (lt_ksPrimeAbove _)

/-- `r * ((n - 1) * (s - 1)) < ks01ProdPrime n d s r`. -/
theorem lt_ks01ProdPrime_of_rns (n d s r : ℕ) : r * ((n - 1) * (s - 1)) < ks01ProdPrime n d s r :=
  lt_of_le_of_lt (le_max_right _ _) (lt_ksPrimeAbove _)

/-- Polynomial upper bound on `ks01ProdPrime n d s r`. -/
theorem ks01ProdPrime_le (n d s r : ℕ) :
    ks01ProdPrime n d s r ≤ 2 * max d (r * ((n - 1) * (s - 1))) + 2 :=
  ksPrimeAbove_le_two_mul_add_two _

/-- Number of geometric weight vectors `r * ((n - 1) * (s - 1)) + 1` in the `ΠΣΠ` product-of-sparse
hitting family. -/
def ks01ProdWeightCount (n s r : ℕ) : ℕ :=
  r * ((n - 1) * (s - 1)) + 1

/-- Univariate degree ceiling `r * d * (ks01ProdPrime n d s r - 1)` for a product of `r`
total-degree-`≤ d` polynomials. -/
def ks01ProdUniDegBound (n d s r : ℕ) : ℕ :=
  r * d * (ks01ProdPrime n d s r - 1)

/-- Explicit finite hitting set `ks01ProdHittingSet n d s r S` for products `∏_{j=1}^r Q_j` of `r`
`s`-sparse degree-`≤ d` polynomials. -/
def ks01ProdHittingSet {R : Type*} [Monoid R] [DecidableEq R]
    (n d s r : ℕ) (S : Finset R) : Finset (Fin n → R) :=
  ((Finset.range (ks01ProdWeightCount n s r)) ×ˢ S).image fun p =>
    evalPointOfWeight (geomWeight n p.1 (ks01ProdPrime n d s r)) p.2

/-- Computable list version of `ks01ProdHittingSet n d s r`. -/
def ks01ProdHittingList {R : Type*} [Monoid R]
    (n d s r : ℕ) (pts : List R) : List (Fin n → R) :=
  (List.range (ks01ProdWeightCount n s r)).flatMap fun k =>
    pts.map fun α => evalPointOfWeight (geomWeight n k (ks01ProdPrime n d s r)) α

/-- Computable black-box `PIT` tester for products of `r` `s`-sparse degree-`≤ d` polynomials. -/
def ks01ProdBlackBoxPIT {R : Type*} [CommRing R] [DecidableEq R]
    (n d s r : ℕ) (pts : List R) (evalP : (Fin n → R) → R) : Bool :=
  (ks01ProdHittingList n d s r pts).all fun a => decide (evalP a = 0)

/-- Polynomial cardinality bound on `ks01ProdHittingSet n d s r S`:
`|H_prod| ≤ (r * ((n - 1) * (s - 1)) + 1) * (r * d * (2 * max d (r * ((n - 1) * (s - 1))) + 1) + 1)`,
strictly polynomial in `(n, d, s, r)` even when `∏ Q_j` has `s^r` monomials! -/
theorem ks01ProdHittingSet_card_poly {R : Type*} [Monoid R] [DecidableEq R]
    (n d s r : ℕ) {S : Finset R} (hS : S.card ≤ ks01ProdUniDegBound n d s r + 1) :
    (ks01ProdHittingSet n d s r S).card ≤
      (r * ((n - 1) * (s - 1)) + 1) *
        (r * d * (2 * max d (r * ((n - 1) * (s - 1))) + 1) + 1) := by
  have h1 : (ks01ProdHittingSet n d s r S).card ≤ ks01ProdWeightCount n s r * S.card := by
    calc
      (ks01ProdHittingSet n d s r S).card
          ≤ ((Finset.range (ks01ProdWeightCount n s r)) ×ˢ S).card := Finset.card_image_le
      _ = ks01ProdWeightCount n s r * S.card := by simp
  have hp := ks01ProdPrime_le n d s r
  have hd : ks01ProdUniDegBound n d s r ≤
      r * d * (2 * max d (r * ((n - 1) * (s - 1))) + 1) := by
    unfold ks01ProdUniDegBound
    exact Nat.mul_le_mul_left (r * d) (by omega)
  exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))

/-- Helper: total degree of a finite product of multivariate polynomials is at most the sum of
their total degrees. -/
theorem totalDegree_finset_prod_le {R : Type*} [CommSemiring R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    (∏ j ∈ s, f j).totalDegree ≤ ∑ j ∈ s, (f j).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- **Main Theorem 2 (`ks01_product_of_sparse_hitting_set`):**
For any integral domain `R` and any `r` polynomials `Q : Fin r → MvPolynomial (Fin n) R` where
each factor `Q j` is `s`-sparse (`(Q j).support.card ≤ s`) and has total degree `≤ d`, if the
product `P = ∏ j : Fin r, Q j` is nonzero (even if expanding `P` produces `s^r` monomials!) and
`ks01ProdUniDegBound n d s r < S.card`, then there exists `a ∈ ks01ProdHittingSet n d s r S`
such that `MvPolynomial.eval a (∏ j : Fin r, Q j) ≠ 0`. -/
theorem ks01_product_of_sparse_hitting_set {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d s r : ℕ} {Q : Fin r → MvPolynomial (Fin n) R} {S : Finset R}
    (hprod_ne : (∏ j : Fin r, Q j) ≠ 0)
    (hsparse : ∀ j : Fin r, IsSparse (Q j) s)
    (hdeg : ∀ j : Fin r, IsTotalDegLe (Q j) d)
    (hS : ks01ProdUniDegBound n d s r < S.card) :
    ∃ a ∈ ks01ProdHittingSet n d s r S, MvPolynomial.eval a (∏ j : Fin r, Q j) ≠ 0 := by
  have hfac_ne : ∀ j : Fin r, Q j ≠ 0 := by
    intro j hj
    apply hprod_ne
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  have hfac_supp_ne : ∀ j : Fin r, (Q j).support.Nonempty := by
    intro j
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hfac_ne j (MvPolynomial.support_eq_empty.mp hemp)
  set p : ℕ := ks01ProdPrime n d s r
  have hp_prime : p.Prime := ks01ProdPrime_prime n d s r
  obtain ⟨k, hk, hiso_all⟩ := ks01_geom_simultaneous_isolation hp_prime
    (lt_ks01ProdPrime_of_deg n d s r) (lt_ks01ProdPrime_of_rns n d s r)
    hfac_supp_ne hsparse (fun j => isIndivDegLe_of_isTotalDegLe (hdeg j))
  set w : Fin n → ℕ := geomWeight n k p
  have hsub_ne : substWeights w (∏ j : Fin r, Q j) ≠ 0 := by
    rw [substWeights_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      substWeights_ne_zero_of_hasIsolatedMonomial (hiso_all j)
  have hprod_deg : (∏ j : Fin r, Q j).totalDegree ≤ r * d := by
    calc
      (∏ j : Fin r, Q j).totalDegree ≤ ∑ j : Fin r, (Q j).totalDegree :=
        totalDegree_finset_prod_le Finset.univ Q
      _ ≤ ∑ _j : Fin r, d := Finset.sum_le_sum fun j _ => hdeg j
      _ = r * d := by simp
  have hsub_deg : (substWeights w (∏ j : Fin r, Q j)).natDegree ≤ ks01ProdUniDegBound n d s r :=
    natDegree_substWeights_le_totalDeg hprod_deg fun i => geomWeight_le_pred hp_prime.pos i
  obtain ⟨α, hα, heval⟩ := exists_eval_pow_ne_zero hsub_ne (lt_of_le_of_lt hsub_deg hS)
  refine ⟨evalPointOfWeight w α, ?_, heval⟩
  unfold ks01ProdHittingSet
  rw [Finset.mem_image]
  exact ⟨(k, α), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, hα⟩, rfl⟩

/-- Computable black-box `PIT` decision equivalence for `ΠΣΠ` products of `r` `s`-sparse
degree-`≤ d` polynomials. -/
theorem ks01_blackbox_product_of_sparse_pit_iff {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {n d s r : ℕ} {Q : Fin r → MvPolynomial (Fin n) R} {pts : List R}
    (hsparse : ∀ j : Fin r, IsSparse (Q j) s)
    (hdeg : ∀ j : Fin r, IsTotalDegLe (Q j) d)
    (hnodup : pts.Nodup) (hlen : ks01ProdUniDegBound n d s r < pts.length) :
    ks01ProdBlackBoxPIT n d s r pts (fun a => MvPolynomial.eval a (∏ j : Fin r, Q j)) = true ↔
      (∏ j : Fin r, Q j) = 0 := by
  unfold ks01ProdBlackBoxPIT
  rw [List.all_eq_true]
  constructor
  · intro hall
    by_contra hne
    have hS : ks01ProdUniDegBound n d s r < pts.toFinset.card := by
      rwa [List.toFinset_card_of_nodup hnodup]
    obtain ⟨a, ha_mem, ha_ne⟩ := ks01_product_of_sparse_hitting_set hne hsparse hdeg hS
    unfold ks01ProdHittingSet at ha_mem
    rw [Finset.mem_image] at ha_mem
    obtain ⟨⟨k, α⟩, hkα, rfl⟩ := ha_mem
    rw [Finset.mem_product, Finset.mem_range] at hkα
    have hlist_mem : evalPointOfWeight (geomWeight n k (ks01ProdPrime n d s r)) α ∈
        ks01ProdHittingList n d s r pts := by
      unfold ks01ProdHittingList
      rw [List.mem_flatMap]
      refine ⟨k, List.mem_range.mpr hkα.1, ?_⟩
      rw [List.mem_map]
      exact ⟨α, List.mem_toFinset.mp hkα.2, rfl⟩
    have hdec := hall _ hlist_mem
    simp only [decide_eq_true_eq] at hdec
    exact ha_ne hdec
  · intro h0 a _
    simp [h0]

/-- Helper: indicator exponent vector `S ↦ (i ↦ if i ∈ S then 1 else 0)` for `S : Finset (Fin r)`. -/
noncomputable def subsetIndicatorExp {r : ℕ} (S : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0

/-- `subsetIndicatorExp` is injective on `Finset (Fin r)`. -/
theorem subsetIndicatorExp_injective {r : ℕ} :
    Function.Injective (@subsetIndicatorExp r) := by
  intro S T hST
  ext i
  have hi := congrArg (fun f : Fin r →₀ ℕ => f i) hST
  change (if i ∈ S then 1 else 0) = (if i ∈ T then 1 else 0) at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

/-- Expansion of `∏ j ∈ T, (1 + X_j)` into all `2 ^ T.card` multilinear monomials over `T`. -/
theorem prod_one_add_X_eq_sum_powerset {R : Type*} [CommRing R] {r : ℕ} (T : Finset (Fin r)) :
    (∏ j ∈ T, (1 + MvPolynomial.X j : MvPolynomial (Fin r) R)) =
      ∑ S ∈ T.powerset, MvPolynomial.monomial (subsetIndicatorExp S) (1 : R) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp [subsetIndicatorExp, MvPolynomial.monomial_zero']
      have : (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => (0 : ℕ))) = 0 := by
        ext i; rfl
      rw [this, MvPolynomial.monomial_zero', map_one]
  | insert a t ha ih =>
      have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_image] at hS2
        obtain ⟨U, _, rfl⟩ := hS2
        exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a U))
      rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
        Finset.sum_union hdisj, add_mul, one_mul,
        Finset.mul_sum, Finset.sum_image]
      · congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        have hexp : Finsupp.single a 1 + subsetIndicatorExp S =
            subsetIndicatorExp (insert a S) := by
          ext i
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, subsetIndicatorExp]
          change (if a = i then 1 else 0) + (if i ∈ S then 1 else 0) =
            (if i ∈ insert a S then 1 else 0)
          by_cases hia : i = a
          · subst hia; simp [haS]
          · have hai : a ≠ i := Ne.symm hia
            simp [hia, hai]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hexp]
      · intro S hS S' hS' heq
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        have haS' : a ∉ S' := fun h => ha (Finset.mem_powerset.mp hS' h)
        ext x
        have hx : x ∈ insert a S ↔ x ∈ insert a S' := by rw [heq]
        by_cases hxa : x = a
        · subst hxa; simp [haS, haS']
        · simpa [hxa] using hx

/-- **Exponential-Sparsity Witness for Product Closure (`prod_one_add_X_support_card`):**
Over any nontrivial commutative ring `R`, `∏ j : Fin r, (1 + X_j)` is a product of `r` `2`-sparse
degree-`1` factors whose expanded support has exact cardinality `2^r` (exponential in `r`),
demonstrating that `ks01_product_of_sparse_hitting_set` deterministically hits exponentially dense
`ΠΣΠ` polynomials in polynomial size! -/
theorem prod_one_add_X_support_card {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ) :
    (∏ j : Fin r, (1 + MvPolynomial.X j : MvPolynomial (Fin r) R)).support.card = 2 ^ r := by
  classical
  rw [prod_one_add_X_eq_sum_powerset]
  have hsupp : (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
      MvPolynomial.monomial (subsetIndicatorExp S) (1 : R)).support =
      ((Finset.univ : Finset (Fin r)).powerset).image subsetIndicatorExp := by
    ext m
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.mem_image]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      apply Finset.sum_eq_zero
      intro S hS
      have hne_exp : subsetIndicatorExp S ≠ m := fun heq => hnot ⟨S, hS, heq⟩
      simp [hne_exp]
    · rintro ⟨S, hS, rfl⟩
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hTS
        have hne_exp : subsetIndicatorExp T ≠ subsetIndicatorExp S :=
          fun heq => hTS (subsetIndicatorExp_injective heq)
        simp [hne_exp]
      · intro habs; exact absurd hS habs
  rw [hsupp, Finset.card_image_of_injective _ subsetIndicatorExp_injective, Finset.card_powerset,
    Finset.card_univ, Fintype.card_fin]

/-- Every polynomial of total degree `≤ 1` (affine / linear form) is `(n + 1)`-sparse. -/
theorem isSparse_of_totalDeg_le_one {R : Type*} [CommSemiring R] {n : ℕ}
    {L : MvPolynomial (Fin n) R} (hdeg : IsTotalDegLe L 1) :
    IsSparse L (n + 1) := by
  classical
  let basisSet : Finset (Fin n →₀ ℕ) :=
    insert (0 : Fin n →₀ ℕ) (Finset.univ.image fun i : Fin n => Finsupp.single i 1)
  have hsub : L.support ⊆ basisSet := by
    intro m hm
    have hsum : ∑ i : Fin n, m i ≤ 1 := le_trans (sum_le_totalDegree_of_mem_support hm) hdeg
    by_cases h0 : m = 0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · have hex : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hex
      have hmi : m i = 1 := by
        have hle : m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hother : ∀ j : Fin n, j ≠ i → m j = 0 := by
        intro j hji
        have hpair : m i + m j ≤ ∑ k : Fin n, m k := by
          have hsub2 : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset (f := fun k => m k) hsub2
          rw [Finset.sum_pair hji.symm] at hs
          exact hs
        omega
      have hm_eq : m = Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hmi]
        · simp [Finsupp.single_apply, Ne.symm hji, hother j hji]
      rw [hm_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  calc
    L.support.card ≤ basisSet.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image fun i : Fin n => Finsupp.single i 1).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = n + 1 := by simp

/-- **Deterministic Poly-Size Hitting Set for Products of Linear Forms (`ΠΣ`)
(`ks01_product_of_linear_forms_hitting_set`):**
For any `r` linear/affine forms `L : Fin r → MvPolynomial (Fin n) R` (`IsTotalDegLe (L j) 1`),
the explicit polynomial-size hitting set `ks01ProdHittingSet n 1 (n + 1) r S` hits every nonzero
product `∏ j : Fin r, L j` whenever `ks01ProdUniDegBound n 1 (n + 1) r < S.card`. -/
theorem ks01_product_of_linear_forms_hitting_set {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {n r : ℕ} {L : Fin r → MvPolynomial (Fin n) R} {S : Finset R}
    (hprod_ne : (∏ j : Fin r, L j) ≠ 0)
    (hlin : ∀ j : Fin r, IsTotalDegLe (L j) 1)
    (hS : ks01ProdUniDegBound n 1 (n + 1) r < S.card) :
    ∃ a ∈ ks01ProdHittingSet n 1 (n + 1) r S, MvPolynomial.eval a (∏ j : Fin r, L j) ≠ 0 :=
  ks01_product_of_sparse_hitting_set hprod_ne (fun j => isSparse_of_totalDeg_le_one (hlin j)) hlin hS

end ProductOfSparseClosure

/-! ## Section 3: Unconditional Sparsity-Necessity Lower Bound via Linear Algebra -/

section SparsityNecessity

/-- **Unified Linear-Algebraic Vanishing Lemma (`exists_nonzero_vanishing_poly_of_card_lt`):**
Over any field `F`, for any finite set of exponent vectors `E : Finset (Fin n →₀ ℕ)` and any
candidate hitting set `H : Finset (Fin n → F)` with `H.card < E.card`, there exists a nonzero
polynomial `P : MvPolynomial (Fin n) F` supported inside `E` that vanishes identically on `H`. -/
theorem exists_nonzero_vanishing_poly_of_card_lt {F : Type*} [Field F] {n : ℕ}
    (E : Finset (Fin n →₀ ℕ)) (H : Finset (Fin n → F)) (hlt : H.card < E.card) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ P.support ⊆ E ∧ ∀ a ∈ H, MvPolynomial.eval a P = 0 := by
  classical
  let ev : (E → F) →ₗ[F] (H → F) :=
    { toFun := fun c a =>
        ∑ m : E, c m * MvPolynomial.eval a.1 (MvPolynomial.monomial m.1 (1 : F))
      map_add' := fun c₁ c₂ => by
        ext a
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext a
        simp [mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective ev := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hle
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one] at hle
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨c₁, c₂, heq, hne⟩ := hnot_inj
  let c : E → F := c₁ - c₂
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hne
  have hev_c : ev c = 0 := by
    change ev (c₁ - c₂) = 0
    rw [map_sub, heq, sub_self]
  let P : MvPolynomial (Fin n) F := ∑ m : E, MvPolynomial.monomial m.1 (c m)
  have hcoeff_P : ∀ m : Fin n →₀ ℕ,
      P.coeff m = if hm : m ∈ E then c ⟨m, hm⟩ else 0 := by
    intro m
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hbm
        have hne_val : b.1 ≠ m := fun h => hbm (Subtype.ext h)
        simp [hne_val]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · apply Finset.sum_eq_zero
      intro b _
      have hne_val : b.1 ≠ m := fun h => hm (h ▸ b.2)
      simp [hne_val]
  have hP_ne : P ≠ 0 := by
    have hex : ∃ m : E, c m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    obtain ⟨m, hm⟩ := hex
    intro h0
    have hcm : P.coeff m.1 = 0 := by rw [h0]; simp
    rw [hcoeff_P m.1] at hcm
    simp only [m.2, ↓reduceDIte] at hcm
    exact hm hcm
  have hP_supp : P.support ⊆ E := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hcoeff_P] at hm
    by_contra hnot
    simp only [hnot, ↓reduceDIte] at hm
    exact hm rfl
  have hP_vanish : ∀ a ∈ H, MvPolynomial.eval a P = 0 := by
    intro a ha
    have h0 := congrArg (fun f : H → F => f ⟨a, ha⟩) hev_c
    simp only [Pi.zero_apply] at h0
    have heval : MvPolynomial.eval a P = ev c ⟨a, ha⟩ := by
      simp only [P, ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
    rw [heval]
    exact h0
  exact ⟨P, hP_ne, hP_supp, hP_vanish⟩

/-- Finite set of all exponent vectors of individual degree `≤ d` in `n` variables. -/
noncomputable def indivDegMonomials (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin n → Fin (d + 1))).image fun e =>
    Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

/-- Cardinality of `indivDegMonomials n d` is `(d + 1) ^ n`. -/
theorem card_indivDegMonomials (n d : ℕ) :
    (indivDegMonomials n d).card = (d + 1) ^ n := by
  unfold indivDegMonomials
  rw [Finset.card_image_of_injective]
  · simp
  · intro e₁ e₂ heq
    ext i
    have hi := congrArg (fun f : Fin n →₀ ℕ => f i) heq
    exact hi

/-- **Sparsity Necessity for Individual-Degree-`≤ d` Polynomials
(`dense_indivDeg_vanishing_poly_exists`):**
Over any field `F`, every candidate hitting set `H` of size `< (d + 1)^n` misses some nonzero
polynomial `P` of individual degree `≤ d`. -/
theorem dense_indivDeg_vanishing_poly_exists {F : Type*} [Field F] {n d : ℕ}
    (H : Finset (Fin n → F)) (hlt : H.card < (d + 1) ^ n) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ IsIndivDegLe P d ∧ ∀ a ∈ H, MvPolynomial.eval a P = 0 := by
  have hlt' : H.card < (indivDegMonomials n d).card := by rwa [card_indivDegMonomials]
  obtain ⟨P, hne, hsupp, hvan⟩ :=
    exists_nonzero_vanishing_poly_of_card_lt (indivDegMonomials n d) H hlt'
  refine ⟨P, hne, fun m hm i => ?_, hvan⟩
  have hmE := hsupp hm
  unfold indivDegMonomials at hmE
  rw [Finset.mem_image] at hmE
  obtain ⟨e, _, rfl⟩ := hmE
  exact Nat.lt_succ_iff.mp (e i).2

/-- **Sparsity Necessity for Multilinear Polynomials (`dense_multilinear_vanishing_poly_exists`):**
Over any field `F`, every candidate hitting set `H` of size `< 2^n` misses some nonzero multilinear
polynomial `P` (`IsIndivDegLe P 1` and `IsTotalDegLe P n`). -/
theorem dense_multilinear_vanishing_poly_exists {F : Type*} [Field F] {n : ℕ}
    (H : Finset (Fin n → F)) (hlt : H.card < 2 ^ n) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ IsIndivDegLe P 1 ∧ IsTotalDegLe P n ∧ ∀ a ∈ H, MvPolynomial.eval a P = 0 := by
  obtain ⟨P, hne, hindiv, hvan⟩ := dense_indivDeg_vanishing_poly_exists (d := 1) H hlt
  refine ⟨P, hne, hindiv, ?_, hvan⟩
  unfold IsTotalDegLe
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    ∑ i : Fin n, m i ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hindiv m hm i
    _ = n := by simp

/-- **Sparsity Necessity for Total-Degree-`≤ d` Polynomials (`dense_totalDeg_vanishing_poly_exists`):**
Over any field `F`, every candidate hitting set `H` of size `< Nat.choose n d` misses some nonzero
polynomial `P` of total degree `≤ d` (in fact supported on degree-`d` multilinear monomials). -/
theorem dense_totalDeg_vanishing_poly_exists {F : Type*} [Field F] {n d : ℕ}
    (H : Finset (Fin n → F)) (hlt : H.card < Nat.choose n d) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ IsTotalDegLe P d ∧ ∀ a ∈ H, MvPolynomial.eval a P = 0 := by
  classical
  let E : Finset (Fin n →₀ ℕ) :=
    ((Finset.univ : Finset (Fin n)).powersetCard d).image subsetIndicatorExp
  have hcardE : E.card = Nat.choose n d := by
    rw [Finset.card_image_of_injective _ subsetIndicatorExp_injective,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  obtain ⟨P, hne, hsupp, hvan⟩ :=
    exists_nonzero_vanishing_poly_of_card_lt E H (hcardE.symm ▸ hlt)
  refine ⟨P, hne, ?_, hvan⟩
  unfold IsTotalDegLe
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hmE := hsupp hm
  rw [Finset.mem_image] at hmE
  obtain ⟨S, hS, rfl⟩ := hmE
  rw [Finset.mem_powersetCard] at hS
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  change ∑ i : Fin n, (if i ∈ S then 1 else 0) ≤ d
  simp [hS.2]

end SparsityNecessity

end PNP.KS01DeterministicSparsePITTheorem
