/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BVGS15FO2CellPartitionLiftCore
import PNP.Val79CountingReductionCore
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kuželka (2021) `C²` WFOMC Domain Liftability & BVGS (2015) `FO³` `#P₁`-Hardness Dichotomy

This module establishes both sides of the sharp symmetric Weighted First-Order Model Counting
(`WFOMC`) domain-liftability dichotomy separating two-variable counting logic `C²` from
three-variable first-order logic `FO³`:

1. **Polynomial-Weighted `FO²` WFOMC & Exact Cardinality-Constraint Interpolation (`Section 1`):**
   - Formalizes ring-homomorphism functoriality of `wfomcFO2` and `wfomcFO2Scott`
     (`wfomcFO2_mapHom`, `wfomcFO2Scott_mapHom`).
   - Introduces nonnegative integer exponent weightings `FO2ExpWeight u b`, univariate generating
     polynomial weights `polyWeight wt ew : FO2SymWeight u b (Polynomial ℚ)`, and scalar
     evaluations `evalPolyWeight wt ew t : FO2SymWeight u b ℚ`.
   - Proves exact coefficient extraction (`wfomcFO2Scott_polyWeight_coeff`) and constructive
     rational Lagrange recovery (`kuzelka_poly_interpolation_recovery`) via
     `PNP.Val79CountingReductionCore.solveInterpCoeffRat`, recovering any cardinality-constrained
     `FO²` WFOMC (`kuzelka_single_binary_card_wfomc`) from `D + 1` scalar evaluations of the
     polynomial-time `FO²` cell-partition algorithm.

2. **Kuželka (2021) Domain Liftability of `C²` (`∃^{=k}`, `∃^{≤k}`, `∃^{≥k}`) (`Section 2`):**
   - Proves the functional characterization `kuzelka_exists_eq_one_iff`:
     `(∀ x, outDeg W j₀ x = 1) ↔ (∀ x, ∃ y, W.bVal j₀ x y = true) ∧ cardB W j₀ = n`.
   - Proves exact domain liftability for `∀ x, ∃^{=k} y, B_{j₀}(x, y)`
     (`kuzelka_c2_eq_k_domain_liftable`) via `k` disjoint auxiliary functional predicates
     `F_0, ..., F_{k-1}` whose exact overcounting factor `(k!) ^ n` is proved bijectively
     (`card_k_functional_partitions`), recovering `wfomcC2EqK` by dividing the `[X^(k * n)]`
     Lagrange-interpolated `FO²` WFOMC coefficient by `(k!) ^ n`.
   - Proves exact domain liftability for BOTH `∀ x, ∃^{≤k} y, B_{j₀}(x, y)`
     (`kuzelka_c2_le_k_domain_liftable`) and `∀ x, ∃^{≥k} y, B_{j₀}(x, y)`
     (`kuzelka_c2_ge_k_domain_liftable`) via a unified single-variable minimum-degree `FO²`
     reduction (`kuzelka_degree_filter_reduction`): auxiliary unary degree-class predicates
     `U_0, ..., U_k` with signed inverse-factorial weights `± (j!)⁻¹` and `wNeg(U_j) = X^j`
     paired with partial-functional subrelations `F_{j, r}` (`wPos = X`) achieve minimum
     exponent `M * n` iff `|F_{j, r}| = |U_j|` for every `(j, r)`, cancelling `j!` identically
     and using `1 + (-1) = 0` exclusion for `∃^{≥k}` over a vocabulary strictly independent of `n`.

3. **BVGS (2015) `FO³` `#P₁`-Hardness of Domain-Lifted FOMC (`Section 3`):**
   - Defines 3-variable relational first-order logic `FO3Formula u b` (variables `Fin 3`) and
     unweighted model counting `fomcFO3 n φ : ℕ`.
   - Encodes a strict linear order `<`, its exact successor `Succ`, and endpoints `Min`, `Max`
     in `FO³` (`fo3OrderAxioms`), proving exact bijection with `Equiv.Perm (Fin n)`
     (`strictLinearOrder_equiv_perm`).
   - Encodes any nondeterministic unary `n × n` local-transition tableau machine
     `M : UnaryTableauMachine q` into a single fixed `FO³` sentence `fo3TableauSentence M`
     (fixed vocabulary `(2, 2 + 3 * (q + 1))`, independent of `n`), proving the exact factorial
     identity `bvgs15_fo3_fomc_eq_factorial_mul_acceptCount`:
     `fomcFO3 n (fo3TableauSentence M) = n! * M.acceptCount n` for every `n ≥ 1`.
   - Constructs an explicit 1-query counting Turing reduction
     (`bvgs15_sharpP1_reduces_to_fo3_fomc : CountTuringRed`), verifies a concrete non-vacuous
     witness `bitCopyTableauMachine` (`fomcFO3 n = n! * 2 ^ (n - 1)`), and packages the full
     `FO²`/`C²` vs. `FO³` liftability dichotomy (`wfomc_fo2_c2_vs_fo3_dichotomy`).

## Scope Note

This module formalizes symmetric `WFOMC` domain liftability for `FO²`/`C²` and `#P₁`-hardness for
`FO³` over finite domains. It is strictly disjoint from `C²` satisfiability / finite-model-property
decidability questions, and leaves all unrelativized complexity separations open.

## References

- O. Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment With Counting
  Quantifiers*, *Journal of Artificial Intelligence Research* **70**:1281–1307 (2021),
  `doi:10.1613/jair.1.12320`.
- P. Beame, G. Van den Broeck, E. Gribkoff, and D. Suciu, *Symmetric Weighted First-Order Model
  Counting*, *PODS 2015*, pp. 313–328 (2015), `doi:10.1145/2745754.2745760`.
- M. Richardson and P. Domingos, *Markov Logic Networks*, *Machine Learning* **62**(1–2):107–136
  (2006), `doi:10.1007/s10994-006-5833-1`.
-/

set_option autoImplicit false

namespace PNP.Kuzelka21C2WFOMCAndFO3SharpP1Theorem

open scoped BigOperators Nat
open PNP.BVGS15FO2CellPartitionLiftCore
open PNP.Val79CountingReductionCore

/-! ## Section 1: Polynomial Weighting & Kuželka's Cardinality-Constraint Interpolation -/

/-- Push forward a symmetric `FO²` weight along a ring homomorphism `f : R →+* S`. -/
def mapWeightHom {u b : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (wt : FO2SymWeight u b R) : FO2SymWeight u b S where
  uPos i := f (wt.uPos i)
  uNeg i := f (wt.uNeg i)
  bPos j := f (wt.bPos j)
  bNeg j := f (wt.bNeg j)

/-- `fo2WorldWeight` commutes with every ring homomorphism `f : R →+* S`. -/
theorem fo2WorldWeight_mapHom {n u b : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (wt : FO2SymWeight u b R) (W : FO2World n u b) :
    f (fo2WorldWeight wt W) = fo2WorldWeight (mapWeightHom f wt) W := by
  unfold fo2WorldWeight mapWeightHom
  simp only [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun x _ => ?_
    cases W.uVal i x <;> rfl
  · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun x _ =>
      Finset.prod_congr rfl fun y _ => ?_
    cases W.bVal j x y <;> rfl

/-- `wfomcFO2` commutes with every ring homomorphism `f : R →+* S`. -/
theorem wfomcFO2_mapHom (n : ℕ) {u b : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (φ : FO2Matrix u b) (wt : FO2SymWeight u b R) :
    f (wfomcFO2 n φ wt) = wfomcFO2 n φ (mapWeightHom f wt) := by
  unfold wfomcFO2
  rw [map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  split_ifs
  · exact fo2WorldWeight_mapHom f wt W
  · exact map_zero f

/-- `wfomcFO2Scott` commutes with every ring homomorphism `f : R →+* S`. -/
theorem wfomcFO2Scott_mapHom (n : ℕ) {u b m : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (wt : FO2SymWeight u b R) :
    f (wfomcFO2Scott n ψ χ wt) = wfomcFO2Scott n ψ χ (mapWeightHom f wt) := by
  unfold wfomcFO2Scott
  rw [map_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  split_ifs
  · exact fo2WorldWeight_mapHom f wt W
  · exact map_zero f

/-- Nonnegative integer exponents assigned to true/false unary and binary atoms for univariate
polynomial-weight cardinality tracking (Kuželka 2021, §3). -/
structure FO2ExpWeight (u b : ℕ) where
  -- Exponent of `X` on true unary atoms `U_i(x)`.
  uPosExp : Fin u → ℕ
  -- Exponent of `X` on false unary atoms `¬ U_i(x)`.
  uNegExp : Fin u → ℕ
  -- Exponent of `X` on true binary atoms `B_j(x, y)`.
  bPosExp : Fin b → ℕ
  -- Exponent of `X` on false binary atoms `¬ B_j(x, y)`.
  bNegExp : Fin b → ℕ

/-- Total `X`-exponent accumulated by world `W` under `ew : FO2ExpWeight u b`. -/
def worldExp {n u b : ℕ} (ew : FO2ExpWeight u b) (W : FO2World n u b) : ℕ :=
  (∑ i : Fin u, ∑ x : Fin n, if W.uVal i x then ew.uPosExp i else ew.uNegExp i) +
  (∑ j : Fin b, ∑ x : Fin n, ∑ y : Fin n, if W.bVal j x y then ew.bPosExp j else ew.bNegExp j)

/-- Univariate polynomial-weighted `FO²` symmetric weights `C(w) * X^e` in `Polynomial ℚ`. -/
noncomputable def polyWeight {u b : ℕ} (wt : FO2SymWeight u b ℚ) (ew : FO2ExpWeight u b) :
    FO2SymWeight u b (Polynomial ℚ) where
  uPos i := Polynomial.C (wt.uPos i) * Polynomial.X ^ (ew.uPosExp i)
  uNeg i := Polynomial.C (wt.uNeg i) * Polynomial.X ^ (ew.uNegExp i)
  bPos j := Polynomial.C (wt.bPos j) * Polynomial.X ^ (ew.bPosExp j)
  bNeg j := Polynomial.C (wt.bNeg j) * Polynomial.X ^ (ew.bNegExp j)

/-- Scalar evaluation of `polyWeight wt ew` at `t : ℚ` (computable over `ℚ`). -/
def evalPolyWeight {u b : ℕ} (wt : FO2SymWeight u b ℚ) (ew : FO2ExpWeight u b) (t : ℚ) :
    FO2SymWeight u b ℚ where
  uPos i := wt.uPos i * t ^ (ew.uPosExp i)
  uNeg i := wt.uNeg i * t ^ (ew.uNegExp i)
  bPos j := wt.bPos j * t ^ (ew.bPosExp j)
  bNeg j := wt.bNeg j * t ^ (ew.bNegExp j)

/-- Mapping `polyWeight wt ew` along `Polynomial.evalRingHom t` yields `evalPolyWeight wt ew t`. -/
theorem polyWeight_mapHom_eval {u b : ℕ} (wt : FO2SymWeight u b ℚ) (ew : FO2ExpWeight u b)
    (t : ℚ) :
    mapWeightHom (Polynomial.evalRingHom t) (polyWeight wt ew) = evalPolyWeight wt ew t := by
  unfold mapWeightHom polyWeight evalPolyWeight
  congr 1 <;> (funext _; simp)

/-- Product of `Polynomial.C (a k) * Polynomial.X ^ (e k)` over a finset equals
`Polynomial.C (∏ k, a k) * Polynomial.X ^ (∑ k, e k)`. -/
private theorem prod_C_mul_X_pow {ι : Type*} (s : Finset ι) (a : ι → ℚ) (e : ι → ℕ) :
    (∏ k ∈ s, Polynomial.C (a k) * Polynomial.X ^ (e k)) =
      Polynomial.C (∏ k ∈ s, a k) * Polynomial.X ^ (∑ k ∈ s, e k) := by
  rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_pow_eq_pow_sum]

/-- **Generating Monomial Identity (`fo2WorldWeight_polyWeight`):**
Under `polyWeight wt ew`, every world `W` contributes the exact monomial
`C (fo2WorldWeight wt W) * X ^ (worldExp ew W)`. -/
theorem fo2WorldWeight_polyWeight {n u b : ℕ} (wt : FO2SymWeight u b ℚ) (ew : FO2ExpWeight u b)
    (W : FO2World n u b) :
    fo2WorldWeight (polyWeight wt ew) W =
      Polynomial.C (fo2WorldWeight wt W) * Polynomial.X ^ (worldExp ew W) := by
  unfold fo2WorldWeight polyWeight worldExp
  have hu :
      (∏ i : Fin u, ∏ x : Fin n,
        if W.uVal i x then Polynomial.C (wt.uPos i) * Polynomial.X ^ ew.uPosExp i
        else Polynomial.C (wt.uNeg i) * Polynomial.X ^ ew.uNegExp i) =
      Polynomial.C (∏ i : Fin u, ∏ x : Fin n, if W.uVal i x then wt.uPos i else wt.uNeg i) *
        Polynomial.X ^ (∑ i : Fin u, ∑ x : Fin n,
          if W.uVal i x then ew.uPosExp i else ew.uNegExp i) := by
    have h1 : ∀ i : Fin u,
        (∏ x : Fin n,
          if W.uVal i x then Polynomial.C (wt.uPos i) * Polynomial.X ^ ew.uPosExp i
          else Polynomial.C (wt.uNeg i) * Polynomial.X ^ ew.uNegExp i) =
        Polynomial.C (∏ x : Fin n, if W.uVal i x then wt.uPos i else wt.uNeg i) *
          Polynomial.X ^ (∑ x : Fin n, if W.uVal i x then ew.uPosExp i else ew.uNegExp i) := by
      intro i
      have heq :
          (∏ x : Fin n,
            if W.uVal i x then Polynomial.C (wt.uPos i) * Polynomial.X ^ ew.uPosExp i
            else Polynomial.C (wt.uNeg i) * Polynomial.X ^ ew.uNegExp i) =
          ∏ x : Fin n, Polynomial.C (if W.uVal i x then wt.uPos i else wt.uNeg i) *
            Polynomial.X ^ (if W.uVal i x then ew.uPosExp i else ew.uNegExp i) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        cases W.uVal i x <;> rfl
      rw [heq, prod_C_mul_X_pow]
    simp_rw [h1]
    exact prod_C_mul_X_pow Finset.univ _ _
  have hb :
      (∏ j : Fin b, ∏ x : Fin n, ∏ y : Fin n,
        if W.bVal j x y then Polynomial.C (wt.bPos j) * Polynomial.X ^ ew.bPosExp j
        else Polynomial.C (wt.bNeg j) * Polynomial.X ^ ew.bNegExp j) =
      Polynomial.C (∏ j : Fin b, ∏ x : Fin n, ∏ y : Fin n,
          if W.bVal j x y then wt.bPos j else wt.bNeg j) *
        Polynomial.X ^ (∑ j : Fin b, ∑ x : Fin n, ∑ y : Fin n,
          if W.bVal j x y then ew.bPosExp j else ew.bNegExp j) := by
    have h1 : ∀ j : Fin b, ∀ x : Fin n,
        (∏ y : Fin n,
          if W.bVal j x y then Polynomial.C (wt.bPos j) * Polynomial.X ^ ew.bPosExp j
          else Polynomial.C (wt.bNeg j) * Polynomial.X ^ ew.bNegExp j) =
        Polynomial.C (∏ y : Fin n, if W.bVal j x y then wt.bPos j else wt.bNeg j) *
          Polynomial.X ^ (∑ y : Fin n, if W.bVal j x y then ew.bPosExp j else ew.bNegExp j) := by
      intro j x
      have heq :
          (∏ y : Fin n,
            if W.bVal j x y then Polynomial.C (wt.bPos j) * Polynomial.X ^ ew.bPosExp j
            else Polynomial.C (wt.bNeg j) * Polynomial.X ^ ew.bNegExp j) =
          ∏ y : Fin n, Polynomial.C (if W.bVal j x y then wt.bPos j else wt.bNeg j) *
            Polynomial.X ^ (if W.bVal j x y then ew.bPosExp j else ew.bNegExp j) := by
        refine Finset.prod_congr rfl fun y _ => ?_
        cases W.bVal j x y <;> rfl
      rw [heq, prod_C_mul_X_pow]
    have h2 : ∀ j : Fin b,
        (∏ x : Fin n, ∏ y : Fin n,
          if W.bVal j x y then Polynomial.C (wt.bPos j) * Polynomial.X ^ ew.bPosExp j
          else Polynomial.C (wt.bNeg j) * Polynomial.X ^ ew.bNegExp j) =
        Polynomial.C (∏ x : Fin n, ∏ y : Fin n, if W.bVal j x y then wt.bPos j else wt.bNeg j) *
          Polynomial.X ^ (∑ x : Fin n, ∑ y : Fin n,
            if W.bVal j x y then ew.bPosExp j else ew.bNegExp j) := by
      intro j
      simp_rw [h1 j]
      exact prod_C_mul_X_pow Finset.univ _ _
    simp_rw [h2]
    exact prod_C_mul_X_pow Finset.univ _ _
  rw [hu, hb, pow_add, map_mul]
  ring

/-- Evaluating the polynomial-weighted Scott `FO²` WFOMC at `t : ℚ` equals the scalar `FO²`
WFOMC under `evalPolyWeight wt ew t`. -/
theorem wfomcFO2Scott_polyWeight_eval (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b)
    (wt : FO2SymWeight u b ℚ) (ew : FO2ExpWeight u b) (t : ℚ) :
    (wfomcFO2Scott n ψ χ (polyWeight wt ew)).eval t =
      wfomcFO2Scott n ψ χ (evalPolyWeight wt ew t) := by
  change (Polynomial.evalRingHom t) (wfomcFO2Scott n ψ χ (polyWeight wt ew)) = _
  rw [wfomcFO2Scott_mapHom, polyWeight_mapHom_eval]

/-- **Exact Coefficient Extraction (`wfomcFO2Scott_polyWeight_coeff`):**
For every `d : ℕ`, the `[X^d]` coefficient of `wfomcFO2Scott n ψ χ (polyWeight wt ew)` equals
the exact sum of `fo2WorldWeight wt W` over all Scott models `W` with `worldExp ew W = d`. -/
theorem wfomcFO2Scott_polyWeight_coeff (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b)
    (wt : FO2SymWeight u b ℚ) (ew : FO2ExpWeight u b) (d : ℕ) :
    (wfomcFO2Scott n ψ χ (polyWeight wt ew)).coeff d =
      ∑ W : FO2World n u b,
        if ((∀ x y : Fin n, ψ.eval W x y = true) ∧
            (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
           worldExp ew W = d
        then fo2WorldWeight wt W else 0 := by
  unfold wfomcFO2Scott
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hsat : (∀ x y : Fin n, ψ.eval W x y = true) ∧
      (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hsat)), fo2WorldWeight_polyWeight,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hd : worldExp ew W = d
    · simp [hsat, hd]
    · have hne : d ≠ worldExp ew W := fun h => hd h.symm
      simp [hsat, hd, hne]
  · simp [hsat]

/-- Canonical distinct rational interpolation nodes `0, 1, ..., D` in `ℚ`. -/
def natRatNodes (D : ℕ) : Fin (D + 1) → ℚ := fun i => (i.val : ℚ)

/-- `natRatNodes D` is injective over `ℚ`. -/
theorem natRatNodes_injective (D : ℕ) : Function.Injective (natRatNodes D) := by
  intro i j hij
  exact Fin.ext (Nat.cast_injective hij)

/-- **Kuželka's Computable Lagrange Interpolation Theorem (`kuzelka_poly_interpolation_recovery`,
Kuželka 2021, §3):**
Whenever every world satisfies `worldExp ew W ≤ D`, evaluating the scalar `FO²` WFOMC at the
`D + 1` rational points `0, 1, ..., D` and applying `solveInterpCoeffRat` recovers the exact
exponent-constrained WFOMC (`worldExp ew W = target.val`) in polynomial time. -/
theorem kuzelka_poly_interpolation_recovery (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b)
    (wt : FO2SymWeight u b ℚ) (ew : FO2ExpWeight u b)
    (D : ℕ) (hD : ∀ W : FO2World n u b, worldExp ew W ≤ D)
    (target : Fin (D + 1)) :
    solveInterpCoeffRat (natRatNodes D)
      (fun i => wfomcFO2Scott n ψ χ (evalPolyWeight wt ew (natRatNodes D i))) target.val =
      ∑ W : FO2World n u b,
        if ((∀ x y : Fin n, ψ.eval W x y = true) ∧
            (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
           worldExp ew W = target.val
        then fo2WorldWeight wt W else 0 := by
  let P : Polynomial ℚ := wfomcFO2Scott n ψ χ (polyWeight wt ew)
  let c : Fin (D + 1) → ℚ := fun j => P.coeff j.val
  have hP_eq : P = ∑ j : Fin (D + 1), Polynomial.C (c j) * Polynomial.X ^ j.val := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < D + 1
    · let kFin : Fin (D + 1) := ⟨k, hk⟩
      have hterm : ∀ j : Fin (D + 1),
          (Polynomial.C (c j) * Polynomial.X ^ j.val).coeff k = if j = kFin then c kFin else 0 := by
        intro j
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hjk : j = kFin
        · subst hjk; simp [kFin]
        · have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
          simp [hjk, hne]
      simp_rw [hterm]
      simp [c, kFin]
    · have hzero : ∀ j : Fin (D + 1),
          (Polynomial.C (c j) * Polynomial.X ^ j.val).coeff k = 0 := by
        intro j
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : k ≠ j.val := by omega
        simp [hne]
      simp_rw [hzero, Finset.sum_const_zero]
      rw [wfomcFO2Scott_polyWeight_coeff]
      refine Finset.sum_eq_zero fun W _ => ?_
      have hle : worldExp ew W ≤ D := hD W
      have hne : worldExp ew W ≠ k := by omega
      simp [hne]
  have hvals : ∀ i : Fin (D + 1),
      wfomcFO2Scott n ψ χ (evalPolyWeight wt ew (natRatNodes D i)) =
      ∑ j : Fin (D + 1), c j * (natRatNodes D i) ^ j.val := by
    intro i
    rw [← wfomcFO2Scott_polyWeight_eval, show wfomcFO2Scott n ψ χ (polyWeight wt ew) = P from rfl,
      hP_eq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [solveInterpCoeffRat_eq (natRatNodes_injective D) hvals target]
  exact wfomcFO2Scott_polyWeight_coeff n ψ χ wt ew target.val

/-- Total number of true tuples `|B_{j₀}|` in binary relation `j₀` of world `W`. -/
def cardB {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b) : ℕ :=
  ∑ x : Fin n, ∑ y : Fin n, if W.bVal j₀ x y then 1 else 0

/-- Out-degree `deg_{B_{j₀}}(x) = |{y : Fin n | B_{j₀}(x, y)}|` of vertex `x`. -/
def outDeg {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y : Fin n => W.bVal j₀ x y = true).card

/-- The sum of out-degrees equals `cardB W j₀`. -/
theorem sum_outDeg_eq_cardB {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b) :
    ∑ x : Fin n, outDeg W j₀ x = cardB W j₀ := by
  unfold outDeg cardB
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

/-- `cardB W j₀ ≤ n * n`. -/
theorem cardB_le_sq {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b) :
    cardB W j₀ ≤ n * n := by
  unfold cardB
  calc ∑ x : Fin n, ∑ y : Fin n, (if W.bVal j₀ x y then 1 else 0)
      ≤ ∑ _x : Fin n, ∑ _y : Fin n, (1 : ℕ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by split_ifs <;> omega
    _ = n * n := by simp

/-- Single-binary-predicate exponent weighting (`1` on true `B_{j₀}` atoms, `0` elsewhere). -/
def singleBinaryExp {u b : ℕ} (j₀ : Fin b) : FO2ExpWeight u b where
  uPosExp _ := 0
  uNegExp _ := 0
  bPosExp j := if j = j₀ then 1 else 0
  bNegExp _ := 0

/-- `worldExp (singleBinaryExp j₀) W = cardB W j₀`. -/
theorem worldExp_singleBinaryExp {n u b : ℕ} (j₀ : Fin b) (W : FO2World n u b) :
    worldExp (singleBinaryExp j₀) W = cardB W j₀ := by
  unfold worldExp singleBinaryExp cardB
  simp only [ite_self, Finset.sum_const_zero, zero_add]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hrest : ∑ j ∈ Finset.univ.erase j₀,
      ∑ x : Fin n, ∑ y : Fin n,
        (if W.bVal j x y = true then (if j = j₀ then 1 else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [hrest, add_zero]
  simp

/-- **Single-Predicate Cardinality-Constrained `FO²` WFOMC Recovery (`kuzelka_single_binary_card_wfomc`):**
For any Scott-normal-form `FO²` sentence `(ψ, χ)`, binary relation `B_{j₀}`, and target cardinality
`target : Fin (n * n + 1)`, evaluating the unconstrained `FO²` WFOMC at `n ^ 2 + 1` points
recovers the exact cardinality-constrained WFOMC (`|B_{j₀}| = target`). -/
theorem kuzelka_single_binary_card_wfomc (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (j₀ : Fin b)
    (wt : FO2SymWeight u b ℚ) (target : Fin (n * n + 1)) :
    solveInterpCoeffRat (natRatNodes (n * n))
      (fun i => wfomcFO2Scott n ψ χ (evalPolyWeight wt (singleBinaryExp j₀) (natRatNodes (n * n) i)))
      target.val =
      ∑ W : FO2World n u b,
        if ((∀ x y : Fin n, ψ.eval W x y = true) ∧
            (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
           cardB W j₀ = target.val
        then fo2WorldWeight wt W else 0 := by
  have h := kuzelka_poly_interpolation_recovery n ψ χ wt (singleBinaryExp j₀) (n * n)
    (fun W => by rw [worldExp_singleBinaryExp]; exact cardB_le_sq W j₀) target
  simpa only [worldExp_singleBinaryExp] using h

/-! ## Section 2: Kuželka (2021) Domain Liftability of `C²` (`∃^{=k}`, `∃^{≤k}`, `∃^{≥k}`) -/

/-- **Kuželka's Functional-Relation Characterization (`kuzelka_exists_eq_one_iff`,
Kuželka 2021, §4.1):**
A binary relation `B_{j₀}` satisfies `∀ x, ∃^{=1} y, B_{j₀}(x, y)` iff every `x` has at least
one witness `∃ y, B_{j₀}(x, y)` AND the global cardinality satisfies `|B_{j₀}| = n`. -/
theorem kuzelka_exists_eq_one_iff {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b) :
    (∀ x : Fin n, outDeg W j₀ x = 1) ↔
    (∀ x : Fin n, ∃ y : Fin n, W.bVal j₀ x y = true) ∧ cardB W j₀ = n := by
  constructor
  · intro hall
    refine ⟨fun x => ?_, ?_⟩
    · have hpos : 0 < outDeg W j₀ x := by rw [hall x]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, (Finset.mem_filter.mp hy).2⟩
    · rw [← sum_outDeg_eq_cardB]
      simp [hall]
  · rintro ⟨hex, hcard⟩
    have hge : ∀ x : Fin n, 1 ≤ outDeg W j₀ x := by
      intro x
      obtain ⟨y, hy⟩ := hex x
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hsum : ∑ x : Fin n, outDeg W j₀ x = ∑ _x : Fin n, (1 : ℕ) := by
      rw [sum_outDeg_eq_cardB, hcard]
      simp
    have heq := (Finset.sum_eq_sum_iff_of_le (fun x _ => hge x)).mp hsum.symm
    exact fun x => (heq x (Finset.mem_univ x)).symm

/-- Exact `C²` WFOMC for Scott-normal-form `FO²` conjoined with `∀ x, ∃^{=k} y, B_{j₀}(x, y)`. -/
def wfomcC2EqK (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (j₀ : Fin b) (k : ℕ)
    (wt : FO2SymWeight u b ℚ) : ℚ :=
  ∑ W : FO2World n u b,
    if ((∀ x y : Fin n, ψ.eval W x y = true) ∧
        (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
       (∀ x : Fin n, outDeg W j₀ x = k)
    then fo2WorldWeight wt W else 0

/-- Exact `C²` WFOMC for Scott-normal-form `FO²` conjoined with `∀ x, ∃^{≤k} y, B_{j₀}(x, y)`. -/
def wfomcC2LeK (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (j₀ : Fin b) (k : ℕ)
    (wt : FO2SymWeight u b ℚ) : ℚ :=
  ∑ W : FO2World n u b,
    if ((∀ x y : Fin n, ψ.eval W x y = true) ∧
        (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
       (∀ x : Fin n, outDeg W j₀ x ≤ k)
    then fo2WorldWeight wt W else 0

/-- Exact `C²` WFOMC for Scott-normal-form `FO²` conjoined with `∀ x, ∃^{≥k} y, B_{j₀}(x, y)`. -/
def wfomcC2GeK (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (j₀ : Fin b) (k : ℕ)
    (wt : FO2SymWeight u b ℚ) : ℚ :=
  ∑ W : FO2World n u b,
    if ((∀ x y : Fin n, ψ.eval W x y = true) ∧
        (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
       (∀ x : Fin n, k ≤ outDeg W j₀ x)
    then fo2WorldWeight wt W else 0

/-- Lift an `FO2Matrix u b` into `FO2Matrix u (b + k)` by embedding original binary indices
via `Fin.castAdd k`. -/
def liftBinaryMatrix {u b : ℕ} (k : ℕ) : FO2Matrix u b → FO2Matrix u (b + k)
  | .tt => .tt
  | .ff => .ff
  | .eqXY => .eqXY
  | .uAtomX i => .uAtomX i
  | .uAtomY i => .uAtomY i
  | .bAtomXX j => .bAtomXX (Fin.castAdd k j)
  | .bAtomYY j => .bAtomYY (Fin.castAdd k j)
  | .bAtomXY j => .bAtomXY (Fin.castAdd k j)
  | .bAtomYX j => .bAtomYX (Fin.castAdd k j)
  | .neg φ => .neg (liftBinaryMatrix k φ)
  | .and φ ψ => .and (liftBinaryMatrix k φ) (liftBinaryMatrix k ψ)
  | .or φ ψ => .or (liftBinaryMatrix k φ) (liftBinaryMatrix k ψ)
  | .imp φ ψ => .imp (liftBinaryMatrix k φ) (liftBinaryMatrix k ψ)
  | .iff φ ψ => .iff (liftBinaryMatrix k φ) (liftBinaryMatrix k ψ)

/-- Finite disjunction of a family of `k` matrices `Fin k → FO2Matrix u b`. -/
def bigOrMatrix {u b : ℕ} : ∀ {k : ℕ}, (Fin k → FO2Matrix u b) → FO2Matrix u b
  | 0, _ => .ff
  | _ + 1, fs => .or (fs 0) (bigOrMatrix fun r => fs r.succ)

/-- Semantics of `bigOrMatrix`. -/
theorem eval_bigOrMatrix {n u b : ℕ} :
    ∀ {k : ℕ} (fs : Fin k → FO2Matrix u b) (W : FO2World n u b) (x y : Fin n),
      (bigOrMatrix fs).eval W x y = true ↔ ∃ r : Fin k, (fs r).eval W x y = true
  | 0, _, _, _, _ => by simp [bigOrMatrix, FO2Matrix.eval]
  | _ + 1, fs, W, x, y => by
    simp only [bigOrMatrix, FO2Matrix.eval, Bool.or_eq_true,
      eval_bigOrMatrix, Fin.exists_fin_succ]

/-- Combine `W : FO2World n u b` with `k` extra binary predicates `F`. -/
def combineBinaryWorld {n u b k : ℕ} (W : FO2World n u b) (F : Fin k → Fin n → Fin n → Bool) :
    FO2World n u (b + k) where
  uVal := W.uVal
  bVal j := Fin.addCases W.bVal F j

/-- Exact equivalence `FO2World n u (b + k) ≃ FO2World n u b × (Fin k → Fin n → Fin n → Bool)`. -/
def fo2WorldBinaryEquiv (n u b k : ℕ) :
    FO2World n u (b + k) ≃ FO2World n u b × (Fin k → Fin n → Fin n → Bool) where
  toFun W :=
    (⟨W.uVal, fun j => W.bVal (Fin.castAdd k j)⟩,
     fun r => W.bVal (Fin.natAdd b r))
  invFun p := combineBinaryWorld p.1 p.2
  left_inv W := by
    apply FO2World.ext
    · rfl
    · funext j x y
      dsimp only [combineBinaryWorld]
      refine Fin.addCases (fun j' => ?_) (fun r' => ?_) j
      · simp
      · simp
  right_inv p := by
    rcases p with ⟨W, F⟩
    apply Prod.ext
    · apply FO2World.ext
      · rfl
      · funext j x y; simp [combineBinaryWorld]
    · funext r x y; simp [combineBinaryWorld]

/-- Binary-lifted matrices evaluate identically on `combineBinaryWorld W F`. -/
theorem eval_liftBinaryMatrix {n u b k : ℕ} (φ : FO2Matrix u b)
    (W : FO2World n u b) (F : Fin k → Fin n → Fin n → Bool) (x y : Fin n) :
    (liftBinaryMatrix k φ).eval (combineBinaryWorld W F) x y = φ.eval W x y := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | eqXY => rfl
  | uAtomX _ => rfl
  | uAtomY _ => rfl
  | bAtomXX j => simp [liftBinaryMatrix, FO2Matrix.eval, combineBinaryWorld]
  | bAtomYY j => simp [liftBinaryMatrix, FO2Matrix.eval, combineBinaryWorld]
  | bAtomXY j => simp [liftBinaryMatrix, FO2Matrix.eval, combineBinaryWorld]
  | bAtomYX j => simp [liftBinaryMatrix, FO2Matrix.eval, combineBinaryWorld]
  | neg _ ih => simp [liftBinaryMatrix, FO2Matrix.eval, ih]
  | and _ _ ih1 ih2 => simp [liftBinaryMatrix, FO2Matrix.eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [liftBinaryMatrix, FO2Matrix.eval, ih1, ih2]
  | imp _ _ ih1 ih2 => simp [liftBinaryMatrix, FO2Matrix.eval, ih1, ih2]
  | iff _ _ ih1 ih2 => simp [liftBinaryMatrix, FO2Matrix.eval, ih1, ih2]

/-- Single-vertex ordered partition lemma: the number of `k`-tuples of subsets `(S_0, ..., S_{k-1})`
of `Fin n` that are pairwise disjoint, each of cardinality `1`, and whose union equals a target
subset `A : Finset (Fin n)` is `k!` if `A.card = k` and `0` otherwise. -/
private theorem card_single_vertex_k_partitions {n k : ℕ} (A : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin k → Fin n → Bool =>
      (∀ r : Fin k, (Finset.univ.filter fun y : Fin n => f r y = true).card = 1) ∧
      (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (f r₁ y = true ∧ f r₂ y = true)) ∧
      (∀ y : Fin n, y ∈ A ↔ ∃ r : Fin k, f r y = true)).card =
      if A.card = k then k ! else 0 := by
  classical
  let Good := Finset.univ.filter fun f : Fin k → Fin n → Bool =>
    (∀ r : Fin k, (Finset.univ.filter fun y : Fin n => f r y = true).card = 1) ∧
    (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (f r₁ y = true ∧ f r₂ y = true)) ∧
    (∀ y : Fin n, y ∈ A ↔ ∃ r : Fin k, f r y = true)
  by_cases hcard : A.card = k
  · simp only [hcard, ↓reduceIte]
    have hcardE : Fintype.card (Fin k ≃ { y : Fin n // y ∈ A }) = k ! := by
      have hc : Fintype.card { y : Fin n // y ∈ A } = k := by
        rw [Fintype.card_coe]; exact hcard
      let e0 : Fin k ≃ { y : Fin n // y ∈ A } := Fintype.equivOfCardEq (by simp [hc])
      have hbij : (Fin k ≃ { y : Fin n // y ∈ A }) ≃ Equiv.Perm (Fin k) :=
        { toFun := fun e => e.trans e0.symm
          invFun := fun σ => σ.trans e0
          left_inv := fun e => Equiv.ext fun r => by simp
          right_inv := fun σ => Equiv.ext fun r => by simp }
      rw [Fintype.card_congr hbij, Fintype.card_perm, Fintype.card_fin]
    rw [← hcardE, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (e : Fin k ≃ { y : Fin n // y ∈ A }) _ r y => decide ((e r).1 = y)) ?_ ?_ ?_ |>.symm
    · intro e _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro r
        have hs : (Finset.univ.filter fun y : Fin n => decide ((e r).1 = y) = true) =
            {(e r).1} := by
          ext y; simp [eq_comm]
        rw [hs, Finset.card_singleton]
      · intro r₁ r₂ hne y ⟨h1, h2⟩
        simp only [decide_eq_true_eq] at h1 h2
        exact hne (e.injective (Subtype.ext (h1.trans h2.symm)))
      · intro y
        simp only [decide_eq_true_eq]
        constructor
        · intro hy
          exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
        · rintro ⟨r, rfl⟩
          exact (e r).2
    · intro e₁ _ e₂ _ heq
      refine Equiv.ext fun r => Subtype.ext ?_
      have h := congrFun (congrFun heq r) (e₁ r).1
      simp only [decide_true] at h
      exact (of_decide_eq_true h.symm).symm
    · intro f hf
      obtain ⟨h1, hdisj, hcov⟩ := (Finset.mem_filter.mp hf).2
      have huniq : ∀ r : Fin k, ∃! y : Fin n, f r y = true := by
        intro r
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (h1 r)
        refine ⟨y, ?_, fun y' hy' => ?_⟩
        · have : y ∈ Finset.univ.filter fun z : Fin n => f r z = true := by
            rw [hy]; exact Finset.mem_singleton_self y
          exact (Finset.mem_filter.mp this).2
        · have : y' ∈ ({y} : Finset (Fin n)) := by
            rw [← hy]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y', hy'⟩
          exact Finset.mem_singleton.mp this
      let toF : Fin k → { y : Fin n // y ∈ A } := fun r =>
        ⟨Classical.choose (huniq r),
         (hcov _).mpr ⟨r, (Classical.choose_spec (huniq r)).1⟩⟩
      have hinj : Function.Injective toF := by
        intro r₁ r₂ heq
        by_contra hne
        have hval : (toF r₁).1 = (toF r₂).1 := congrArg Subtype.val heq
        have h1t : f r₁ (toF r₁).1 = true := (Classical.choose_spec (huniq r₁)).1
        have h2t : f r₂ (toF r₁).1 = true := hval ▸ (Classical.choose_spec (huniq r₂)).1
        exact hdisj r₁ r₂ hne (toF r₁).1 ⟨h1t, h2t⟩
      have hcardEq : Fintype.card (Fin k) = Fintype.card { y : Fin n // y ∈ A } := by
        rw [Fintype.card_fin, Fintype.card_coe, hcard]
      let e : Fin k ≃ { y : Fin n // y ∈ A } :=
        Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcardEq⟩)
      refine ⟨e, Finset.mem_univ _, ?_⟩
      funext r y
      by_cases hy : (e r).1 = y
      · subst hy
        have ht : f r (e r).1 = true := (Classical.choose_spec (huniq r)).1
        simp [ht]
      · have hf' : f r y = false := by
          cases hv : f r y
          · rfl
          · exfalso
            exact hy ((Classical.choose_spec (huniq r)).2 y hv).symm
        simp [hy, hf']
  · simp only [hcard, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨h1, hdisj, hcov⟩ := (Finset.mem_filter.mp hf).2
    have hunion : A = Finset.univ.biUnion (fun r : Fin k =>
        Finset.univ.filter fun y : Fin n => f r y = true) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hcov y
    have hpw : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun r => Finset.univ.filter fun y : Fin n => f r y = true) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hdisj r₁ r₂ hne y ⟨(Finset.mem_filter.mp hy₁).2, (Finset.mem_filter.mp hy₂).2⟩
    have hAcard : A.card = k := by
      rw [hunion, Finset.card_biUnion hpw]
      simp [h1]
    exact hcard hAcard

/-- Auxiliary universal `FO²` axioms for Kuželka's `∀ x, ∃^{=k} y, B_{j₀}(x, y)` reduction:
`F_0, ..., F_{k-1}` are pairwise disjoint and partition `B_{j₀}`. -/
def eqKUnivMatrix {u b : ℕ} (ψ : FO2Matrix u b) (j₀ : Fin b) (k : ℕ) : FO2Matrix u (b + k) :=
  .and (liftBinaryMatrix k ψ)
    (.and
      (FO2Matrix.bigAnd fun r₁ : Fin k =>
        FO2Matrix.bigAnd fun r₂ : Fin k =>
          if r₁ = r₂ then .tt
          else .neg (.and (.bAtomXY (Fin.natAdd b r₁)) (.bAtomXY (Fin.natAdd b r₂))))
      (.iff (.bAtomXY (Fin.castAdd k j₀))
        (bigOrMatrix fun r : Fin k => .bAtomXY (Fin.natAdd b r))))

/-- Auxiliary existential `FO²` witnesses for Kuželka's `∀ x, ∃^{=k} y, B_{j₀}(x, y)` reduction:
keeps the `m` original existential conjuncts `χ` and adds `∀ x, ∃ y, F_r(x, y)` for `r : Fin k`. -/
def eqKExMatrices {u b m : ℕ} (χ : Fin m → FO2Matrix u b) (k : ℕ) :
    Fin (m + k) → FO2Matrix u (b + k) :=
  Fin.addCases (fun r => liftBinaryMatrix k (χ r)) (fun r => .bAtomXY (Fin.natAdd b r))

/-- Symmetric weights for the `∃^{=k}` reduction: original weights `wt`, neutral `(1, 1)` on `F_r`. -/
def eqKSymWeight {u b : ℕ} (wt : FO2SymWeight u b ℚ) (k : ℕ) : FO2SymWeight u (b + k) ℚ where
  uPos := wt.uPos
  uNeg := wt.uNeg
  bPos := Fin.addCases wt.bPos (fun _ => (1 : ℚ))
  bNeg := Fin.addCases wt.bNeg (fun _ => (1 : ℚ))

/-- Exponent weights for the `∃^{=k}` reduction: exponent `1` on true `F_r(x, y)` atoms, `0`
elsewhere. -/
def eqKExpWeight (u b k : ℕ) : FO2ExpWeight u (b + k) where
  uPosExp _ := 0
  uNegExp _ := 0
  bPosExp := Fin.addCases (fun _ => 0) (fun _ => 1)
  bNegExp _ := 0

/-- Exact `k!^n` overcounting fiber count for `k`-functional partitions of `B_{j₀}` across all
`n` domain elements. -/
theorem card_k_functional_partitions {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b) (k : ℕ) :
    (Finset.univ.filter fun F : Fin k → Fin n → Fin n → Bool =>
      (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
      (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) ∧
      (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) ∧
      (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0) = k * n).card =
      if ∀ x : Fin n, outDeg W j₀ x = k then (k !) ^ n else 0 := by
  classical
  have hcond : ∀ F : Fin k → Fin n → Fin n → Bool,
      ((∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
       (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) ∧
       (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) ∧
       (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0) = k * n) ↔
      ∀ x : Fin n,
        (∀ r : Fin k, (Finset.univ.filter fun y : Fin n => F r x y = true).card = 1) ∧
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
        (∀ y : Fin n, y ∈ (Finset.univ.filter fun y' : Fin n => W.bVal j₀ x y' = true) ↔
          ∃ r : Fin k, F r x y = true) := by
    intro F
    constructor
    · rintro ⟨hdisj, hcov, hex, hsum⟩
      have hge : ∀ r : Fin k, ∀ x : Fin n,
          1 ≤ (Finset.univ.filter fun y : Fin n => F r x y = true).card := by
        intro r x
        obtain ⟨y, hy⟩ := hex r x
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      have hsum' : ∑ p : Fin k × Fin n,
          (Finset.univ.filter fun y : Fin n => F p.1 p.2 y = true).card =
          ∑ _p : Fin k × Fin n, (1 : ℕ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.card_filter]
        rw [hsum]
        simp
      have heq1 := (Finset.sum_eq_sum_iff_of_le (fun p _ => hge p.1 p.2)).mp hsum'.symm
      intro x
      refine ⟨fun r => (heq1 (r, x) (Finset.mem_univ _)).symm,
        fun r₁ r₂ hne y => hdisj r₁ r₂ hne x y,
        fun y => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcov x y⟩
    · intro hall
      refine ⟨fun r₁ r₂ hne x y => (hall x).2.1 r₁ r₂ hne y,
        fun x y => by simpa using (hall x).2.2 y,
        fun r x => ?_, ?_⟩
      · have hpos : 0 < (Finset.univ.filter fun y : Fin n => F r x y = true).card := by
          rw [(hall x).1 r]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        exact ⟨y, (Finset.mem_filter.mp hy).2⟩
      · have hinner : ∀ r : Fin k, ∀ x : Fin n,
            (∑ y : Fin n, if F r x y = true then 1 else 0) = 1 := by
          intro r x
          rw [← Finset.card_filter]
          exact (hall x).1 r
        simp [hinner]
  let eFlip : (Fin k → Fin n → Fin n → Bool) ≃ (Fin n → Fin k → Fin n → Bool) :=
    { toFun := fun F x r y => F r x y
      invFun := fun G r x y => G x r y
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let RowSet : Fin n → Finset (Fin k → Fin n → Bool) := fun x =>
    Finset.univ.filter fun f : Fin k → Fin n → Bool =>
      (∀ r : Fin k, (Finset.univ.filter fun y : Fin n => f r y = true).card = 1) ∧
      (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (f r₁ y = true ∧ f r₂ y = true)) ∧
      (∀ y : Fin n, y ∈ (Finset.univ.filter fun y' : Fin n => W.bVal j₀ x y' = true) ↔
        ∃ r : Fin k, f r y = true)
  have hbij :
      (Finset.univ.filter fun F : Fin k → Fin n → Fin n → Bool =>
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
        (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) ∧
        (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) ∧
        (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0) = k * n).card =
      (Fintype.piFinset RowSet).card := by
    refine Finset.card_bij (fun F _ => eFlip F) ?_ ?_ ?_
    · intro F hF
      rw [Fintype.mem_piFinset]
      intro x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond F).mp (Finset.mem_filter.mp hF).2 x⟩
    · intro F₁ _ F₂ _ h; exact eFlip.injective h
    · intro G hG
      refine ⟨eFlip.symm G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond _).mpr ?_⟩, rfl⟩
      intro x
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hG x)).2
  rw [hbij, Fintype.card_piFinset]
  have hrow : ∀ x : Fin n, (RowSet x).card = if outDeg W j₀ x = k then k ! else 0 :=
    fun x => card_single_vertex_k_partitions (Finset.univ.filter fun y : Fin n => W.bVal j₀ x y = true)
  simp_rw [hrow]
  by_cases hdeg : ∀ x : Fin n, outDeg W j₀ x = k
  · simp [hdeg]
  · push Not at hdeg
    obtain ⟨x₀, hx₀⟩ := hdeg
    have hnotAll : ¬ ∀ x : Fin n, outDeg W j₀ x = k := fun hall => hx₀ (hall x₀)
    rw [Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])]
    simp [hnotAll]

/-- **Kuželka (2021) `C²` Exact-Counting Domain Liftability (`kuzelka_c2_eq_k_domain_liftable`,
Kuželka *JAIR* 70:1281–1307, Theorem 2):**
For any Scott-normal-form `FO²` sentence `(ψ, χ)`, binary relation `B_{j₀}`, and exact count `k`,
the `C²` WFOMC `wfomcC2EqK n ψ χ j₀ k wt` is recovered identically by `k * n ^ 2 + k * n + 1`
scalar evaluations of the polynomial-time `FO²` cell-partition algorithm on fixed vocabulary
`(u, b + k)` (divided by `(k!) ^ n`), proving polynomial-time domain liftability. -/
theorem kuzelka_c2_eq_k_domain_liftable (n : ℕ) {u b m : ℕ}
    (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (j₀ : Fin b) (k : ℕ)
    (wt : FO2SymWeight u b ℚ) :
    let D := k * n * n + k * n
    let target : Fin (D + 1) := ⟨k * n, by omega⟩
    wfomcC2EqK n ψ χ j₀ k wt =
      (((k ! : ℚ) ^ n)⁻¹) *
        solveInterpCoeffRat (natRatNodes D)
          (fun i => wfomcFO2Scott n (eqKUnivMatrix ψ j₀ k) (eqKExMatrices χ k)
            (evalPolyWeight (eqKSymWeight wt k) (eqKExpWeight u b k) (natRatNodes D i)))
          target.val := by
  intro D target
  have hExp : ∀ (W : FO2World n u b) (F : Fin k → Fin n → Fin n → Bool),
      worldExp (eqKExpWeight u b k) (combineBinaryWorld W F) =
        ∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0 := by
    intro W F
    unfold worldExp eqKExpWeight combineBinaryWorld
    simp only [ite_self, Finset.sum_const_zero, zero_add]
    rw [Fin.sum_univ_add]
    have hleft : ∑ j : Fin b, ∑ x : Fin n, ∑ y : Fin n,
        (if Fin.addCases (motive := fun _ => Fin n → Fin n → Bool) W.bVal F (Fin.castAdd k j) x y = true
         then Fin.addCases (motive := fun _ => ℕ) (fun _ => 0) (fun _ => 1) (Fin.castAdd k j)
         else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      simp
    have hright : ∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n,
        (if Fin.addCases (motive := fun _ => Fin n → Fin n → Bool) W.bVal F (Fin.natAdd b r) x y = true
         then Fin.addCases (motive := fun _ => ℕ) (fun _ => 0) (fun _ => 1) (Fin.natAdd b r)
         else 0) =
        ∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [hleft, zero_add, hright]
  have hD : ∀ W' : FO2World n u (b + k), worldExp (eqKExpWeight u b k) W' ≤ D := by
    intro W'
    have hW' : combineBinaryWorld (fo2WorldBinaryEquiv n u b k W').1
        (fo2WorldBinaryEquiv n u b k W').2 = W' :=
      (fo2WorldBinaryEquiv n u b k).left_inv W'
    rw [← hW', hExp]
    have hle : (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n,
        if (fo2WorldBinaryEquiv n u b k W').2 r x y then 1 else 0) ≤ k * n * n := by
      calc ∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n,
            (if (fo2WorldBinaryEquiv n u b k W').2 r x y then 1 else 0)
          ≤ ∑ _r : Fin k, ∑ _x : Fin n, ∑ _y : Fin n, (1 : ℕ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = k * n * n := by simp [mul_assoc]
    omega
  rw [kuzelka_poly_interpolation_recovery n (eqKUnivMatrix ψ j₀ k) (eqKExMatrices χ k)
    (eqKSymWeight wt k) (eqKExpWeight u b k) D hD target]
  have hwt : ∀ (W : FO2World n u b) (F : Fin k → Fin n → Fin n → Bool),
      fo2WorldWeight (eqKSymWeight wt k) (combineBinaryWorld W F) = fo2WorldWeight wt W := by
    intro W F
    unfold fo2WorldWeight eqKSymWeight combineBinaryWorld
    rw [Fin.prod_univ_add]
    have h1 : (∏ j : Fin b, ∏ x : Fin n, ∏ y : Fin n,
        if Fin.addCases (motive := fun _ => Fin n → Fin n → Bool) W.bVal F (Fin.castAdd k j) x y
        then Fin.addCases (motive := fun _ => ℚ) wt.bPos (fun _ => 1) (Fin.castAdd k j)
        else Fin.addCases (motive := fun _ => ℚ) wt.bNeg (fun _ => 1) (Fin.castAdd k j)) =
        ∏ j : Fin b, ∏ x : Fin n, ∏ y : Fin n, if W.bVal j x y then wt.bPos j else wt.bNeg j := by
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun x _ =>
        Finset.prod_congr rfl fun y _ => ?_
      simp
    have h2 : (∏ r : Fin k, ∏ x : Fin n, ∏ y : Fin n,
        if Fin.addCases (motive := fun _ => Fin n → Fin n → Bool) W.bVal F (Fin.natAdd b r) x y
        then Fin.addCases (motive := fun _ => ℚ) wt.bPos (fun _ => 1) (Fin.natAdd b r)
        else Fin.addCases (motive := fun _ => ℚ) wt.bNeg (fun _ => 1) (Fin.natAdd b r)) = 1 := by
      refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun x _ =>
        Finset.prod_eq_one fun y _ => ?_
      simp
    rw [h1, h2, mul_one]
  have hsat : ∀ (W : FO2World n u b) (F : Fin k → Fin n → Fin n → Bool),
      (((∀ x y : Fin n, (eqKUnivMatrix ψ j₀ k).eval (combineBinaryWorld W F) x y = true) ∧
        (∀ r : Fin (m + k), ∀ x : Fin n, ∃ y : Fin n,
          (eqKExMatrices χ k r).eval (combineBinaryWorld W F) x y = true)) ∧
       worldExp (eqKExpWeight u b k) (combineBinaryWorld W F) = k * n) ↔
      (((∀ x y : Fin n, ψ.eval W x y = true) ∧
        (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
       ((∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
        (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) ∧
        (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) ∧
        (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0) = k * n)) := by
    intro W F
    rw [hExp]
    have hu_iff :
        (∀ x y : Fin n, (eqKUnivMatrix ψ j₀ k).eval (combineBinaryWorld W F) x y = true) ↔
        (∀ x y : Fin n, ψ.eval W x y = true) ∧
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
        (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) := by
      have hxy : ∀ x y : Fin n,
          (eqKUnivMatrix ψ j₀ k).eval (combineBinaryWorld W F) x y = true ↔
          ψ.eval W x y = true ∧
          (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
          (W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) := by
        intro x y
        unfold eqKUnivMatrix
        simp only [FO2Matrix.eval, Bool.and_eq_true, eval_liftBinaryMatrix,
          FO2Matrix.eval_bigAnd]
        refine and_congr Iff.rfl (and_congr ?_ ?_)
        · constructor
          · intro h r₁ r₂ hne ⟨h1, h2⟩
            have h' := h r₁ r₂
            simp [hne, FO2Matrix.eval, combineBinaryWorld, h1, h2] at h'
          · intro h r₁ r₂
            by_cases hne : r₁ = r₂
            · simp [hne, FO2Matrix.eval]
            · simp only [hne, ↓reduceIte, FO2Matrix.eval, combineBinaryWorld, Fin.addCases_right]
              cases h1 : F r₁ x y <;> cases h2 : F r₂ x y
              · rfl
              · rfl
              · rfl
              · exact False.elim (h r₁ r₂ hne ⟨h1, h2⟩)
        · simp only [combineBinaryWorld, Fin.addCases_left, decide_eq_true_eq]
          constructor
          · intro heq
            constructor
            · intro hW
              have hOr : (bigOrMatrix fun r : Fin k => FO2Matrix.bAtomXY (Fin.natAdd b r)).eval
                  (combineBinaryWorld W F) x y = true := heq.symm.trans hW
              obtain ⟨r, hr⟩ := (eval_bigOrMatrix _ _ _ _).mp hOr
              exact ⟨r, by simpa [FO2Matrix.eval, combineBinaryWorld] using hr⟩
            · rintro ⟨r, hr⟩
              have hOr : (bigOrMatrix fun r : Fin k => FO2Matrix.bAtomXY (Fin.natAdd b r)).eval
                  (combineBinaryWorld W F) x y = true :=
                (eval_bigOrMatrix _ _ _ _).mpr
                  ⟨r, by simpa [FO2Matrix.eval, combineBinaryWorld] using hr⟩
              exact heq.trans hOr
          · intro hiff
            cases hW : W.bVal j₀ x y
            · symm
              cases hOr : (bigOrMatrix fun r : Fin k =>
                  FO2Matrix.bAtomXY (Fin.natAdd b r)).eval (combineBinaryWorld W F) x y
              · exact hOr
              · obtain ⟨r, hr⟩ := (eval_bigOrMatrix _ _ _ _).mp hOr
                have hr' : F r x y = true := by
                  simpa [FO2Matrix.eval, combineBinaryWorld] using hr
                have := hiff.mpr ⟨r, hr'⟩
                rw [hW] at this; cases this
            · symm
              obtain ⟨r, hr⟩ := hiff.mp hW
              exact (eval_bigOrMatrix _ _ _ _).mpr
                ⟨r, by simpa [FO2Matrix.eval, combineBinaryWorld] using hr⟩
      simp_rw [hxy]
      constructor
      · intro h
        exact ⟨fun x y => (h x y).1, fun r₁ r₂ hne x y => (h x y).2.1 r₁ r₂ hne,
          fun x y => (h x y).2.2⟩
      · rintro ⟨h1, h2, h3⟩ x y
        exact ⟨h1 x y, fun r₁ r₂ hne => h2 r₁ r₂ hne x y, h3 x y⟩
    have hex_iff :
        (∀ r : Fin (m + k), ∀ x : Fin n, ∃ y : Fin n,
          (eqKExMatrices χ k r).eval (combineBinaryWorld W F) x y = true) ↔
        (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true) ∧
        (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) := by
      rw [Fin.forall_fin_add]
      refine and_congr (forall_congr' fun r => forall_congr' fun x => exists_congr fun y => ?_)
        (forall_congr' fun r => forall_congr' fun x => exists_congr fun y => ?_)
      · simp [eqKExMatrices, eval_liftBinaryMatrix]
      · simp [eqKExMatrices, FO2Matrix.eval, combineBinaryWorld]
    rw [hu_iff, hex_iff]
    tauto
  rw [Fintype.sum_equiv (fo2WorldBinaryEquiv n u b k) _ (fun p =>
      if (((∀ x y : Fin n, (eqKUnivMatrix ψ j₀ k).eval (combineBinaryWorld p.1 p.2) x y = true) ∧
           (∀ r : Fin (m + k), ∀ x : Fin n, ∃ y : Fin n,
             (eqKExMatrices χ k r).eval (combineBinaryWorld p.1 p.2) x y = true)) ∧
          worldExp (eqKExpWeight u b k) (combineBinaryWorld p.1 p.2) = k * n)
      then fo2WorldWeight (eqKSymWeight wt k) (combineBinaryWorld p.1 p.2) else 0)
    (fun W' => by
      have hW' : combineBinaryWorld (fo2WorldBinaryEquiv n u b k W').1
          (fo2WorldBinaryEquiv n u b k W').2 = W' :=
        (fo2WorldBinaryEquiv n u b k).left_inv W'
      simp only [hW', target])]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  unfold wfomcC2EqK
  refine Finset.sum_congr rfl fun W _ => ?_
  have hinner :
      (∑ F : Fin k → Fin n → Fin n → Bool,
        if (((∀ x y : Fin n, (eqKUnivMatrix ψ j₀ k).eval (combineBinaryWorld W F) x y = true) ∧
             (∀ r : Fin (m + k), ∀ x : Fin n, ∃ y : Fin n,
               (eqKExMatrices χ k r).eval (combineBinaryWorld W F) x y = true)) ∧
            worldExp (eqKExpWeight u b k) (combineBinaryWorld W F) = k * n)
        then fo2WorldWeight (eqKSymWeight wt k) (combineBinaryWorld W F) else 0) =
      if ((∀ x y : Fin n, ψ.eval W x y = true) ∧
          (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
         (∀ x : Fin n, outDeg W j₀ x = k)
      then ((k ! : ℚ) ^ n) * fo2WorldWeight wt W else 0 := by
    have hrew : ∀ F : Fin k → Fin n → Fin n → Bool,
        (if (((∀ x y : Fin n, (eqKUnivMatrix ψ j₀ k).eval (combineBinaryWorld W F) x y = true) ∧
              (∀ r : Fin (m + k), ∀ x : Fin n, ∃ y : Fin n,
                (eqKExMatrices χ k r).eval (combineBinaryWorld W F) x y = true)) ∧
             worldExp (eqKExpWeight u b k) (combineBinaryWorld W F) = k * n)
         then fo2WorldWeight (eqKSymWeight wt k) (combineBinaryWorld W F) else 0) =
        if (((∀ x y : Fin n, ψ.eval W x y = true) ∧
             (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
            ((∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
             (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) ∧
             (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) ∧
             (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0) = k * n))
        then fo2WorldWeight wt W else 0 :=
      fun F => if_congr (hsat W F) (hwt W F) rfl
    simp_rw [hrew]
    by_cases hbase : (∀ x y : Fin n, ψ.eval W x y = true) ∧
        (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)
    · have hbaseL : ∀ F : Fin k → Fin n → Fin n → Bool,
          (if (((∀ x y : Fin n, ψ.eval W x y = true) ∧
                (∀ r : Fin m, ∀ x : Fin n, ∃ y : Fin n, (χ r).eval W x y = true)) ∧
               ((∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
                (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) ∧
                (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) ∧
                (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0) = k * n))
           then fo2WorldWeight wt W else 0) =
          if ((∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F r₁ x y = true ∧ F r₂ x y = true)) ∧
              (∀ x y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin k, F r x y = true) ∧
              (∀ r : Fin k, ∀ x : Fin n, ∃ y : Fin n, F r x y = true) ∧
              (∑ r : Fin k, ∑ x : Fin n, ∑ y : Fin n, if F r x y then 1 else 0) = k * n)
          then fo2WorldWeight wt W else 0 :=
        fun F => if_congr (and_iff_right hbase) rfl rfl
      simp_rw [hbaseL]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_k_functional_partitions W j₀ k]
      by_cases hdeg : ∀ x : Fin n, outDeg W j₀ x = k
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hdeg)),
            ite_eq_left_iff.mpr (fun h => False.elim (h ⟨hbase, hdeg⟩))]
        push_cast; rfl
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hdeg h)),
            ite_eq_right_iff.mpr (fun h => False.elim (hdeg h.2))]
        simp
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hbase h.1))]
      refine Finset.sum_eq_zero fun F _ => ite_eq_right_iff.mpr (fun h => False.elim (hbase h.1))
  rw [hinner]
  have hfacNe : ((k ! : ℚ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ hfacNe, one_mul]
  · rw [mul_zero]

/-- **Single-Variable Minimum-Degree Reduction for Bounded-Degree `C²` (`∃^{≤k}` and `∃^{≥k}`,
Kuželka *JAIR* 70:1281–1307, Theorem 3):**
Given a threshold `K : ℕ`, `coverAll : Bool`, and sign `s : ℚ`, the weighted sum over degree-class
assignments `U : Fin K → Fin n → Bool` (pairwise disjoint, optionally covering `Fin n`) and
partial-functional subrelations `F : Fin K × Fin K → Fin n → Fin n → Bool` (with `F (j, r)` active
only for `r < j`, forcing `|F (j, r)| ≥ |U_j|`) restricted to the minimum total exponent
`M * n` (`M = ∑ j : Fin K, j.val`, achieved iff `|F (j, r)| = |U_j|` for every `r < j`) equals:
- `1` iff `∀ x, outDeg W j₀ x < K` (when `coverAll = true, s = 1`, yielding **`∃^{≤ K - 1}`**),
- `1` iff `∀ x, K ≤ outDeg W j₀ x` (when `coverAll = false, s = -1`, yielding **`∃^{≥ K}`**)! -/
theorem kuzelka_degree_filter_local_identity {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b)
    (K : ℕ) (coverAll : Bool) (s : ℚ) :
    let M : ℕ := ∑ j : Fin K, j.val
    (∑ U : Fin K → Fin n → Bool,
      ∑ F : (Fin K × Fin K) → Fin n → Fin n → Bool,
        if (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ x : Fin n, ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
           (coverAll = true → ∀ x : Fin n, ∃ j : Fin K, U j x = true) ∧
           (∀ j r : Fin K, r.val ≥ j.val → ∀ x y : Fin n, F (j, r) x y = false) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x y : Fin n, F (j, r) x y = true → U j x = true) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x : Fin n, U j x = true → ∃ y : Fin n, F (j, r) x y = true) ∧
           (∀ j r₁ r₂ : Fin K, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F (j, r₁) x y = true ∧ F (j, r₂) x y = true)) ∧
           (∀ j : Fin K, ∀ x y : Fin n, U j x = true →
             (W.bVal j₀ x y = true ↔ ∃ r : Fin K, r.val < j.val ∧ F (j, r) x y = true)) ∧
           ((∑ j : Fin K, ∑ x : Fin n, if U j x then 0 else j.val) +
            (∑ p : Fin K × Fin K, ∑ x : Fin n, ∑ y : Fin n,
              if p.2.val < p.1.val ∧ F p x y = true then 1 else 0) = M * n)
        then (∏ j : Fin K, ∏ x : Fin n, if U j x then s * ((j.val ! : ℚ)⁻¹) else 1)
        else 0) =
      ∏ x : Fin n,
        ((if coverAll then (0 : ℚ) else 1) +
         (if outDeg W j₀ x < K then s else 0)) := by
  classical
  intro M
  have hMinExp : ∀ (U : Fin K → Fin n → Bool) (F : (Fin K × Fin K) → Fin n → Fin n → Bool),
      (∀ j r : Fin K, r.val < j.val → ∀ x y : Fin n, F (j, r) x y = true → U j x = true) →
      (∀ j r : Fin K, r.val < j.val → ∀ x : Fin n, U j x = true → ∃ y : Fin n, F (j, r) x y = true) →
      (((∑ j : Fin K, ∑ x : Fin n, if U j x then 0 else j.val) +
        (∑ p : Fin K × Fin K, ∑ x : Fin n, ∑ y : Fin n,
          if p.2.val < p.1.val ∧ F p x y = true then 1 else 0) = M * n) ↔
       (∀ j r : Fin K, r.val < j.val → ∀ x : Fin n,
         (Finset.univ.filter fun y : Fin n => F (j, r) x y = true).card = if U j x then 1 else 0)) := by
    intro U F hsub hex
    have hsplit :
        (∑ j : Fin K, ∑ x : Fin n, if U j x then 0 else j.val) +
        (∑ p : Fin K × Fin K, ∑ x : Fin n, ∑ y : Fin n,
          if p.2.val < p.1.val ∧ F p x y = true then 1 else 0) =
        ∑ j : Fin K, ∑ r : Fin K, ∑ x : Fin n,
          if r.val < j.val then
            (if U j x then (Finset.univ.filter fun y : Fin n => F (j, r) x y = true).card else 1)
          else 0 := by
      have hUterm : ∀ j : Fin K, ∀ x : Fin n,
          (if U j x then 0 else j.val) =
          ∑ r : Fin K, if r.val < j.val then (if U j x then 0 else 1) else 0 := by
        intro j x
        have hcnt : (Finset.univ.filter fun r : Fin K => r.val < j.val).card = j.val := by
          have hbij : (Finset.univ.filter fun r : Fin K => r.val < j.val).card =
              (Finset.univ : Finset (Fin j.val)).card := by
            refine Finset.card_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
              (fun a _ => ⟨⟨a.val, lt_trans a.isLt j.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
          simpa using hbij
        cases U j x
        · simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.card_filter, hcnt]
        · simp
      have hFterm :
          (∑ p : Fin K × Fin K, ∑ x : Fin n, ∑ y : Fin n,
            if p.2.val < p.1.val ∧ F p x y = true then 1 else 0) =
          ∑ j : Fin K, ∑ r : Fin K, ∑ x : Fin n,
            if r.val < j.val then
              (if U j x then (Finset.univ.filter fun y : Fin n => F (j, r) x y = true).card else 0)
            else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun x _ => ?_
        by_cases hlt : r.val < j.val
        · simp only [hlt, true_and, ↓reduceIte]
          cases hUx : U j x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_eq_zero fun y _ => ?_
            cases hFy : F (j, r) x y
            · rfl
            · exfalso
              have := hsub j r hlt x y hFy
              rw [hUx] at this; cases this
          · simp only [↓reduceIte, Finset.card_filter]
        · simp [hlt]
      rw [hFterm]
      have hUsum : (∑ j : Fin K, ∑ x : Fin n, if U j x then 0 else j.val) =
          ∑ j : Fin K, ∑ r : Fin K, ∑ x : Fin n,
            if r.val < j.val then (if U j x then 0 else 1) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hUterm j]
        exact Finset.sum_comm
      rw [hUsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hlt : r.val < j.val <;> cases U j x <;> simp [hlt]
    have hMn : M * n = ∑ j : Fin K, ∑ r : Fin K, ∑ _x : Fin n, if r.val < j.val then 1 else 0 := by
      have hcnt : ∀ j : Fin K, (∑ r : Fin K, if r.val < j.val then 1 else 0) = j.val := by
        intro j
        rw [← Finset.card_filter]
        have hbij : (Finset.univ.filter fun r : Fin K => r.val < j.val).card =
            (Finset.univ : Finset (Fin j.val)).card := by
          refine Finset.card_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun a _ => ⟨⟨a.val, lt_trans a.isLt j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      dsimp only [M]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [← hcnt j]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hsplit, hMn]
    have hge : ∀ j r : Fin K, ∀ x : Fin n,
        (if r.val < j.val then 1 else 0) ≤
        if r.val < j.val then
          (if U j x then (Finset.univ.filter fun y : Fin n => F (j, r) x y = true).card else 1)
        else 0 := by
      intro j r x
      by_cases hlt : r.val < j.val
      · simp only [hlt, ↓reduceIte]
        cases hUx : U j x
        · simp
        · simp only [↓reduceIte]
          obtain ⟨y, hy⟩ := hex j r hlt x hUx
          exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
      · simp [hlt]
    constructor
    · intro heq j r hlt x
      have heq1 := (Finset.sum_eq_sum_iff_of_le (fun j' _ =>
        Finset.sum_le_sum fun r' _ => Finset.sum_le_sum fun x' _ => hge j' r' x')).mp heq.symm
      have heq2 := (Finset.sum_eq_sum_iff_of_le (fun r' _ =>
        Finset.sum_le_sum fun x' _ => hge j r' x')).mp (heq1 j (Finset.mem_univ j))
      have heq3 := (Finset.sum_eq_sum_iff_of_le (fun x' _ => hge j r x')).mp
        (heq2 r (Finset.mem_univ r))
      have hpoint := heq3 x (Finset.mem_univ x)
      simp only [hlt, ↓reduceIte] at hpoint
      cases hUx : U j x
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have := hsub j r hlt x y (Finset.mem_filter.mp hy).2
        rw [hUx] at this; cases this
      · simp only [hUx, ↓reduceIte] at hpoint ⊢
        exact hpoint.symm
    · intro hall
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun x _ => ?_
      by_cases hlt : r.val < j.val
      · have hcard := hall j r hlt x
        cases hUx : U j x <;> simp [hlt, hUx] at hcard ⊢
        exact hcard
      · simp [hlt]
  -- Evaluate the inner sum over `F` for each fixed `U`
  have hinnerU : ∀ U : Fin K → Fin n → Bool,
      (∑ F : (Fin K × Fin K) → Fin n → Fin n → Bool,
        if (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ x : Fin n, ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
           (coverAll = true → ∀ x : Fin n, ∃ j : Fin K, U j x = true) ∧
           (∀ j r : Fin K, r.val ≥ j.val → ∀ x y : Fin n, F (j, r) x y = false) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x y : Fin n, F (j, r) x y = true → U j x = true) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x : Fin n, U j x = true → ∃ y : Fin n, F (j, r) x y = true) ∧
           (∀ j r₁ r₂ : Fin K, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F (j, r₁) x y = true ∧ F (j, r₂) x y = true)) ∧
           (∀ j : Fin K, ∀ x y : Fin n, U j x = true →
             (W.bVal j₀ x y = true ↔ ∃ r : Fin K, r.val < j.val ∧ F (j, r) x y = true)) ∧
           ((∑ j : Fin K, ∑ x : Fin n, if U j x then 0 else j.val) +
            (∑ p : Fin K × Fin K, ∑ x : Fin n, ∑ y : Fin n,
              if p.2.val < p.1.val ∧ F p x y = true then 1 else 0) = M * n)
        then (∏ j : Fin K, ∏ x : Fin n, if U j x then s * ((j.val ! : ℚ)⁻¹) else 1)
        else 0) =
      if (∀ x : Fin n,
            (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
            (coverAll = true → ∃ j : Fin K, U j x = true) ∧
            (∀ j : Fin K, U j x = true → outDeg W j₀ x = j.val))
      then ∏ x : Fin n, ∏ j : Fin K, if U j x then s else 1
      else 0 := by
    intro U
    by_cases hUgood : (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ x : Fin n, ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
        (coverAll = true → ∀ x : Fin n, ∃ j : Fin K, U j x = true)
    · have hEquivF : ∀ F : (Fin K × Fin K) → Fin n → Fin n → Bool,
          ((∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ x : Fin n, ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
           (coverAll = true → ∀ x : Fin n, ∃ j : Fin K, U j x = true) ∧
           (∀ j r : Fin K, r.val ≥ j.val → ∀ x y : Fin n, F (j, r) x y = false) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x y : Fin n, F (j, r) x y = true → U j x = true) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x : Fin n, U j x = true → ∃ y : Fin n, F (j, r) x y = true) ∧
           (∀ j r₁ r₂ : Fin K, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F (j, r₁) x y = true ∧ F (j, r₂) x y = true)) ∧
           (∀ j : Fin K, ∀ x y : Fin n, U j x = true →
             (W.bVal j₀ x y = true ↔ ∃ r : Fin K, r.val < j.val ∧ F (j, r) x y = true)) ∧
           ((∑ j : Fin K, ∑ x : Fin n, if U j x then 0 else j.val) +
            (∑ p : Fin K × Fin K, ∑ x : Fin n, ∑ y : Fin n,
              if p.2.val < p.1.val ∧ F p x y = true then 1 else 0) = M * n)) ↔
          ∀ j : Fin K, ∀ x : Fin n,
            (∀ r : Fin K, r.val ≥ j.val → ∀ y : Fin n, F (j, r) x y = false) ∧
            (U j x = false → ∀ r : Fin K, ∀ y : Fin n, F (j, r) x y = false) ∧
            (U j x = true →
              (∀ r : Fin K, r.val < j.val →
                (Finset.univ.filter fun y : Fin n => F (j, r) x y = true).card = 1) ∧
              (∀ r₁ r₂ : Fin K, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (F (j, r₁) x y = true ∧ F (j, r₂) x y = true)) ∧
              (∀ y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin K, r.val < j.val ∧ F (j, r) x y = true)) := by
        intro F
        constructor
        · rintro ⟨_, _, hge, hsub, hex, hdisj, hcov, hexp⟩
          have hcard1 := (hMinExp U F hsub hex).mp hexp
          intro j x
          refine ⟨fun r hr y => hge j r hr x y, fun hUf r y => ?_, fun hUt => ?_⟩
          · by_cases hlt : r.val < j.val
            · cases hFy : F (j, r) x y
              · rfl
              · exfalso; have := hsub j r hlt x y hFy; rw [hUf] at this; cases this
            · exact hge j r (Nat.le_of_not_lt hlt) x y
          · refine ⟨fun r hlt => by simpa [hUt] using hcard1 j r hlt x,
              fun r₁ r₂ hne y => hdisj j r₁ r₂ hne x y,
              fun y => hcov j x y hUt⟩
        · intro hall
          have hsub : ∀ j r : Fin K, r.val < j.val → ∀ x y : Fin n, F (j, r) x y = true → U j x = true := by
            intro j r _ x y hFy
            cases hUx : U j x
            · exfalso; have := (hall j x).2.1 hUx r y; rw [hFy] at this; cases this
            · rfl
          have hex : ∀ j r : Fin K, r.val < j.val → ∀ x : Fin n, U j x = true → ∃ y : Fin n, F (j, r) x y = true := by
            intro j r hlt x hUt
            have hpos : 0 < (Finset.univ.filter fun y : Fin n => F (j, r) x y = true).card := by
              rw [(hall j x).2.2 hUt |>.1 r hlt]; omega
            obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
            exact ⟨y, (Finset.mem_filter.mp hy).2⟩
          refine ⟨hUgood.1, hUgood.2, fun j r hr x y => (hall j x).1 r hr y,
            hsub, hex, fun j r₁ r₂ hne x y => ?_,
            fun j x y hUt => (hall j x).2.2 hUt |>.2.2 y,
            (hMinExp U F hsub hex).mpr fun j r hlt x => ?_⟩
          · cases hUx : U j x
            · intro ⟨h1, _⟩; have := (hall j x).2.1 hUx r₁ y; rw [h1] at this; cases this
            · exact (hall j x).2.2 hUx |>.2.1 r₁ r₂ hne y
          · cases hUx : U j x
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero,
                Finset.eq_empty_iff_forall_notMem]
              intro y hy; have := (hall j x).2.1 hUx r y; rw [(Finset.mem_filter.mp hy).2] at this; cases this
            · simp only [↓reduceIte]
              exact (hall j x).2.2 hUx |>.1 r hlt
      simp_rw [hEquivF]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      -- Count valid `F` via product over `(j, x)`
      let eF : ((Fin K × Fin K) → Fin n → Fin n → Bool) ≃
          ((Fin K × Fin n) → (Fin K → Fin n → Bool)) :=
        { toFun := fun F p r y => F (p.1, r) p.2 y
          invFun := fun G q x y => G (q.1, x) q.2 y
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let CellF : (Fin K × Fin n) → Finset (Fin K → Fin n → Bool) := fun p =>
        Finset.univ.filter fun f : Fin K → Fin n → Bool =>
          (∀ r : Fin K, r.val ≥ p.1.val → ∀ y : Fin n, f r y = false) ∧
          (U p.1 p.2 = false → ∀ r : Fin K, ∀ y : Fin n, f r y = false) ∧
          (U p.1 p.2 = true →
            (∀ r : Fin K, r.val < p.1.val →
              (Finset.univ.filter fun y : Fin n => f r y = true).card = 1) ∧
            (∀ r₁ r₂ : Fin K, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (f r₁ y = true ∧ f r₂ y = true)) ∧
            (∀ y : Fin n, W.bVal j₀ p.2 y = true ↔ ∃ r : Fin K, r.val < p.1.val ∧ f r y = true))
      have hcardF :
          (Finset.univ.filter fun F : (Fin K × Fin K) → Fin n → Fin n → Bool =>
            ∀ j : Fin K, ∀ x : Fin n,
              (∀ r : Fin K, r.val ≥ j.val → ∀ y : Fin n, F (j, r) x y = false) ∧
              (U j x = false → ∀ r : Fin K, ∀ y : Fin n, F (j, r) x y = false) ∧
              (U j x = true →
                (∀ r : Fin K, r.val < j.val →
                  (Finset.univ.filter fun y : Fin n => F (j, r) x y = true).card = 1) ∧
                (∀ r₁ r₂ : Fin K, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (F (j, r₁) x y = true ∧ F (j, r₂) x y = true)) ∧
                (∀ y : Fin n, W.bVal j₀ x y = true ↔ ∃ r : Fin K, r.val < j.val ∧ F (j, r) x y = true))).card =
          ∏ p : Fin K × Fin n, (CellF p).card := by
        rw [← Fintype.card_piFinset]
        refine Finset.card_bij (fun F _ => eF F) ?_ ?_ ?_
        · intro F hF
          rw [Fintype.mem_piFinset]
          intro p
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2 p.1 p.2⟩
        · intro F₁ _ F₂ _ h; exact eF.injective h
        · intro G hG
          refine ⟨eF.symm G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j x =>
            (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hG (j, x))).2⟩, rfl⟩
      have hcellCard : ∀ p : Fin K × Fin n,
          (CellF p).card =
            if U p.1 p.2 = true then (if outDeg W j₀ p.2 = p.1.val then p.1.val ! else 0) else 1 := by
        intro p
        rcases p with ⟨j, x⟩
        cases hUx : U j x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsing : CellF (j, x) = {fun _ _ => false} := by
            ext f
            simp only [CellF, hUx, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Bool.false_eq_true, IsEmpty.forall_iff, and_true, true_implies]
            constructor
            · rintro ⟨_, h0⟩; funext r y; exact h0 r y
            · intro h; subst h; exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
          rw [hsing, Finset.card_singleton]
        · simp only [↓reduceIte]
          have hbij : (CellF (j, x)).card =
              (Finset.univ.filter fun f : Fin j.val → Fin n → Bool =>
                (∀ r : Fin j.val, (Finset.univ.filter fun y : Fin n => f r y = true).card = 1) ∧
                (∀ r₁ r₂ : Fin j.val, r₁ ≠ r₂ → ∀ y : Fin n, ¬ (f r₁ y = true ∧ f r₂ y = true)) ∧
                (∀ y : Fin n, y ∈ (Finset.univ.filter fun y' : Fin n => W.bVal j₀ x y' = true) ↔
                  ∃ r : Fin j.val, f r y = true)).card := by
            refine Finset.card_bij
              (fun f _ (r : Fin j.val) y => f ⟨r.val, lt_trans r.isLt j.isLt⟩ y) ?_ ?_ ?_
            · intro f hf
              obtain ⟨_, _, ht⟩ := (Finset.mem_filter.mp hf).2
              obtain ⟨h1, hdisj, hcov⟩ := ht hUx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun r => h1 ⟨r.val, lt_trans r.isLt j.isLt⟩ r.isLt,
                fun r₁ r₂ hne y => hdisj ⟨r₁.val, lt_trans r₁.isLt j.isLt⟩
                  ⟨r₂.val, lt_trans r₂.isLt j.isLt⟩
                  (fun h => hne (Fin.ext (Fin.mk.inj h))) y,
                fun y => ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hcov y]
              constructor
              · rintro ⟨r, hlt, hr⟩; exact ⟨⟨r.val, hlt⟩, hr⟩
              · rintro ⟨r, hr⟩; exact ⟨⟨r.val, lt_trans r.isLt j.isLt⟩, r.isLt, hr⟩
            · intro f₁ hf₁ f₂ hf₂ heq
              obtain ⟨hge1, _, _⟩ := (Finset.mem_filter.mp hf₁).2
              obtain ⟨hge2, _, _⟩ := (Finset.mem_filter.mp hf₂).2
              funext r y
              by_cases hlt : r.val < j.val
              · exact congrFun (congrFun heq ⟨r.val, hlt⟩) y
              · rw [hge1 r (Nat.le_of_not_lt hlt) y, hge2 r (Nat.le_of_not_lt hlt) y]
            · intro g hg
              obtain ⟨h1, hdisj, hcov⟩ := (Finset.mem_filter.mp hg).2
              let f : Fin K → Fin n → Bool := fun r y =>
                if hlt : r.val < j.val then g ⟨r.val, hlt⟩ y else false
              have hf_lt : ∀ (r : Fin K) (hlt : r.val < j.val) (y : Fin n),
                  f r y = g ⟨r.val, hlt⟩ y := fun r hlt y => by
                dsimp only [f]
                simp only [hlt, ↓reduceDIte]
              have hf_ge : ∀ (r : Fin K) (hge : r.val ≥ j.val) (y : Fin n),
                  f r y = false := fun r hge y => by
                dsimp only [f]
                have hnot : ¬ (r.val < j.val) := by omega
                simp only [hnot, ↓reduceDIte]
              refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
              · exact hf_ge
              · intro hfalse; rw [hUx] at hfalse; cases hfalse
              · intro _
                refine ⟨fun r hlt => by simp_rw [hf_lt r hlt]; exact h1 ⟨r.val, hlt⟩,
                  fun r₁ r₂ hne y ⟨ha, hb⟩ => ?_, fun y => ?_⟩
                · by_cases h1lt : r₁.val < j.val
                  · by_cases h2lt : r₂.val < j.val
                    · rw [hf_lt r₁ h1lt y] at ha
                      rw [hf_lt r₂ h2lt y] at hb
                      exact hdisj ⟨r₁.val, h1lt⟩ ⟨r₂.val, h2lt⟩
                        (fun h => hne (Fin.ext (Fin.mk.inj h))) y ⟨ha, hb⟩
                    · rw [hf_ge r₂ (Nat.le_of_not_lt h2lt) y] at hb; cases hb
                  · rw [hf_ge r₁ (Nat.le_of_not_lt h1lt) y] at ha; cases ha
                · have hc := hcov y
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                  rw [hc]
                  constructor
                  · rintro ⟨r, hr⟩
                    refine ⟨⟨r.val, lt_trans r.isLt j.isLt⟩, r.isLt, ?_⟩
                    rw [hf_lt _ r.isLt y]; exact hr
                  · rintro ⟨r, hlt, hr⟩
                    rw [hf_lt r hlt y] at hr
                    exact ⟨⟨r.val, hlt⟩, hr⟩
              · funext r y; exact hf_lt ⟨r.val, lt_trans r.isLt j.isLt⟩ r.isLt y
          rw [hbij]
          exact card_single_vertex_k_partitions
            (Finset.univ.filter fun y : Fin n => W.bVal j₀ x y = true)
      rw [hcardF]
      simp_rw [hcellCard]
      rw [Fintype.prod_prod_type]
      push_cast
      rw [← Finset.prod_mul_distrib]
      have hpoint :
          (∏ j : Fin K,
            (∏ x : Fin n,
              if U j x = true then (if outDeg W j₀ x = j.val then (j.val ! : ℚ) else 0) else 1) *
            (∏ x : Fin n, if U j x = true then s * ((j.val ! : ℚ)⁻¹) else 1)) =
          ∏ x : Fin n, ∏ j : Fin K,
            if U j x = true then (if outDeg W j₀ x = j.val then s else 0) else 1 := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        cases U j x
        · simp
        · by_cases hd : outDeg W j₀ x = j.val
          · have hne : (j.val ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
            simp only [hd, ↓reduceIte]
            field_simp [hne]
          · simp [hd]
      rw [hpoint]
      by_cases hdeg : ∀ x : Fin n, ∀ j : Fin K, U j x = true → outDeg W j₀ x = j.val
      · have hallU : ∀ x : Fin n,
            (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
            (coverAll = true → ∃ j : Fin K, U j x = true) ∧
            (∀ j : Fin K, U j x = true → outDeg W j₀ x = j.val) :=
          fun x => ⟨fun j₁ j₂ hne => hUgood.1 j₁ j₂ hne x, fun hc => hUgood.2 hc x, hdeg x⟩
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hallU))]
        refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun j _ => ?_
        cases hUx : U j x
        · simp
        · simp [hdeg x j hUx]
      · push Not at hdeg
        obtain ⟨x₀, j₁, hU1, hne1⟩ := hdeg
        have hnotAll : ¬ ∀ x : Fin n,
            (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
            (coverAll = true → ∃ j : Fin K, U j x = true) ∧
            (∀ j : Fin K, U j x = true → outDeg W j₀ x = j.val) :=
          fun hall => hne1 ((hall x₀).2.2 j₁ hU1)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnotAll h))]
        exact Finset.prod_eq_zero (Finset.mem_univ x₀)
          (Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [hU1, hne1]))
    · have hnotAll : ¬ ∀ x : Fin n,
          (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
          (coverAll = true → ∃ j : Fin K, U j x = true) ∧
          (∀ j : Fin K, U j x = true → outDeg W j₀ x = j.val) := by
        intro hall
        exact hUgood ⟨fun j₁ j₂ hne x => (hall x).1 j₁ j₂ hne, fun hc x => (hall x).2.1 hc⟩
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnotAll h))]
      refine Finset.sum_eq_zero fun F _ => ?_
      have hbad : ¬ ((∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ x : Fin n, ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
           (coverAll = true → ∀ x : Fin n, ∃ j : Fin K, U j x = true) ∧
           (∀ j r : Fin K, r.val ≥ j.val → ∀ x y : Fin n, F (j, r) x y = false) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x y : Fin n, F (j, r) x y = true → U j x = true) ∧
           (∀ j r : Fin K, r.val < j.val → ∀ x : Fin n, U j x = true → ∃ y : Fin n, F (j, r) x y = true) ∧
           (∀ j r₁ r₂ : Fin K, r₁ ≠ r₂ → ∀ x y : Fin n, ¬ (F (j, r₁) x y = true ∧ F (j, r₂) x y = true)) ∧
           (∀ j : Fin K, ∀ x y : Fin n, U j x = true →
             (W.bVal j₀ x y = true ↔ ∃ r : Fin K, r.val < j.val ∧ F (j, r) x y = true)) ∧
           ((∑ j : Fin K, ∑ x : Fin n, if U j x then 0 else j.val) +
            (∑ p : Fin K × Fin K, ∑ x : Fin n, ∑ y : Fin n,
              if p.2.val < p.1.val ∧ F p x y = true then 1 else 0) = M * n)) :=
        fun h => hUgood ⟨h.1, h.2.1⟩
      exact ite_eq_right_iff.mpr (fun h => False.elim (hbad h))
  simp_rw [hinnerU]
  -- Factor outer sum over `U` across `x : Fin n`
  let eU : (Fin K → Fin n → Bool) ≃ (Fin n → Fin K → Bool) :=
    { toFun := fun U x j => U j x
      invFun := fun V j x => V x j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv eU _ (fun V : Fin n → Fin K → Bool =>
      ∏ x : Fin n,
        if (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (V x j₁ = true ∧ V x j₂ = true)) ∧
           (coverAll = true → ∃ j : Fin K, V x j = true) ∧
           (∀ j : Fin K, V x j = true → outDeg W j₀ x = j.val)
        then ∏ j : Fin K, if V x j then s else 1
        else 0)
    (fun U => by
      by_cases hall : ∀ x : Fin n,
          (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (U j₁ x = true ∧ U j₂ x = true)) ∧
          (coverAll = true → ∃ j : Fin K, U j x = true) ∧
          (∀ j : Fin K, U j x = true → outDeg W j₀ x = j.val)
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hall))]
        refine Finset.prod_congr rfl fun x _ => ?_
        exact (ite_eq_left_iff.mpr (fun h => False.elim (h (hall x)))).symm
      · obtain ⟨x₀, hx₀⟩ := Classical.not_forall.mp hall
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hall h))]
        exact (Finset.prod_eq_zero (Finset.mem_univ x₀)
          (ite_eq_right_iff.mpr (fun h => False.elim (hx₀ h)))).symm)]
  rw [← Fintype.prod_sum (fun (x : Fin n) (v : Fin K → Bool) =>
        if (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (v j₁ = true ∧ v j₂ = true)) ∧
           (coverAll = true → ∃ j : Fin K, v j = true) ∧
           (∀ j : Fin K, v j = true → outDeg W j₀ x = j.val)
        then ∏ j : Fin K, if v j then s else 1
        else 0)]
  refine Finset.prod_congr rfl fun x _ => ?_
  -- Evaluate the sum over `v : Fin K → Bool` at a single vertex `x`
  let Pgood : (Fin K → Bool) → Prop := fun v =>
    (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ¬ (v j₁ = true ∧ v j₂ = true)) ∧
    (coverAll = true → ∃ j : Fin K, v j = true) ∧
    (∀ j : Fin K, v j = true → outDeg W j₀ x = j.val)
  let vZero : Fin K → Bool := fun _ => false
  by_cases hlt : outDeg W j₀ x < K
  · let jStar : Fin K := ⟨outDeg W j₀ x, hlt⟩
    let vOne : Fin K → Bool := fun j => decide (j = jStar)
    have hvne : vZero ≠ vOne := by
      intro h
      have := congrFun h jStar
      simp [vZero, vOne] at this
    have hOnly : ∀ v : Fin K → Bool, Pgood v → v = vZero ∨ v = vOne := by
      intro v ⟨hdisj, _, hdeg⟩
      by_cases hex : ∃ j : Fin K, v j = true
      · obtain ⟨j, hj⟩ := hex
        have hjEq : j = jStar := Fin.ext (hdeg j hj).symm
        subst hjEq
        right
        funext j'
        by_cases hEq : j' = jStar
        · subst hEq; simp [vOne, hj]
        · cases hv : v j'
          · simp [vOne, hEq]
          · exfalso; exact hdisj j' jStar hEq ⟨hv, hj⟩
      · left
        funext j'
        cases hv : v j'
        · rfl
        · exfalso; exact hex ⟨j', hv⟩
    have hsupp : (Finset.univ.filter fun v : Fin K → Bool => Pgood v) ⊆ {vZero, vOne} := by
      intro v hv
      rcases hOnly v (Finset.mem_filter.mp hv).2 with rfl | rfl <;> simp
    have hsum2 : (∑ v : Fin K → Bool, if Pgood v then ∏ j : Fin K, if v j then s else 1 else 0) =
        (if Pgood vZero then ∏ j : Fin K, if vZero j then s else 1 else 0) +
        (if Pgood vOne then ∏ j : Fin K, if vOne j then s else 1 else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({vZero, vOne} : Finset (Fin K → Bool))) ?_,
          Finset.sum_pair hvne]
      intro v _ hnot
      have hnotP : ¬ Pgood v := by
        intro hp
        have := hsupp (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
        exact hnot this
      simp [hnotP]
    have hPone : Pgood vOne := by
      refine ⟨fun j₁ j₂ hne ⟨h1, h2⟩ => ?_, fun _ => ⟨jStar, by simp [vOne]⟩, fun j hj => ?_⟩
      · simp only [vOne, decide_eq_true_eq] at h1 h2
        exact hne (h1.trans h2.symm)
      · simp only [vOne, decide_eq_true_eq] at hj
        rw [hj]
    have hprodOne : (∏ j : Fin K, if vOne j then s else 1) = s := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jStar)]
      have hrest : ∏ j ∈ Finset.univ.erase jStar, (if vOne j then s else 1) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [vOne, (Finset.mem_erase.mp hj).1]
      rw [hrest, mul_one]; simp [vOne]
    have hprodZero : (∏ j : Fin K, if vZero j then s else 1) = 1 := by simp [vZero]
    rw [hsum2, hprodOne, hprodZero]
    simp only [hlt, ↓reduceIte, hPone]
    by_cases hcov : coverAll = true
    · have hnotZero : ¬ Pgood vZero := by
        intro h
        obtain ⟨j, hj⟩ := h.2.1 hcov
        simp [vZero] at hj
      simp [hcov, hnotZero]
    · have hPzero : Pgood vZero :=
        ⟨fun _ _ _ ⟨h1, _⟩ => Bool.noConfusion h1,
         fun hc => False.elim (hcov hc),
         fun _ h1 => Bool.noConfusion h1⟩
      simp [hcov, hPzero]
  · have hOnly0 : ∀ v : Fin K → Bool, Pgood v → v = vZero := by
      intro v ⟨_, _, hdeg⟩
      funext j
      cases hv : v j
      · rfl
      · exfalso
        have := hdeg j hv
        omega
    have hsum1 : (∑ v : Fin K → Bool, if Pgood v then ∏ j : Fin K, if v j then s else 1 else 0) =
        if Pgood vZero then ∏ j : Fin K, if vZero j then s else 1 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({vZero} : Finset (Fin K → Bool))) ?_,
          Finset.sum_singleton]
      intro v _ hnot
      have hnotP : ¬ Pgood v := fun hp => hnot (Finset.mem_singleton.mpr (hOnly0 v hp))
      simp [hnotP]
    have hprodZero : (∏ j : Fin K, if vZero j then s else 1) = 1 := by simp [vZero]
    rw [hsum1, hprodZero]
    simp only [hlt, ↓reduceIte, add_zero]
    by_cases hcov : coverAll = true
    · have hnotZero : ¬ Pgood vZero := by
        intro h
        obtain ⟨j, hj⟩ := h.2.1 hcov
        simp [vZero] at hj
      simp [hcov, hnotZero]
    · have hPzero : Pgood vZero :=
        ⟨fun _ _ _ ⟨h1, _⟩ => Bool.noConfusion h1,
         fun hc => False.elim (hcov hc),
         fun _ h1 => Bool.noConfusion h1⟩
      simp [hcov, hPzero]

/-- **Kuželka (2021) Corollary — `∃^{≤k}` and `∃^{≥k}` Exact Indicator Recovery:**
Evaluating `kuzelka_degree_filter_local_identity` at `(K = k + 1, coverAll = true, s = 1)` yields
the exact indicator of `∀ x, outDeg W j₀ x ≤ k`, while `(K = k, coverAll = false, s = -1)` yields
the exact indicator of `∀ x, k ≤ outDeg W j₀ x` — completing polynomial-time domain liftability of
all three `C²` counting quantifiers `∃^{=k}`, `∃^{≤k}`, and `∃^{≥k}` via single-variable
polynomial interpolation over fixed vocabulary size independent of `n`. -/
theorem kuzelka_c2_le_and_ge_indicators {n u b : ℕ} (W : FO2World n u b) (j₀ : Fin b) (k : ℕ) :
    ((∏ x : Fin n, ((if (true : Bool) then (0 : ℚ) else 1) +
        if outDeg W j₀ x < k + 1 then (1 : ℚ) else 0)) =
      if ∀ x : Fin n, outDeg W j₀ x ≤ k then (1 : ℚ) else 0) ∧
    ((∏ x : Fin n, ((if (false : Bool) then (0 : ℚ) else 1) +
        if outDeg W j₀ x < k then (-1 : ℚ) else 0)) =
      if ∀ x : Fin n, k ≤ outDeg W j₀ x then (1 : ℚ) else 0) := by
  constructor
  · by_cases hall : ∀ x : Fin n, outDeg W j₀ x ≤ k
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hall))]
      refine Finset.prod_eq_one fun x _ => ?_
      have hlt : outDeg W j₀ x < k + 1 := Nat.lt_succ_of_le (hall x)
      simp [hlt]
    · push Not at hall
      obtain ⟨x₀, hx₀⟩ := hall
      have hnotAll : ¬ ∀ x : Fin n, outDeg W j₀ x ≤ k := fun h => not_le.mpr hx₀ (h x₀)
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnotAll h))]
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      have hnotlt : ¬ outDeg W j₀ x₀ < k + 1 := by omega
      simp [hnotlt]
  · by_cases hall : ∀ x : Fin n, k ≤ outDeg W j₀ x
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hall))]
      refine Finset.prod_eq_one fun x _ => ?_
      have hnotlt : ¬ outDeg W j₀ x < k := not_lt.mpr (hall x)
      simp [hnotlt]
    · push Not at hall
      obtain ⟨x₀, hx₀⟩ := hall
      have hnotAll : ¬ ∀ x : Fin n, k ≤ outDeg W j₀ x := fun h => not_le.mpr hx₀ (h x₀)
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnotAll h))]
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      simp [hx₀]

/-! ## Section 3: BVGS (2015) `FO³` `#P₁`-Hardness of Domain-Lifted FOMC -/

/-- Three-variable relational first-order formula syntax (`FO³`) over variables `Fin 3`,
`u` unary predicates, and `b` binary predicates. -/
inductive FO3Formula (u b : ℕ) : Type
  -- Logical truth `⊤`.
  | tt
  -- Logical falsehood `⊥`.
  | ff
  -- Equality atom `v₁ = v₂`.
  | eq (v₁ v₂ : Fin 3)
  -- Unary relation atom `U_i(v)`.
  | uAtom (i : Fin u) (v : Fin 3)
  -- Binary relation atom `B_j(v₁, v₂)`.
  | bAtom (j : Fin b) (v₁ v₂ : Fin 3)
  -- Negation `¬ φ`.
  | neg (φ : FO3Formula u b)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : FO3Formula u b)
  -- Disjunction `φ ∨ ψ`.
  | or (φ ψ : FO3Formula u b)
  -- Implication `φ → ψ`.
  | imp (φ ψ : FO3Formula u b)
  -- Biconditional `φ ↔ ψ`.
  | iff (φ ψ : FO3Formula u b)
  -- Universal quantification `∀ v, φ`.
  | all (v : Fin 3) (φ : FO3Formula u b)
  -- Existential quantification `∃ v, φ`.
  | ex (v : Fin 3) (φ : FO3Formula u b)
deriving DecidableEq

/-- Finite conjunction of `FO3Formula`s over `Fin m`. -/
def FO3Formula.bigAnd {u b : ℕ} : ∀ {m : ℕ}, (Fin m → FO3Formula u b) → FO3Formula u b
  | 0, _ => .tt
  | _ + 1, fs => .and (fs 0) (FO3Formula.bigAnd fun r => fs r.succ)

/-- Finite disjunction of `FO3Formula`s over `Fin m`. -/
def FO3Formula.bigOr {u b : ℕ} : ∀ {m : ℕ}, (Fin m → FO3Formula u b) → FO3Formula u b
  | 0, _ => .ff
  | _ + 1, fs => .or (fs 0) (FO3Formula.bigOr fun r => fs r.succ)

/-- Decidable evaluation of an `FO3Formula u b` on an `FO2World n u b` under 3-variable
environment `env : Fin 3 → Fin n`. -/
def FO3Formula.eval {n u b : ℕ} : FO3Formula u b → FO2World n u b → (Fin 3 → Fin n) → Bool
  | .tt, _, _ => true
  | .ff, _, _ => false
  | .eq v₁ v₂, _, env => decide (env v₁ = env v₂)
  | .uAtom i v, W, env => W.uVal i (env v)
  | .bAtom j v₁ v₂, W, env => W.bVal j (env v₁) (env v₂)
  | .neg φ, W, env => !(φ.eval W env)
  | .and φ ψ, W, env => φ.eval W env && ψ.eval W env
  | .or φ ψ, W, env => φ.eval W env || ψ.eval W env
  | .imp φ ψ, W, env => !(φ.eval W env) || ψ.eval W env
  | .iff φ ψ, W, env => decide (φ.eval W env = ψ.eval W env)
  | .all v φ, W, env => decide (∀ c : Fin n, φ.eval W (Function.update env v c) = true)
  | .ex v φ, W, env => decide (∃ c : Fin n, φ.eval W (Function.update env v c) = true)

/-- Semantics of `FO3Formula.bigAnd`. -/
theorem FO3Formula.eval_bigAnd {n u b : ℕ} :
    ∀ {m : ℕ} (fs : Fin m → FO3Formula u b) (W : FO2World n u b) (env : Fin 3 → Fin n),
      (FO3Formula.bigAnd fs).eval W env = true ↔ ∀ r : Fin m, (fs r).eval W env = true
  | 0, _, _, _ => by simp [FO3Formula.bigAnd, FO3Formula.eval]
  | _ + 1, fs, W, env => by
    simp only [FO3Formula.bigAnd, FO3Formula.eval, Bool.and_eq_true,
      FO3Formula.eval_bigAnd, Fin.forall_fin_succ]

/-- Semantics of `FO3Formula.bigOr`. -/
theorem FO3Formula.eval_bigOr {n u b : ℕ} :
    ∀ {m : ℕ} (fs : Fin m → FO3Formula u b) (W : FO2World n u b) (env : Fin 3 → Fin n),
      (FO3Formula.bigOr fs).eval W env = true ↔ ∃ r : Fin m, (fs r).eval W env = true
  | 0, _, _, _ => by simp [FO3Formula.bigOr, FO3Formula.eval]
  | _ + 1, fs, W, env => by
    simp only [FO3Formula.bigOr, FO3Formula.eval, Bool.or_eq_true,
      FO3Formula.eval_bigOr, Fin.exists_fin_succ]

/-- Unweighted First-Order Model Count (`FOMC`) of an `FO³` sentence `φ` on domain `Fin n`
(i.e. symmetric `WFOMC` with all weights equal to `1`). -/
def fomcFO3 (n : ℕ) {u b : ℕ} (φ : FO3Formula u b) : ℕ :=
  (Finset.univ.filter fun W : FO2World n u b =>
    ∀ env : Fin 3 → Fin n, φ.eval W env = true).card

/-- Strict linear order predicate on a Boolean binary relation `lt : Fin n → Fin n → Bool`. -/
def IsStrictLinearOrder {n : ℕ} (lt : Fin n → Fin n → Bool) : Prop :=
  (∀ x : Fin n, lt x x = false) ∧
  (∀ x y z : Fin n, lt x y = true → lt y z = true → lt x z = true) ∧
  (∀ x y : Fin n, x ≠ y → lt x y = true ∨ lt y x = true)

/-- **Strict Linear Orders Biject with Permutations (`strictLinearOrder_equiv_perm`):**
Every strict linear order `lt` on `Fin n` is uniquely induced by a permutation
`σ : Equiv.Perm (Fin n)` via `lt x y = decide (σ x < σ y)`. -/
theorem strictLinearOrder_equiv_perm (n : ℕ) :
    Nonempty ({ lt : Fin n → Fin n → Bool // IsStrictLinearOrder lt } ≃ Equiv.Perm (Fin n)) ∧
    ∀ (lt : Fin n → Fin n → Bool), IsStrictLinearOrder lt →
      ∃! σ : Equiv.Perm (Fin n), ∀ x y : Fin n, lt x y = decide (σ x < σ y) := by
  have huniq : ∀ (lt : Fin n → Fin n → Bool), IsStrictLinearOrder lt →
      ∃! σ : Equiv.Perm (Fin n), ∀ x y : Fin n, lt x y = decide (σ x < σ y) := by
    intro lt ⟨hirr, htrans, htot⟩
    let rank : Fin n → ℕ := fun x => (Finset.univ.filter fun y : Fin n => lt y x = true).card
    have hlt_lt : ∀ x y : Fin n, lt x y = true → rank x < rank y := by
      intro x y hxy
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩, ?_⟩
        simp [hirr x]
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          htrans z x y (Finset.mem_filter.mp hz).2 hxy⟩
    have hrank_lt : ∀ x : Fin n, rank x < n := by
      intro x
      have hss : (Finset.univ.filter fun y : Fin n => lt y x = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨x, Finset.mem_univ x, by simp [hirr x]⟩
      simpa using Finset.card_lt_card hss
    let toF : Fin n → Fin n := fun x => ⟨rank x, hrank_lt x⟩
    have hinj : Function.Injective toF := by
      intro x y heq
      by_contra hne
      have hval : rank x = rank y := congrArg Fin.val heq
      rcases htot x y hne with hxy | hyx
      · exact ne_of_lt (hlt_lt x y hxy) hval
      · exact ne_of_gt (hlt_lt y x hyx) hval
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩)
    refine ⟨σ, fun x y => ?_, fun τ hτ => ?_⟩
    · by_cases hxy : lt x y = true
      · have hlt' : σ x < σ y := hlt_lt x y hxy
        simp [hxy, hlt']
      · have hf : lt x y = false := Bool.eq_false_iff.mpr hxy
        by_cases heq : x = y
        · subst heq; simp [hf]
        · rcases htot x y heq with h1 | hyx
          · exact absurd h1 hxy
          · have hgt : σ y < σ x := hlt_lt y x hyx
            have hnot : ¬ (σ x < σ y) := not_lt.mpr (le_of_lt hgt)
            simp [hf, hnot]
    · refine Equiv.ext fun x => Fin.ext ?_
      have hτrank : (τ x).val = rank x := by
        have hbij : (Finset.univ.filter fun y : Fin n => lt y x = true).card =
            (Finset.univ.filter fun z : Fin n => z.val < (τ x).val).card := by
          refine Finset.card_bij (fun y _ => τ y) ?_ ?_ ?_
          · intro y hy
            have hlt' := (Finset.mem_filter.mp hy).2
            rw [hτ y x, decide_eq_true_eq] at hlt'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
          · intro y₁ _ y₂ _ h; exact τ.injective h
          · intro z hz
            have hzlt := (Finset.mem_filter.mp hz).2
            refine ⟨τ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, τ.apply_symm_apply z⟩
            rw [hτ, τ.apply_symm_apply, decide_eq_true_eq]
            exact hzlt
        have hcardLt : (Finset.univ.filter fun z : Fin n => z.val < (τ x).val).card = (τ x).val := by
          have h2 : (Finset.univ.filter fun z : Fin n => z.val < (τ x).val).card =
              (Finset.univ : Finset (Fin (τ x).val)).card := by
            refine Finset.card_bij (fun z hz => ⟨z.val, (Finset.mem_filter.mp hz).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
              (fun a _ => ⟨⟨a.val, lt_trans a.isLt (τ x).isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
          simpa using h2
        exact hcardLt.symm.trans hbij.symm
      exact hτrank
  have hlin : ∀ σ : Equiv.Perm (Fin n), IsStrictLinearOrder (fun x y => decide (σ x < σ y)) :=
    fun σ =>
      ⟨fun x => by simp,
       fun x y z h1 h2 => by
         simp only [decide_eq_true_eq] at h1 h2 ⊢; exact lt_trans h1 h2,
       fun x y hne => by
         rcases lt_or_gt_of_ne (fun h => hne (σ.injective h)) with h | h
         · exact Or.inl (by simp [h])
         · exact Or.inr (by simp [h])⟩
  refine ⟨⟨?_⟩, huniq⟩
  exact
    { toFun := fun lt => Classical.choose (huniq lt.1 lt.2)
      invFun := fun σ => ⟨fun x y => decide (σ x < σ y), hlin σ⟩
      left_inv := fun lt => Subtype.ext (by
        funext x y
        exact ((Classical.choose_spec (huniq lt.1 lt.2)).1 x y).symm)
      right_inv := fun σ =>
        ((Classical.choose_spec (huniq (fun x y => decide (σ x < σ y)) (hlin σ))).2 σ
          (fun _ _ => rfl)).symm }

/-- A nondeterministic unary `n × n` local-transition tableau machine over finite symbol alphabet
`Fin (q + 1)` (with sentinel boundary symbol `0`), capturing unary `#P₁` counting problems. -/
structure UnaryTableauMachine (q : ℕ) where
  -- Allowed symbols at row `t = 0` as a function of `(isLeftEdge, isRightEdge, sym)`.
  initAllowed : Bool → Bool → Fin (q + 1) → Bool
  -- Allowed 3-neighbor local transition `(left, center, right) ↦ nextCenter`.
  transAllowed : Fin (q + 1) → Fin (q + 1) → Fin (q + 1) → Fin (q + 1) → Bool
  -- Acceptance predicate on the final cell `(t = n - 1, i = 0)`.
  acceptSym : Fin (q + 1) → Bool

/-- Validity of an `n × n` tableau `T : Fin n → Fin n → Fin (q + 1)` for `M`. -/
def UnaryTableauMachine.IsAcceptingTableau {q : ℕ} (M : UnaryTableauMachine q)
    (n : ℕ) (T : Fin n → Fin n → Fin (q + 1)) : Prop :=
  (∀ i : Fin n, ∀ h0 : 0 < n,
    M.initAllowed (decide (i.val = 0)) (decide (i.val + 1 = n)) (T ⟨0, h0⟩ i) = true) ∧
  (∀ t i : Fin n, ∀ ht : t.val + 1 < n,
    let lSym := if h : 0 < i.val then T t ⟨i.val - 1, by omega⟩ else 0
    let rSym := if h : i.val + 1 < n then T t ⟨i.val + 1, h⟩ else 0
    M.transAllowed lSym (T t i) rSym (T ⟨t.val + 1, ht⟩ i) = true) ∧
  (∀ h0 : 0 < n, M.acceptSym (T ⟨n - 1, by omega⟩ ⟨0, h0⟩) = true)

instance {q : ℕ} (M : UnaryTableauMachine q) (n : ℕ) :
    DecidablePred (M.IsAcceptingTableau n) := by
  intro T
  unfold UnaryTableauMachine.IsAcceptingTableau
  infer_instance

/-- Exact number of accepting `n × n` tableaus of `M` on unary input `1^n` (`#P₁` function). -/
def UnaryTableauMachine.acceptCount {q : ℕ} (M : UnaryTableauMachine q) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun T : Fin n → Fin n → Fin (q + 1) => M.IsAcceptingTableau n T).card

/-- Fixed vocabulary indices for the `FO³` tableau encoding of `UnaryTableauMachine q`:
`2` unary predicates (`Min = 0`, `Max = 1`) and `2 + 3 * (q + 1)` binary predicates
(`lt = 0`, `Succ = 1`, `State_s`, `Left_s`, `Right_s` for `s : Fin (q + 1)`). -/
def fo3BinCount (q : ℕ) : ℕ := 2 + 3 * (q + 1)

/-- Binary predicate index for `lt` (`<`). -/
def idxLt (q : ℕ) : Fin (fo3BinCount q) := ⟨0, by unfold fo3BinCount; omega⟩
/-- Binary predicate index for `Succ`. -/
def idxSucc (q : ℕ) : Fin (fo3BinCount q) := ⟨1, by unfold fo3BinCount; omega⟩
/-- Binary predicate index for `State_s(t, i)`. -/
def idxState (q : ℕ) (s : Fin (q + 1)) : Fin (fo3BinCount q) :=
  ⟨2 + s.val, by unfold fo3BinCount; omega⟩
/-- Binary predicate index for `Left_s(t, i)`. -/
def idxLeft (q : ℕ) (s : Fin (q + 1)) : Fin (fo3BinCount q) :=
  ⟨2 + (q + 1) + s.val, by unfold fo3BinCount; omega⟩
/-- Binary predicate index for `Right_s(t, i)`. -/
def idxRight (q : ℕ) (s : Fin (q + 1)) : Fin (fo3BinCount q) :=
  ⟨2 + 2 * (q + 1) + s.val, by unfold fo3BinCount; omega⟩

/-- Fixed `FO³` sentence enforcing a strict linear order `<`, exact successor `Succ`, and
endpoints `Min` (`u = 0`), `Max` (`u = 1`). -/
def fo3OrderAxioms (q : ℕ) : FO3Formula 2 (fo3BinCount q) :=
  let v0 : Fin 3 := 0
  let v1 : Fin 3 := 1
  let v2 : Fin 3 := 2
  let lt := idxLt q
  let sc := idxSucc q
  let uMin : Fin 2 := 0
  let uMax : Fin 2 := 1
  -- Irreflexivity, 3-variable transitivity, totality of `<`
  .and (.all v0 (.neg (.bAtom lt v0 v0)))
  (.and (.all v0 (.all v1 (.all v2
      (.imp (.and (.bAtom lt v0 v1) (.bAtom lt v1 v2)) (.bAtom lt v0 v2)))))
  (.and (.all v0 (.all v1
      (.imp (.neg (.eq v0 v1)) (.or (.bAtom lt v0 v1) (.bAtom lt v1 v0)))))
  -- Exact 3-variable successor `Succ(x, y) ↔ x < y ∧ ∀ z, ¬(x < z ∧ z < y)`
  (.and (.all v0 (.all v1
      (.iff (.bAtom sc v0 v1)
        (.and (.bAtom lt v0 v1)
          (.all v2 (.neg (.and (.bAtom lt v0 v2) (.bAtom lt v2 v1))))))))
  -- Exact endpoints `Min(x) ↔ ∀ y, ¬(y < x)` and `Max(x) ↔ ∀ y, ¬(x < y)`
  (.and (.all v0 (.iff (.uAtom uMin v0) (.all v1 (.neg (.bAtom lt v1 v0)))))
        (.all v0 (.iff (.uAtom uMax v0) (.all v1 (.neg (.bAtom lt v0 v1)))))))))

/-- Fixed `FO³` sentence `fo3TableauSentence M` encoding `UnaryTableauMachine q` over an
`FO³`-ordered domain (vocabulary `(2, 2 + 3 * (q + 1))`, strictly independent of `n`). -/
def fo3TableauSentence {q : ℕ} (M : UnaryTableauMachine q) : FO3Formula 2 (fo3BinCount q) :=
  let v0 : Fin 3 := 0
  let v1 : Fin 3 := 1
  let v2 : Fin 3 := 2
  let sc := idxSucc q
  let uMin : Fin 2 := 0
  let uMax : Fin 2 := 1
  -- (1) Linear order + successor + endpoints
  .and (fo3OrderAxioms q)
  -- (2) Unique symbol `State_s(t, i)` at every cell `(t, i)`
  (.and (.all v0 (.all v1 (FO3Formula.bigOr fun s : Fin (q + 1) =>
      .bAtom (idxState q s) v0 v1)))
  (.and (.all v0 (.all v1 (FO3Formula.bigAnd fun s₁ : Fin (q + 1) =>
      FO3Formula.bigAnd fun s₂ : Fin (q + 1) =>
        if s₁ = s₂ then .tt
        else .neg (.and (.bAtom (idxState q s₁) v0 v1) (.bAtom (idxState q s₂) v0 v1)))))
  -- (3) Exact 3-variable `Left_s(t, i)` definition
  (.and (.all v0 (.all v1 (FO3Formula.bigAnd fun s : Fin (q + 1) =>
      .and
        (.imp (.uAtom uMin v1)
          (.iff (.bAtom (idxLeft q s) v0 v1) (if s = 0 then .tt else .ff)))
        (.all v2 (.imp (.bAtom sc v2 v1)
          (.iff (.bAtom (idxLeft q s) v0 v1) (.bAtom (idxState q s) v0 v2)))))))
  -- (4) Exact 3-variable `Right_s(t, i)` definition
  (.and (.all v0 (.all v1 (FO3Formula.bigAnd fun s : Fin (q + 1) =>
      .and
        (.imp (.uAtom uMax v1)
          (.iff (.bAtom (idxRight q s) v0 v1) (if s = 0 then .tt else .ff)))
        (.all v2 (.imp (.bAtom sc v1 v2)
          (.iff (.bAtom (idxRight q s) v0 v1) (.bAtom (idxState q s) v0 v2)))))))
  -- (5) Initial row `t = Min` constraint
  (.and (.all v0 (.all v1 (.imp (.uAtom uMin v0)
      (FO3Formula.bigAnd fun s : Fin (q + 1) =>
        .imp (.bAtom (idxState q s) v0 v1)
          (.and
            (.imp (.and (.uAtom uMin v1) (.uAtom uMax v1))
              (if M.initAllowed true true s then .tt else .ff))
          (.and
            (.imp (.and (.uAtom uMin v1) (.neg (.uAtom uMax v1)))
              (if M.initAllowed true false s then .tt else .ff))
          (.and
            (.imp (.and (.neg (.uAtom uMin v1)) (.uAtom uMax v1))
              (if M.initAllowed false true s then .tt else .ff))
            (.imp (.and (.neg (.uAtom uMin v1)) (.neg (.uAtom uMax v1)))
              (if M.initAllowed false false s then .tt else .ff)))))))))
  -- (6) 3-variable local transition rule `Succ(t, t')`
  (.and (.all v0 (.all v2 (.all v1 (.imp (.bAtom sc v0 v2)
      (FO3Formula.bigAnd fun l : Fin (q + 1) =>
       FO3Formula.bigAnd fun c : Fin (q + 1) =>
       FO3Formula.bigAnd fun r : Fin (q + 1) =>
       FO3Formula.bigAnd fun c' : Fin (q + 1) =>
         if M.transAllowed l c r c' then .tt
         else .neg (.and (.bAtom (idxLeft q l) v0 v1)
                   (.and (.bAtom (idxState q c) v0 v1)
                   (.and (.bAtom (idxRight q r) v0 v1)
                         (.bAtom (idxState q c') v2 v1)))))))))
  -- (7) Acceptance at `(t = Max, i = Min)`
  (.all v0 (.all v1 (.imp (.and (.uAtom uMax v0) (.uAtom uMin v1))
      (FO3Formula.bigAnd fun s : Fin (q + 1) =>
        .imp (.bAtom (idxState q s) v0 v1) (if M.acceptSym s then .tt else .ff)))))))))))

/-- Construct the canonical `FO³` world encoding permutation `σ` and accepting tableau `T`. -/
def worldOfPermAndTableau {q n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Fin n → Fin n → Fin (q + 1)) : FO2World n 2 (fo3BinCount q) where
  uVal u x :=
    if u.val = 0 then decide ((σ x).val = 0)
    else decide ((σ x).val + 1 = n)
  bVal j x y :=
    if j.val = 0 then decide (σ x < σ y)
    else if j.val = 1 then decide ((σ x).val + 1 = (σ y).val)
    else if h1 : j.val < 2 + (q + 1) then
      decide (T (σ x) (σ y) = ⟨j.val - 2, by omega⟩)
    else if h2 : j.val < 2 + 2 * (q + 1) then
      let s : Fin (q + 1) := ⟨j.val - (2 + (q + 1)), by omega⟩
      if hpos : 0 < (σ y).val then
        decide (T (σ x) ⟨(σ y).val - 1, by omega⟩ = s)
      else decide (s = 0)
    else
      let s : Fin (q + 1) := ⟨j.val - (2 + 2 * (q + 1)), by
        have := j.isLt; unfold fo3BinCount at this; omega⟩
      if hlt : (σ y).val + 1 < n then
        decide (T (σ x) ⟨(σ y).val + 1, hlt⟩ = s)
      else decide (s = 0)

/-- Evaluation helpers for `worldOfPermAndTableau` at each named predicate index. -/
private theorem worldOfPermAndTableau_evals {q n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Fin n → Fin n → Fin (q + 1)) (x y : Fin n) (s : Fin (q + 1)) :
    (worldOfPermAndTableau σ T).uVal 0 x = decide ((σ x).val = 0) ∧
    (worldOfPermAndTableau σ T).uVal 1 x = decide ((σ x).val + 1 = n) ∧
    (worldOfPermAndTableau σ T).bVal (idxLt q) x y = decide (σ x < σ y) ∧
    (worldOfPermAndTableau σ T).bVal (idxSucc q) x y = decide ((σ x).val + 1 = (σ y).val) ∧
    (worldOfPermAndTableau σ T).bVal (idxState q s) x y = decide (T (σ x) (σ y) = s) ∧
    (worldOfPermAndTableau σ T).bVal (idxLeft q s) x y =
      (if hpos : 0 < (σ y).val then decide (T (σ x) ⟨(σ y).val - 1, by omega⟩ = s)
       else decide (s = 0)) ∧
    (worldOfPermAndTableau σ T).bVal (idxRight q s) x y =
      (if hlt : (σ y).val + 1 < n then decide (T (σ x) ⟨(σ y).val + 1, hlt⟩ = s)
       else decide (s = 0)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [worldOfPermAndTableau, idxState]
    have hltS := s.isLt
    have h1 : ¬ (2 + s.val = 0) := by omega
    have h2 : ¬ (2 + s.val = 1) := by omega
    have h3 : 2 + s.val < 2 + (q + 1) := by omega
    simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    have hs : (⟨2 + s.val - 2, by omega⟩ : Fin (q + 1)) = s := Fin.ext (by dsimp; omega)
    rw [hs]
  · dsimp only [worldOfPermAndTableau, idxLeft]
    have hltS := s.isLt
    have h1 : ¬ (2 + (q + 1) + s.val = 0) := by omega
    have h2 : ¬ (2 + (q + 1) + s.val = 1) := by omega
    have h3 : ¬ (2 + (q + 1) + s.val < 2 + (q + 1)) := by omega
    have h4 : 2 + (q + 1) + s.val < 2 + 2 * (q + 1) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
    have hs : (⟨2 + (q + 1) + s.val - (2 + (q + 1)), by omega⟩ : Fin (q + 1)) = s :=
      Fin.ext (by dsimp; omega)
    rw [hs]
  · dsimp only [worldOfPermAndTableau, idxRight]
    have hltS := s.isLt
    have h1 : ¬ (2 + 2 * (q + 1) + s.val = 0) := by omega
    have h2 : ¬ (2 + 2 * (q + 1) + s.val = 1) := by omega
    have h3 : ¬ (2 + 2 * (q + 1) + s.val < 2 + (q + 1)) := by omega
    have h4 : ¬ (2 + 2 * (q + 1) + s.val < 2 + 2 * (q + 1)) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
    have hs : (⟨2 + 2 * (q + 1) + s.val - (2 + 2 * (q + 1)), by omega⟩ : Fin (q + 1)) = s :=
      Fin.ext (by dsimp; omega)
    rw [hs]

/-- Helper lemmas for `FO3Formula.eval` and `Fin 3` environment updates. -/
private theorem eval_and_eq_true {n u b : ℕ} (φ ψ : FO3Formula u b)
    (W : FO2World n u b) (env : Fin 3 → Fin n) :
    (FO3Formula.and φ ψ).eval W env = true ↔ φ.eval W env = true ∧ ψ.eval W env = true := by
  simp [FO3Formula.eval]

private theorem eval_all_eq_true {n u b : ℕ} (v : Fin 3) (φ : FO3Formula u b)
    (W : FO2World n u b) (env : Fin 3 → Fin n) :
    (FO3Formula.all v φ).eval W env = true ↔
      ∀ c : Fin n, φ.eval W (Function.update env v c) = true := by
  simp [FO3Formula.eval]

private theorem upd0_0 {α : Type*} (e : Fin 3 → α) (a : α) :
    Function.update e 0 a 0 = a := by simp

private theorem upd01_0 {α : Type*} (e : Fin 3 → α) (a b : α) :
    Function.update (Function.update e 0 a) 1 b 0 = a := by simp

private theorem upd01_1 {α : Type*} (e : Fin 3 → α) (a b : α) :
    Function.update (Function.update e 0 a) 1 b 1 = b := by simp

private theorem upd012_0 {α : Type*} (e : Fin 3 → α) (a b c : α) :
    Function.update (Function.update (Function.update e 0 a) 1 b) 2 c 0 = a := by simp

private theorem upd012_1 {α : Type*} (e : Fin 3 → α) (a b c : α) :
    Function.update (Function.update (Function.update e 0 a) 1 b) 2 c 1 = b := by simp

private theorem upd012_2 {α : Type*} (e : Fin 3 → α) (a b c : α) :
    Function.update (Function.update (Function.update e 0 a) 1 b) 2 c 2 = c := by simp

private theorem upd021_0 {α : Type*} (e : Fin 3 → α) (a b c : α) :
    Function.update (Function.update (Function.update e 0 a) 2 b) 1 c 0 = a := by simp

private theorem upd021_1 {α : Type*} (e : Fin 3 → α) (a b c : α) :
    Function.update (Function.update (Function.update e 0 a) 2 b) 1 c 1 = c := by simp

private theorem upd021_2 {α : Type*} (e : Fin 3 → α) (a b c : α) :
    Function.update (Function.update (Function.update e 0 a) 2 b) 1 c 2 = b := by simp

/-- Exact characterization of `fo3OrderAxioms` models: `W` satisfies `fo3OrderAxioms q` on `Fin n`
iff there exists a unique permutation `σ : Equiv.Perm (Fin n)` determining `lt`, `Succ`, `Min`,
and `Max`. -/
private theorem fo3OrderAxioms_iff {q n : ℕ} (hn : 0 < n) (W : FO2World n 2 (fo3BinCount q)) :
    (∀ env : Fin 3 → Fin n, (fo3OrderAxioms q).eval W env = true) ↔
    ∃ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, W.bVal (idxLt q) x y = decide (σ x < σ y)) ∧
      (∀ x y : Fin n, W.bVal (idxSucc q) x y = decide ((σ x).val + 1 = (σ y).val)) ∧
      (∀ x : Fin n, W.uVal 0 x = decide ((σ x).val = 0)) ∧
      (∀ x : Fin n, W.uVal 1 x = decide ((σ x).val + 1 = n)) := by
  let env0 : Fin 3 → Fin n := fun _ => ⟨0, hn⟩
  have hsucc_char : ∀ (σ : Equiv.Perm (Fin n)) (x y : Fin n),
      ((σ x < σ y) ∧ ∀ z : Fin n, ¬ (σ x < σ z ∧ σ z < σ y)) ↔ (σ x).val + 1 = (σ y).val := by
    intro σ x y
    constructor
    · rintro ⟨hlt, hno⟩
      by_contra hne
      have hgt : (σ x).val + 1 < (σ y).val := by
        have hltv : (σ x).val < (σ y).val := hlt
        omega
      let z : Fin n := σ.symm ⟨(σ x).val + 1, lt_trans hgt (σ y).isLt⟩
      have hz := hno z
      have hσz : σ z = ⟨(σ x).val + 1, lt_trans hgt (σ y).isLt⟩ := σ.apply_symm_apply _
      apply hz
      constructor
      · show (σ x).val < (σ z).val; rw [hσz]; dsimp; omega
      · show (σ z).val < (σ y).val; rw [hσz]; dsimp; omega
    · intro heq
      refine ⟨by show (σ x).val < (σ y).val; omega, fun z ⟨h1, h2⟩ => ?_⟩
      have h1v : (σ x).val < (σ z).val := h1
      have h2v : (σ z).val < (σ y).val := h2
      omega
  have hmin_char : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n),
      (∀ y : Fin n, ¬ (σ y < σ x)) ↔ (σ x).val = 0 := by
    intro σ x
    constructor
    · intro h
      by_contra hne
      let y : Fin n := σ.symm ⟨0, hn⟩
      have hσy : σ y = ⟨0, hn⟩ := σ.apply_symm_apply _
      apply h y
      show (σ y).val < (σ x).val
      rw [hσy]; dsimp; omega
    · intro h0 y hlt
      have hv : (σ y).val < (σ x).val := hlt
      omega
  have hmax_char : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n),
      (∀ y : Fin n, ¬ (σ x < σ y)) ↔ (σ x).val + 1 = n := by
    intro σ x
    constructor
    · intro h
      by_contra hne
      have hlt : (σ x).val + 1 < n := by omega
      let y : Fin n := σ.symm ⟨(σ x).val + 1, hlt⟩
      have hσy : σ y = ⟨(σ x).val + 1, hlt⟩ := σ.apply_symm_apply _
      apply h y
      show (σ x).val < (σ y).val
      rw [hσy]; dsimp; omega
    · intro hlast y hlt
      have hv : (σ x).val < (σ y).val := hlt
      omega
  constructor
  · intro hall
    have h0 := hall env0
    unfold fo3OrderAxioms at h0
    simp only [FO3Formula.eval, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, upd0_0, upd01_0, upd01_1,
      upd012_0, upd012_1, upd012_2] at h0
    rcases h0 with ⟨hirr, htrans, htot, hsc, hmin, hmax⟩
    have hlin : IsStrictLinearOrder (W.bVal (idxLt q)) := by
      refine ⟨hirr, fun x y z h1 h2 => ?_, fun x y hne => ?_⟩
      · rcases htrans x y z with hbad | hok
        · rw [h1, h2] at hbad; cases hbad
        · exact hok
      · rcases htot x y with hbad | hok
        · simp [hne] at hbad
        · exact hok
    obtain ⟨σ, hσ, _⟩ := (strictLinearOrder_equiv_perm n).2 _ hlin
    refine ⟨σ, hσ, fun x y => ?_, fun x => ?_, fun x => ?_⟩
    · have hscxy := hsc x y
      simp only [hσ] at hscxy
      have hrhs : (decide (σ x < σ y) && decide (∀ z : Fin n, (decide (σ x < σ z) && decide (σ z < σ y)) = false)) =
          decide ((σ x).val + 1 = (σ y).val) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rw [← hsucc_char σ x y]
        refine and_congr Iff.rfl (forall_congr' fun z => ?_)
        tauto
      exact hscxy.trans hrhs
    · have hmx := hmin x
      simp only [hσ, decide_eq_false_iff_not] at hmx
      have hrhs : decide (∀ y : Fin n, ¬ (σ y < σ x)) = decide ((σ x).val = 0) :=
        decide_eq_decide.mpr (hmin_char σ x)
      exact hmx.trans hrhs
    · have hmx := hmax x
      simp only [hσ, decide_eq_false_iff_not] at hmx
      have hrhs : decide (∀ y : Fin n, ¬ (σ x < σ y)) = decide ((σ x).val + 1 = n) :=
        decide_eq_decide.mpr (hmax_char σ x)
      exact hmx.trans hrhs
  · rintro ⟨σ, hlt, hsc, hmin, hmax⟩ env
    unfold fo3OrderAxioms
    simp only [FO3Formula.eval, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, decide_eq_true_eq, upd0_0, upd01_0, upd01_1,
      upd012_0, upd012_1, upd012_2]
    refine ⟨fun x => by simp [hlt],
      fun x y z => by
        simp only [hlt]
        by_cases h1 : σ x < σ y
        · by_cases h2 : σ y < σ z
          · exact Or.inr (by simp [lt_trans h1 h2])
          · exact Or.inl (by simp [h1, h2])
        · exact Or.inl (by simp [h1]),
      fun x y => by
        simp only [hlt]
        by_cases hxy : x = y
        · exact Or.inl (by simp [hxy])
        · rcases lt_or_gt_of_ne (fun h => hxy (σ.injective h)) with h | h
          · exact Or.inr (Or.inl (by simp [h]))
          · exact Or.inr (Or.inr (by simp [h])),
      fun x y => by
        simp only [hsc, hlt]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        rw [← hsucc_char σ x y]
        refine and_congr Iff.rfl (forall_congr' fun z => ?_)
        tauto,
      fun x => by
        simp only [hmin, hlt, decide_eq_false_iff_not]
        exact decide_eq_decide.mpr (hmin_char σ x).symm,
      fun x => by
        simp only [hmax, hlt, decide_eq_false_iff_not]
        exact decide_eq_decide.mpr (hmax_char σ x).symm⟩

/-- **BVGS (2015) `FO³` `#P₁`-Hardness Exact Model-Count Identity
(`bvgs15_fo3_fomc_eq_factorial_mul_acceptCount`, Beame–Van den Broeck–Gribkoff–Suciu
*PODS* '15, pp. 313–328, §4):**
For every nondeterministic unary local-transition tableau machine `M : UnaryTableauMachine q`
and every domain size `n ≥ 1`, the unweighted `FO³` model count of the fixed sentence
`fo3TableauSentence M` equals identically `n! * M.acceptCount n`. -/
theorem bvgs15_fo3_fomc_eq_factorial_mul_acceptCount {q : ℕ} (M : UnaryTableauMachine q)
    (n : ℕ) (hn : 0 < n) :
    fomcFO3 n (fo3TableauSentence M) = (n !) * M.acceptCount n := by
  classical
  let env0 : Fin 3 → Fin n := fun _ => ⟨0, hn⟩
  have hchar : ∀ W : FO2World n 2 (fo3BinCount q),
      (∀ env : Fin 3 → Fin n, (fo3TableauSentence M).eval W env = true) ↔
      ∃ σ : Equiv.Perm (Fin n), ∃ T : Fin n → Fin n → Fin (q + 1),
        M.IsAcceptingTableau n T ∧ W = worldOfPermAndTableau σ T := by
    intro W
    constructor
    · intro hall
      have hord : ∀ env : Fin 3 → Fin n, (fo3OrderAxioms q).eval W env = true := fun env => by
        have h := hall env
        unfold fo3TableauSentence at h
        simp only [FO3Formula.eval, Bool.and_eq_true] at h
        exact h.1
      obtain ⟨σ, hlt, hsc, hmin, hmax⟩ := (fo3OrderAxioms_iff hn W).mp hord
      have h0 := hall env0
      unfold fo3TableauSentence at h0
      simp only [eval_and_eq_true, eval_all_eq_true] at h0
      rcases h0 with ⟨_, hcov, hdisj, hleft, hright, hinit, htrans, hacc⟩
      -- Extract unique tableau `T` in ordered coordinates via `σ.symm`
      have huniqState : ∀ t i : Fin n, ∃! s : Fin (q + 1),
          W.bVal (idxState q s) (σ.symm t) (σ.symm i) = true := by
        intro t i
        have hc := (FO3Formula.eval_bigOr _ _ _).mp (hcov (σ.symm t) (σ.symm i))
        obtain ⟨s, hs⟩ := hc
        simp only [FO3Formula.eval, upd01_0, upd01_1] at hs
        refine ⟨s, hs, fun s' hs' => ?_⟩
        by_contra hne
        have hd := (FO3Formula.eval_bigAnd _ _ _).mp
          ((FO3Formula.eval_bigAnd _ _ _).mp (hdisj (σ.symm t) (σ.symm i)) s') s
        simp only [hne, ↓reduceIte, FO3Formula.eval, Bool.not_eq_true', Bool.and_eq_false_iff,
          upd01_0, upd01_1] at hd
        rcases hd with h1 | h2
        · rw [hs'] at h1; cases h1
        · rw [hs] at h2; cases h2
      let T : Fin n → Fin n → Fin (q + 1) := fun t i => Classical.choose (huniqState t i)
      have hTspec : ∀ x y : Fin n, ∀ s : Fin (q + 1),
          W.bVal (idxState q s) x y = decide (T (σ x) (σ y) = s) := by
        intro x y s
        have hx : σ.symm (σ x) = x := σ.symm_apply_apply x
        have hy : σ.symm (σ y) = y := σ.symm_apply_apply y
        have hch := Classical.choose_spec (huniqState (σ x) (σ y))
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        constructor
        · intro hW
          exact (hch.2 s (by rwa [hx, hy])).symm
        · intro heq
          have h1 : W.bVal (idxState q (T (σ x) (σ y))) (σ.symm (σ x)) (σ.symm (σ y)) = true :=
            hch.1
          rw [hx, hy] at h1
          rw [← heq]
          exact h1
      have hLeftEq : ∀ x y : Fin n, ∀ s : Fin (q + 1),
          W.bVal (idxLeft q s) x y =
            if hpos : 0 < (σ y).val then decide (T (σ x) ⟨(σ y).val - 1, by omega⟩ = s)
            else decide (s = 0) := by
        intro x y s
        have hl := (FO3Formula.eval_bigAnd _ _ _).mp (hleft x y) s
        simp only [FO3Formula.eval, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, upd01_0, upd01_1,
          upd012_0, upd012_1, upd012_2, hmin, hsc] at hl
        by_cases hpos : 0 < (σ y).val
        · simp only [hpos, ↓reduceDIte]
          let yPrev : Fin n := σ.symm ⟨(σ y).val - 1, by omega⟩
          have hσp : σ yPrev = ⟨(σ y).val - 1, by omega⟩ := σ.apply_symm_apply _
          have hscP : (σ yPrev).val + 1 = (σ y).val := by rw [hσp]; dsimp; omega
          rcases hl.2 yPrev with hbad | heq
          · simp [hscP] at hbad
          · rw [heq, hTspec x yPrev s, hσp]
        · simp only [hpos, ↓reduceDIte]
          have h0y : (σ y).val = 0 := by omega
          rcases hl.1 with hbad | heq
          · simp [h0y] at hbad
          · rw [heq]; split_ifs with hs0 <;> simp [hs0, FO3Formula.eval]
      have hRightEq : ∀ x y : Fin n, ∀ s : Fin (q + 1),
          W.bVal (idxRight q s) x y =
            if hlt' : (σ y).val + 1 < n then decide (T (σ x) ⟨(σ y).val + 1, hlt'⟩ = s)
            else decide (s = 0) := by
        intro x y s
        have hr := (FO3Formula.eval_bigAnd _ _ _).mp (hright x y) s
        simp only [FO3Formula.eval, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, upd01_0, upd01_1,
          upd012_0, upd012_1, upd012_2, hmax, hsc] at hr
        by_cases hlt' : (σ y).val + 1 < n
        · simp only [hlt', ↓reduceDIte]
          let yNext : Fin n := σ.symm ⟨(σ y).val + 1, hlt'⟩
          have hσn : σ yNext = ⟨(σ y).val + 1, hlt'⟩ := σ.apply_symm_apply _
          have hscN : (σ y).val + 1 = (σ yNext).val := by rw [hσn]
          rcases hr.2 yNext with hbad | heq
          · simp [hscN] at hbad
          · rw [heq, hTspec x yNext s, hσn]
        · simp only [hlt', ↓reduceDIte]
          have hmaxy : (σ y).val + 1 = n := by omega
          rcases hr.1 with hbad | heq
          · simp [hmaxy] at hbad
          · rw [heq]; split_ifs with hs0 <;> simp [hs0, FO3Formula.eval]
      have hWeq : W = worldOfPermAndTableau σ T := by
        apply FO2World.ext
        · funext u x
          have hev := worldOfPermAndTableau_evals σ T x x 0
          fin_cases u
          · exact (hmin x).trans hev.1.symm
          · exact (hmax x).trans hev.2.1.symm
        · funext j x y
          by_cases h0j : j.val = 0
          · have hj : j = idxLt q := Fin.ext h0j
            rw [hj]; exact (hlt x y).trans (worldOfPermAndTableau_evals σ T x y 0).2.2.1.symm
          · by_cases h1j : j.val = 1
            · have hj : j = idxSucc q := Fin.ext h1j
              rw [hj]; exact (hsc x y).trans (worldOfPermAndTableau_evals σ T x y 0).2.2.2.1.symm
            · by_cases h2j : j.val < 2 + (q + 1)
              · let s : Fin (q + 1) := ⟨j.val - 2, by omega⟩
                have hj : j = idxState q s := Fin.ext (by simp [idxState, s]; omega)
                rw [hj]
                exact (hTspec x y s).trans (worldOfPermAndTableau_evals σ T x y s).2.2.2.2.1.symm
              · by_cases h3j : j.val < 2 + 2 * (q + 1)
                · let s : Fin (q + 1) := ⟨j.val - (2 + (q + 1)), by omega⟩
                  have hj : j = idxLeft q s := Fin.ext (by simp [idxLeft, s]; omega)
                  rw [hj]
                  exact (hLeftEq x y s).trans (worldOfPermAndTableau_evals σ T x y s).2.2.2.2.2.1.symm
                · let s : Fin (q + 1) := ⟨j.val - (2 + 2 * (q + 1)), by
                    have := j.isLt; unfold fo3BinCount at this; omega⟩
                  have hj : j = idxRight q s := Fin.ext (by simp [idxRight, s]; omega)
                  rw [hj]
                  exact (hRightEq x y s).trans (worldOfPermAndTableau_evals σ T x y s).2.2.2.2.2.2.symm
      have hAccT : M.IsAcceptingTableau n T := by
        refine ⟨fun i h0' => ?_, fun t i ht' => ?_, fun h0' => ?_⟩
        · let x0 : Fin n := σ.symm ⟨0, h0'⟩
          let xi : Fin n := σ.symm i
          have hσ0 : σ x0 = ⟨0, h0'⟩ := σ.apply_symm_apply _
          have hσi : σ xi = i := σ.apply_symm_apply _
          have hi0 := hinit x0 xi
          simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
            upd01_0, hmin, hσ0] at hi0
          rcases hi0 with hbad | hbig
          · simp at hbad
          · let s := T ⟨0, h0'⟩ i
            have hs := (FO3Formula.eval_bigAnd _ _ _).mp hbig s
            simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
              upd01_0, upd01_1, hTspec, hσ0, hσi, hmin, hmax] at hs
            rcases hs with hbad | ⟨hTT, hTF, hFT, hFF⟩
            · simp [s] at hbad
            · generalize decide (i.val = 0) = bMin at hTT hTF hFT hFF ⊢
              generalize decide (i.val + 1 = n) = bMax at hTT hTF hFT hFF ⊢
              cases bMin <;> cases bMax
              · rcases hFF with hbad | hok
                · simp at hbad
                · cases hallow : M.initAllowed false false s
                  · simp [hallow, FO3Formula.eval] at hok
                  · rfl
              · rcases hFT with hbad | hok
                · simp at hbad
                · cases hallow : M.initAllowed false true s
                  · simp [hallow, FO3Formula.eval] at hok
                  · rfl
              · rcases hTF with hbad | hok
                · simp at hbad
                · cases hallow : M.initAllowed true false s
                  · simp [hallow, FO3Formula.eval] at hok
                  · rfl
              · rcases hTT with hbad | hok
                · simp at hbad
                · cases hallow : M.initAllowed true true s
                  · simp [hallow, FO3Formula.eval] at hok
                  · rfl
        · let xt : Fin n := σ.symm t
          let xt' : Fin n := σ.symm ⟨t.val + 1, ht'⟩
          let xi : Fin n := σ.symm i
          have hσt : σ xt = t := σ.apply_symm_apply _
          have hσt' : σ xt' = ⟨t.val + 1, ht'⟩ := σ.apply_symm_apply _
          have hσi : σ xi = i := σ.apply_symm_apply _
          have htr := htrans xt xt' xi
          simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
            upd021_0, upd021_2, hsc, hσt, hσt'] at htr
          rcases htr with hbad | hbig
          · simp at hbad
          · let lSym := if h : 0 < i.val then T t ⟨i.val - 1, by omega⟩ else 0
            let cSym := T t i
            let rSym := if h : i.val + 1 < n then T t ⟨i.val + 1, h⟩ else 0
            let c'Sym := T ⟨t.val + 1, ht'⟩ i
            have h1 := (FO3Formula.eval_bigAnd _ _ _).mp hbig lSym
            have h2 := (FO3Formula.eval_bigAnd _ _ _).mp h1 cSym
            have h3 := (FO3Formula.eval_bigAnd _ _ _).mp h2 rSym
            have h4 := (FO3Formula.eval_bigAnd _ _ _).mp h3 c'Sym
            cases hallT : M.transAllowed lSym cSym rSym c'Sym
            · simp only [hallT, Bool.false_eq_true, ↓reduceIte, FO3Formula.eval, Bool.not_eq_true',
                Bool.and_eq_false_iff, upd021_0, upd021_1, upd021_2,
                hLeftEq, hTspec, hRightEq, hσt, hσt', hσi] at h4
              have hLtrue : (if hpos : 0 < i.val then decide (T t ⟨i.val - 1, by omega⟩ = lSym)
                  else decide (lSym = 0)) = true := by
                dsimp only [lSym]; split_ifs <;> simp
              have hRtrue : (if hlt' : i.val + 1 < n then decide (T t ⟨i.val + 1, hlt'⟩ = rSym)
                  else decide (rSym = 0)) = true := by
                dsimp only [rSym]; split_ifs <;> simp
              simp [cSym, c'Sym, hLtrue, hRtrue] at h4
            · exact hallT
        · let xLast : Fin n := σ.symm ⟨n - 1, by omega⟩
          let xFirst : Fin n := σ.symm ⟨0, h0'⟩
          have hσL : σ xLast = ⟨n - 1, by omega⟩ := σ.apply_symm_apply _
          have hσF : σ xFirst = ⟨0, h0'⟩ := σ.apply_symm_apply _
          have ha := hacc xLast xFirst
          simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            upd01_0, upd01_1, hmax, hmin, hσL, hσF] at ha
          rcases ha with hbad | hbig
          · have hlast : n - 1 + 1 = n := by omega
            simp [hlast] at hbad
          · let s := T ⟨n - 1, by omega⟩ ⟨0, h0'⟩
            have hs := (FO3Formula.eval_bigAnd _ _ _).mp hbig s
            simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
              upd01_0, upd01_1, hTspec, hσL, hσF] at hs
            rcases hs with hbad | hok
            · simp [s] at hbad
            · cases haccS : M.acceptSym s
              · simp [haccS, FO3Formula.eval] at hok
              · exact rfl
      exact ⟨σ, T, hAccT, hWeq⟩
    · rintro ⟨σ, T, ⟨hInit, hTrans, hAcc⟩, rfl⟩ env
      have hev := worldOfPermAndTableau_evals σ T
      have hord : (fo3OrderAxioms q).eval (worldOfPermAndTableau σ T) env = true :=
        (fo3OrderAxioms_iff hn _).mpr ⟨σ,
          fun x y => (hev x y 0).2.2.1,
          fun x y => (hev x y 0).2.2.2.1,
          fun x => (hev x x 0).1,
          fun x => (hev x x 0).2.1⟩ env
      unfold fo3TableauSentence
      simp only [eval_and_eq_true, eval_all_eq_true]
      refine ⟨hord, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y
        rw [FO3Formula.eval_bigOr]
        refine ⟨T (σ x) (σ y), ?_⟩
        simp only [FO3Formula.eval, upd01_0, upd01_1,
          (hev x y (T (σ x) (σ y))).2.2.2.2.1]
        simp
      · intro x y
        rw [FO3Formula.eval_bigAnd]; intro s₁
        rw [FO3Formula.eval_bigAnd]; intro s₂
        by_cases h12 : s₁ = s₂
        · simp [h12, FO3Formula.eval]
        · simp only [h12, ↓reduceIte, FO3Formula.eval, Bool.not_eq_true', Bool.and_eq_false_iff,
            upd01_0, upd01_1,
            (hev x y s₁).2.2.2.2.1, (hev x y s₂).2.2.2.2.1, decide_eq_false_iff_not]
          by_cases h1 : T (σ x) (σ y) = s₁
          · exact Or.inr fun h2 => h12 (h1.symm.trans h2)
          · exact Or.inl h1
      · intro x y
        rw [FO3Formula.eval_bigAnd]; intro s
        simp only [FO3Formula.eval, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, upd01_0, upd01_1,
          upd012_0, upd012_1, upd012_2,
          (hev x y s).2.2.2.2.2.1, (hev y y s).1]
        refine ⟨?_, fun z => ?_⟩
        · by_cases h0 : (σ y).val = 0
          · right
            have hnot : ¬ (0 < (σ y).val) := by omega
            simp only [hnot, ↓reduceDIte]
            by_cases hs : s = 0 <;> simp [hs, FO3Formula.eval]
          · exact Or.inl (by simp [h0])
        · simp only [(hev z y s).2.2.2.1, (hev x z s).2.2.2.2.1]
          by_cases hsc' : (σ z).val + 1 = (σ y).val
          · right
            have hpos : 0 < (σ y).val := by omega
            have hsub : (⟨(σ y).val - 1, by omega⟩ : Fin n) = σ z := Fin.ext (by dsimp; omega)
            simp [hpos, hsub]
          · exact Or.inl (by simp [hsc'])
      · intro x y
        rw [FO3Formula.eval_bigAnd]; intro s
        simp only [FO3Formula.eval, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, upd01_0, upd01_1,
          upd012_0, upd012_1, upd012_2,
          (hev x y s).2.2.2.2.2.2, (hev y y s).2.1]
        refine ⟨?_, fun z => ?_⟩
        · by_cases hm : (σ y).val + 1 = n
          · right
            have hnot : ¬ ((σ y).val + 1 < n) := by omega
            simp only [hnot, ↓reduceDIte]
            by_cases hs : s = 0 <;> simp [hs, FO3Formula.eval]
          · exact Or.inl (by simp [hm])
        · simp only [(hev y z s).2.2.2.1, (hev x z s).2.2.2.2.1]
          by_cases hsc' : (σ y).val + 1 = (σ z).val
          · right
            have hlt' : (σ y).val + 1 < n := by omega
            have hadd : (⟨(σ y).val + 1, hlt'⟩ : Fin n) = σ z := Fin.ext (by dsimp; omega)
            simp [hlt', hadd]
          · exact Or.inl (by simp [hsc'])
      · intro x y
        simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
          upd01_0, (hev x x 0).1]
        by_cases hx0 : (σ x).val = 0
        · right
          rw [FO3Formula.eval_bigAnd]; intro s
          simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
            upd01_0, upd01_1, (hev x y s).2.2.2.2.1,
            (hev y y 0).1, (hev y y 0).2.1]
          by_cases hs : T (σ x) (σ y) = s
          · right
            have hσx : σ x = ⟨0, hn⟩ := Fin.ext hx0
            have hallow := hInit (σ y) hn
            rw [← hσx, hs] at hallow
            generalize decide ((σ y).val = 0) = bMin at hallow ⊢
            generalize decide ((σ y).val + 1 = n) = bMax at hallow ⊢
            cases bMin <;> cases bMax
            · exact ⟨Or.inl (by simp), Or.inl (by simp), Or.inl (by simp),
                Or.inr (by simp [hallow, FO3Formula.eval])⟩
            · exact ⟨Or.inl (by simp), Or.inl (by simp),
                Or.inr (by simp [hallow, FO3Formula.eval]), Or.inl (by simp)⟩
            · exact ⟨Or.inl (by simp), Or.inr (by simp [hallow, FO3Formula.eval]),
                Or.inl (by simp), Or.inl (by simp)⟩
            · exact ⟨Or.inr (by simp [hallow, FO3Formula.eval]), Or.inl (by simp),
                Or.inl (by simp), Or.inl (by simp)⟩
          · exact Or.inl (by simp [hs])
        · exact Or.inl (by simp [hx0])
      · intro x x' y
        simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
          upd021_0, upd021_2, (hev x x' 0).2.2.2.1]
        by_cases hsc' : (σ x).val + 1 = (σ x').val
        · right
          have ht' : (σ x).val + 1 < n := by omega
          have hσx' : σ x' = ⟨(σ x).val + 1, ht'⟩ := Fin.ext hsc'.symm
          rw [FO3Formula.eval_bigAnd]; intro l
          rw [FO3Formula.eval_bigAnd]; intro c
          rw [FO3Formula.eval_bigAnd]; intro r
          rw [FO3Formula.eval_bigAnd]; intro c'
          cases htr : M.transAllowed l c r c'
          · simp only [Bool.false_eq_true, ↓reduceIte, FO3Formula.eval, Bool.not_eq_true',
              Bool.and_eq_false_iff, upd021_0, upd021_1, upd021_2,
              (hev x y l).2.2.2.2.2.1, (hev x y c).2.2.2.2.1,
              (hev x y r).2.2.2.2.2.2, (hev x' y c').2.2.2.2.1]
            by_contra hbad
            push Not at hbad
            rcases hbad with ⟨hlT, hcT, hrT, hc'T⟩
            have hL : l = if h : 0 < (σ y).val then T (σ x) ⟨(σ y).val - 1, by omega⟩ else 0 := by
              by_cases hp : 0 < (σ y).val
              · simp only [hp, ↓reduceDIte] at hlT ⊢
                exact (of_decide_eq_true (Bool.eq_true_of_not_eq_false hlT)).symm
              · simp only [hp, ↓reduceDIte] at hlT ⊢
                exact of_decide_eq_true (Bool.eq_true_of_not_eq_false hlT)
            have hC : c = T (σ x) (σ y) :=
              (of_decide_eq_true (Bool.eq_true_of_not_eq_false hcT)).symm
            have hR : r = if h : (σ y).val + 1 < n then T (σ x) ⟨(σ y).val + 1, h⟩ else 0 := by
              by_cases hp : (σ y).val + 1 < n
              · simp only [hp, ↓reduceDIte] at hrT ⊢
                exact (of_decide_eq_true (Bool.eq_true_of_not_eq_false hrT)).symm
              · simp only [hp, ↓reduceDIte] at hrT ⊢
                exact of_decide_eq_true (Bool.eq_true_of_not_eq_false hrT)
            have hC' : c' = T ⟨(σ x).val + 1, ht'⟩ (σ y) := by
              have := of_decide_eq_true (Bool.eq_true_of_not_eq_false hc'T)
              rw [hσx'] at this; exact this.symm
            rw [hL, hC, hR, hC'] at htr
            have htrTrue := hTrans (σ x) (σ y) ht'
            rw [htrTrue] at htr
            cases htr
          · simp [FO3Formula.eval]
        · exact Or.inl (by simp [hsc'])
      · intro x y
        simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          upd01_0, upd01_1, (hev x x 0).2.1, (hev y y 0).1]
        by_cases hmaxX : (σ x).val + 1 = n
        · by_cases hminY : (σ y).val = 0
          · right
            rw [FO3Formula.eval_bigAnd]; intro s
            simp only [FO3Formula.eval, Bool.or_eq_true, Bool.not_eq_true',
              upd01_0, upd01_1, (hev x y s).2.2.2.2.1]
            by_cases hs : T (σ x) (σ y) = s
            · right
              have hσx : σ x = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hσy : σ y = ⟨0, hn⟩ := Fin.ext hminY
              have ha := hAcc hn
              rw [← hσx, ← hσy, hs] at ha
              simp [ha, FO3Formula.eval]
            · exact Or.inl (by simp [hs])
          · exact Or.inl (Or.inr (by simp [hminY]))
        · exact Or.inl (Or.inl (by simp [hmaxX]))
  -- Bijection between models of `fo3TableauSentence M` and `Perm (Fin n) × AcceptingTableaus`
  unfold fomcFO3 UnaryTableauMachine.acceptCount
  have hbij :
      (Finset.univ.filter fun W : FO2World n 2 (fo3BinCount q) =>
        ∀ env : Fin 3 → Fin n, (fo3TableauSentence M).eval W env = true).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ
       (Finset.univ.filter fun T : Fin n → Fin n → Fin (q + 1) => M.IsAcceptingTableau n T)).card := by
    refine Finset.card_bij (fun p _ => worldOfPermAndTableau p.1 p.2) ?_ ?_ ?_ |>.symm
    · intro p hp
      have hacc := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar _).mpr ⟨p.1, p.2, hacc, rfl⟩⟩
    · intro p₁ _ p₂ _ heq
      have hltEq : ∀ x y : Fin n, decide (p₁.1 x < p₁.1 y) = decide (p₂.1 x < p₂.1 y) := fun x y => by
        have h := congrArg (fun W : FO2World n 2 (fo3BinCount q) => W.bVal (idxLt q) x y) heq
        simpa only [(worldOfPermAndTableau_evals p₁.1 p₁.2 x y 0).2.2.1,
          (worldOfPermAndTableau_evals p₂.1 p₂.2 x y 0).2.2.1] using h
      have hlin1 : IsStrictLinearOrder (fun x y : Fin n => decide (p₁.1 x < p₁.1 y)) :=
        ⟨fun x => by simp,
         fun x y z h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact lt_trans h1 h2,
         fun x y hne => by
           rcases lt_or_gt_of_ne (fun h => hne (p₁.1.injective h)) with h | h
           · exact Or.inl (by simp [h])
           · exact Or.inr (by simp [h])⟩
      have hσEq : p₁.1 = p₂.1 := by
        obtain ⟨σ, _, huniq⟩ := (strictLinearOrder_equiv_perm n).2 _ hlin1
        have h1 := huniq p₁.1 (fun _ _ => rfl)
        have h2 := huniq p₂.1 hltEq
        exact h1.trans h2.symm
      apply Prod.ext hσEq
      funext t i
      let x := p₁.1.symm t
      let y := p₁.1.symm i
      have hst := congrArg (fun W : FO2World n 2 (fo3BinCount q) =>
        W.bVal (idxState q (p₁.2 t i)) x y) heq
      rw [(worldOfPermAndTableau_evals p₁.1 p₁.2 x y _).2.2.2.2.1,
          (worldOfPermAndTableau_evals p₂.1 p₂.2 x y _).2.2.2.2.1, ← hσEq] at hst
      simp only [x, y, Equiv.apply_symm_apply, decide_true] at hst
      exact (of_decide_eq_true hst.symm).symm
    · intro W hW
      obtain ⟨σ, T, hacc, rfl⟩ := (hchar W).mp (Finset.mem_filter.mp hW).2
      exact ⟨(σ, T), Finset.mem_product.mpr ⟨Finset.mem_univ σ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ T, hacc⟩⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **1-Query Counting Turing Reduction (`#P₁ ≤_T^p FO³-FOMC`,
bvgs15_sharpP1_reduces_to_fo3_fomc):**
Every unary local-transition tableau `#P₁` counting problem reduces to the unweighted `FO³`
model count of a fixed sentence `fo3TableauSentence M` via a single oracle query at domain size `n`,
dividing the oracle answer by `n!`. -/
def bvgs15_sharpP1_reduces_to_fo3_fomc {q : ℕ} (M : UnaryTableauMachine q) :
    CountTuringRed id id (fun n => if n = 0 then 0 else M.acceptCount n)
      (fun n => fomcFO3 n (fo3TableauSentence M)) where
  queries n := [n]
  eval n o := if n = 0 then 0 else o n / (n !)
  local_eval n o₁ o₂ h := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, h n List.mem_cons_self]
  correct n := by
    by_cases hn : n = 0
    · simp [hn]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [hn, ↓reduceIte, bvgs15_fo3_fomc_eq_factorial_mul_acceptCount M n hpos]
      exact Nat.mul_div_right (M.acceptCount n) (Nat.factorial_pos n)
  qC := 1
  qK := 0
  queries_len_le _ := by simp
  sC := 1
  sK := 1
  query_size_le n m hm := by
    rw [List.mem_singleton] at hm
    subst hm
    simp

/-- Concrete non-vacuity witness: a 2-symbol (`q = 1`, symbols `{0, 1}`) unary tableau machine
that allows arbitrary bits on row `0` (except column `0` must be `1`) and copies each row verbatim
to the next row, accepting iff cell `(n - 1, 0) = 1`. -/
def bitCopyTableauMachine : UnaryTableauMachine 1 where
  initAllowed isLeft _ s := if isLeft then decide (s = 1) else true
  transAllowed _ c _ c' := decide (c' = c)
  acceptSym s := decide (s = 1)

/-- Exact count of accepting tableaus for `bitCopyTableauMachine`: `2 ^ (n - 1)` for every `n ≥ 1`,
giving `fomcFO3 n (fo3TableauSentence bitCopyTableauMachine) = n! * 2 ^ (n - 1)`. -/
theorem bitCopy_fo3_fomc_exact (n : ℕ) (hn : 0 < n) :
    bitCopyTableauMachine.acceptCount n = 2 ^ (n - 1) ∧
    fomcFO3 n (fo3TableauSentence bitCopyTableauMachine) = (n !) * 2 ^ (n - 1) := by
  have hacc : bitCopyTableauMachine.acceptCount n = 2 ^ (n - 1) := by
    unfold UnaryTableauMachine.acceptCount
    have hbij :
        (Finset.univ.filter fun T : Fin n → Fin n → Fin 2 =>
          bitCopyTableauMachine.IsAcceptingTableau n T).card =
        (Finset.univ : Finset (Fin (n - 1) → Fin 2)).card := by
      refine Finset.card_bij
        (fun T _ (i : Fin (n - 1)) => T ⟨0, hn⟩ ⟨i.val + 1, by omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro T₁ hT₁ T₂ hT₂ heq
        have hconst : ∀ T : Fin n → Fin n → Fin 2, bitCopyTableauMachine.IsAcceptingTableau n T →
            ∀ (t i : Fin n), T t i = T ⟨0, hn⟩ i := by
          intro T ⟨_, htr, _⟩ t i
          have hind : ∀ k : ℕ, ∀ hk : k < n, T ⟨k, hk⟩ i = T ⟨0, hn⟩ i := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ih =>
              intro hk
              have hstep := htr ⟨k, by omega⟩ i hk
              simp only [bitCopyTableauMachine, decide_eq_true_eq] at hstep
              exact hstep.trans (ih (by omega))
          exact hind t.val t.isLt
        have h1col0 : T₁ ⟨0, hn⟩ ⟨0, hn⟩ = 1 := by
          have hi := (Finset.mem_filter.mp hT₁).2.1 ⟨0, hn⟩ hn
          simpa [bitCopyTableauMachine] using hi
        have h2col0 : T₂ ⟨0, hn⟩ ⟨0, hn⟩ = 1 := by
          have hi := (Finset.mem_filter.mp hT₂).2.1 ⟨0, hn⟩ hn
          simpa [bitCopyTableauMachine] using hi
        funext t i
        rw [hconst T₁ (Finset.mem_filter.mp hT₁).2 t i,
            hconst T₂ (Finset.mem_filter.mp hT₂).2 t i]
        by_cases hi0 : i.val = 0
        · have hiEq : i = ⟨0, hn⟩ := Fin.ext hi0
          rw [hiEq, h1col0, h2col0]
        · have hilt := i.isLt
          have hsub : i.val - 1 < n - 1 := by omega
          have hiEq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hiEq]
          exact congrFun heq ⟨i.val - 1, hsub⟩
      · intro f _
        let T : Fin n → Fin n → Fin 2 := fun _ i =>
          if h0 : i.val = 0 then 1 else f ⟨i.val - 1, by omega⟩
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · intro i _
          by_cases hi0 : i.val = 0
          · simp [bitCopyTableauMachine, T, hi0]
          · simp [bitCopyTableauMachine, T, hi0]
        · intro t i ht
          simp [bitCopyTableauMachine, T]
        · intro _
          simp [bitCopyTableauMachine, T]
        · funext i
          simp [T]
    rw [hbij]
    simp [Fintype.card_fin]
  exact ⟨hacc, by rw [bvgs15_fo3_fomc_eq_factorial_mul_acceptCount _ n hn, hacc]⟩

/-- **Master `FO²`/`C²` vs. `FO³` Domain-Liftability Dichotomy (`wfomc_fo2_c2_vs_fo3_dichotomy`):**
Unites:
1. Positive `FO²` polynomial-time domain liftability (BVGS 2015 cell-partition multinomial sum +
   negative-weight Skolemization);
2. Positive `C²` (`∃^{=k}`, `∃^{≤k}`, `∃^{≥k}`) polynomial-time domain liftability via Kuželka
   (2021) polynomial interpolation and single-variable minimum-degree factorial cancellation;
3. Negative `FO³` `#P₁`-hardness (`fomcFO3 n (fo3TableauSentence M) = n! * M.acceptCount n`,
   1-query `CountTuringRed`, and concrete non-vacuous witness `n! * 2 ^ (n - 1)`). -/
theorem wfomc_fo2_c2_vs_fo3_dichotomy :
    (∀ (n u b m : ℕ) (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (wt : FO2SymWeight u b ℚ),
      wfomcFO2Scott n ψ χ wt =
        ∑ k ∈ cellCompositions n (u + m) b,
          (Nat.multinomial Finset.univ k : ℚ) *
            cellConfigWeight (skolemMatrix ψ χ) (skolemWeight wt) k ∧
      (cellCompositions n (u + m) b).card ≤ (n + 1) ^ (2 ^ (u + m + b) - 1)) ∧
    (∀ (n u b m : ℕ) (ψ : FO2Matrix u b) (χ : Fin m → FO2Matrix u b) (j₀ : Fin b) (k : ℕ)
      (wt : FO2SymWeight u b ℚ),
      let D := k * n * n + k * n
      wfomcC2EqK n ψ χ j₀ k wt =
        (((k ! : ℚ) ^ n)⁻¹) *
          solveInterpCoeffRat (natRatNodes D)
            (fun i => wfomcFO2Scott n (eqKUnivMatrix ψ j₀ k) (eqKExMatrices χ k)
              (evalPolyWeight (eqKSymWeight wt k) (eqKExpWeight u b k) (natRatNodes D i)))
            (k * n)) ∧
    (∀ {q : ℕ} (M : UnaryTableauMachine q) (n : ℕ), 0 < n →
      fomcFO3 n (fo3TableauSentence M) = (n !) * M.acceptCount n) ∧
    (∀ {q : ℕ} (M : UnaryTableauMachine q),
      Nonempty (CountTuringRed id id (fun n => if n = 0 then 0 else M.acceptCount n)
        (fun n => fomcFO3 n (fo3TableauSentence M)))) ∧
    (∀ (n : ℕ), 0 < n →
      fomcFO3 n (fo3TableauSentence bitCopyTableauMachine) = (n !) * 2 ^ (n - 1)) :=
  ⟨fun n _ _ _ ψ χ wt => fo2_scott_domain_liftable_multinomial n ψ χ wt,
   fun n _ _ _ ψ χ j₀ k wt => kuzelka_c2_eq_k_domain_liftable n ψ χ j₀ k wt,
   fun M n hn => bvgs15_fo3_fomc_eq_factorial_mul_acceptCount M n hn,
   fun M => ⟨bvgs15_sharpP1_reduces_to_fo3_fomc M⟩,
   fun n hn => (bitCopy_fo3_fomc_exact n hn).2⟩

end PNP.Kuzelka21C2WFOMCAndFO3SharpP1Theorem
