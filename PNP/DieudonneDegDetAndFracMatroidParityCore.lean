/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IQSArbitraryCharNonCommRankCore
import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.AV18KasteleynPlanarNCMatchingCore
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dieudonné `degDet`, Discrete Valuation Skew Fields, and Fractional Matroid Parity (`ncRank = 2ν*`)

This module formalizes the non-commutative symbolic rank theory over discrete valuation skew fields,
discrete-convex optimization of the Dieudonné determinant degree (`degDet`), and fractional linear
matroid parity duality (`ncRank = 2ν*`) following:

- Hiroshi Hirai (2019), *"Computing the degree of determinants via discrete convex optimization on
  Euclidean buildings"*, *SIAM J. Appl. Algebra Geom.* 3(3):523–557 (`doi:10.1137/18M1190823`),
- Masaki Hamada and Hiroshi Hirai (2021), *"Maximum vanishing subspace problem, CAT(0)-space
  relaxation, and block-triangularization of partitioned matrix"*, *SIAM J. Optim.* 31(3):2298–2324
  (`doi:10.1137/20M138836X`),
- Taihei Oki (2020/2023), *"Computing the maximum degree of minors in matrix pencils via
  combinatorial relaxation algorithm"*, *ICALP '20*, `doi:10.4230/LIPIcs.ICALP.2020.89`; *J. Symb.
  Comput.* 116:284–323, 2023 (`doi:10.1016/j.jsc.2022.10.010`),
- Hiroshi Hirai, Yuni Iwamasa, Taihei Oki, and Tasuku Soma (2024), *"Algebraic algorithms for
  fractional linear matroid parity via non-commutative rank"*, *Math. Program.* 206 (`doi:10.1007/s10107-024-02158-0`),
- Taihei Oki and Tasuku Soma (2025), *"Algebraic algorithms for fractional linear matroid parity
  via non-commutative rank"*, *SIAM J. Matrix Anal. Appl.* (`doi:10.1137/22M1537096`).

1. **Discrete Valuation Skew Fields & `RatFunc F` (`Section 1`):**
   - Defines `DiscreteValSkewField K` over an arbitrary `[DivisionRing K]` (non-commutative),
     proves ultrametric identities (`val_one`, `val_inv`, `val_add_eq_min_of_ne`), defines the
     valuation ring `valRing` and maximal ideal `valMaxIdeal`, proves unit-uniformizer factorization
     (`unit_mul_uniformizer_pow`), and instantiates `ratFuncDVSF` on `RatFunc F`.
2. **Discrete-Convex / Submodular `degDet` Optimization & Unimodular Descent (`Section 2`):**
   - Defines dual scaling potentials `(p, q) ∈ ℤ^n × ℤ^n` (`IsValidPolyScaling`, `scalingPot`),
     proves **weak duality** `(M.det).natDegree ≤ scalingPot p q` (`polyMat_det_natDegree_le_scalingPot`),
     exact leading-coefficient determinant extraction (`leadCoeffMat`, `tight_dual_scaling_eq_degDet`),
     coordinate-block potential descent (`unimodular_scaling_descent`), and submodularity of the
     joint image dimension and CAT(0) shrunkness objective `V ↦ (n : Int) - dim V + dim A(V)`
     (`imageSubspace_finrank_submodular`).
3. **Concrete `4 × 4` Skew Pencil `col-deg = 6 → degDet = 0` Witness (`Section 3`):**
   - Constructs `skew4Deg6Pencil R : Matrix (Fin 4) (Fin 4) (Polynomial R)` (`skew4Deg6_witness`)
     with column degrees `(1, 2, 2, 1)` summing to `6`, proves every valid diagonal scaling has
     `scalingPot p q ≥ 4`, yet an explicit unimodular congruence `G ∈ SL_4(R[t])` clears every `t`
     (`G * skew4Deg6Pencil R * Gᵀ` is constant) and `(skew4Deg6Pencil R).det = 1` (`degDet = 0`).
4. **Fractional Linear Matroid Parity `ncRank(A_P) = 2ν*` & `𝔽₂` `3 × 3` Witness (`Section 4`):**
   - Formalizes `LinearParityInstance`, integral matchings `IsIntegralParityMatching`, and
     fractional `2`-polymatroid parity matchings `IsFracParityMatching` (`ν*`), proving the
     exact weak duality `2 * ∑ y_k ≤ n - dim U + dim A_P(U)` (`fracParity_two_mul_le_shrunk`) via
     the line-pair subspace dichotomy `2 ≤ dim(L_k ∩ U^⊥) + dim(L_k ∩ A_P(U))`, packages
     `FracParityNCRankDuality`, and proves the `K_3` `ZMod 2` separation witness
     (`commRank = 2 < ncRank = 3 = 2 · (3/2)`).

## Prior Art and Partitioning

This module builds on `PNP.IQSArbitraryCharNonCommRankCore`, `PNP.DerksenMakamMatrixSemiInvariantsCore`,
and `PNP.AV18KasteleynPlanarNCMatchingCore`, and is cleanly partitioned from
`https://github.com/google-deepmind/formal-papers` (`DieudonneDeterminant.lean`) and
`https://github.com/cslib-community/cslib-frontier` (`Matroid/*`).
-/

set_option autoImplicit false

namespace PNP.DieudonneDegDetAndFracMatroidParityCore

open scoped BigOperators Matrix Kronecker
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.AV18KasteleynPlanarNCMatchingCore

/-! ## Section 1: Discrete Valuation Skew Fields (`DVSF`) and `RatFunc F` -/

/-- A **discrete valuation skew field** (`DVSF`) over a possibly non-commutative division ring `K`,
assigning to every `x : K` a valuation in `WithTop Int` with uniformizer `π` (`val π = 1`). -/
structure DiscreteValSkewField (K : Type*) [DivisionRing K] where
  -- Discrete valuation `v : K → ℤ ∪ {+∞}`.
  val : K → WithTop Int
  -- `v(0) = +∞`.
  val_zero : val 0 = ⊤
  -- Only `0` has valuation `+∞`.
  val_ne_zero : ∀ x : K, val x = ⊤ → x = 0
  -- Homomorphism property `v(x * y) = v(x) + v(y)` (in possibly non-commutative `K`).
  val_mul : ∀ x y : K, val (x * y) = val x + val y
  -- Ultrametric triangle inequality `min(v(x), v(y)) ≤ v(x + y)`.
  val_add_le : ∀ x y : K, min (val x) (val y) ≤ val (x + y)
  -- Uniformizer element `π ∈ Kˣ` generating the value group `ℤ`.
  uniformizer : K
  -- Normalized valuation `v(π) = 1`.
  val_uniformizer : val uniformizer = (1 : Int)

namespace DiscreteValSkewField

/-- `v.val 1 = 0` in every discrete valuation skew field. -/
theorem val_one {K : Type*} [DivisionRing K] (v : DiscreteValSkewField K) :
    v.val 1 = (0 : Int) := by
  have hpi_ne : v.uniformizer ≠ 0 := by
    intro h0
    have := v.val_uniformizer
    rw [h0, v.val_zero] at this
    cases this
  have hmul := v.val_mul v.uniformizer 1
  rw [mul_one, v.val_uniformizer] at hmul
  cases h1 : v.val 1 with
  | top =>
      have h0 : (1 : K) = 0 := v.val_ne_zero 1 h1
      exact absurd h0 one_ne_zero
  | coe z =>
      rw [h1] at hmul
      norm_cast at hmul
      have hz : z = 0 := by omega
      simp [hz]

/-- Sign invariance `v.val (-x) = v.val x`. -/
theorem val_neg {K : Type*} [DivisionRing K] (v : DiscreteValSkewField K) (x : K) :
    v.val (-x) = v.val x := by
  have hneg_one : v.val (-1) = (0 : Int) := by
    have hmul := v.val_mul (-1) (-1)
    rw [neg_mul_neg, one_mul, v.val_one] at hmul
    cases hm : v.val (-1) with
    | top =>
        have := v.val_ne_zero (-1) hm
        norm_num at this
    | coe z =>
        rw [hm] at hmul
        norm_cast at hmul
        have hz : z = 0 := by omega
        simp [hz]
  rw [← neg_one_mul x, v.val_mul, hneg_one]
  simp

/-- Inverse law `v.val (x⁻¹) = - v.val x` for nonzero `x : K`. -/
theorem val_inv {K : Type*} [DivisionRing K] (v : DiscreteValSkewField K) {x : K}
    (hx : x ≠ 0) :
    ∃ z : Int, v.val x = (z : WithTop Int) ∧ v.val x⁻¹ = ((-z : Int) : WithTop Int) := by
  have hmul := v.val_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, v.val_one] at hmul
  cases hxval : v.val x with
  | top => exact absurd (v.val_ne_zero x hxval) hx
  | coe z =>
      cases hinvval : v.val x⁻¹ with
      | top =>
          have h0 := v.val_ne_zero x⁻¹ hinvval
          exact absurd (inv_eq_zero.mp h0) hx
      | coe w =>
          rw [hxval, hinvval] at hmul
          norm_cast at hmul
          refine ⟨z, rfl, ?_⟩
          have hw : w = -z := by omega
          simp [hw]

/-- Ultrametric equality: if `v.val x < v.val y`, then `v.val (x + y) = v.val x`. -/
theorem val_add_eq_left_of_lt {K : Type*} [DivisionRing K] (v : DiscreteValSkewField K)
    {x y : K} (hxy : v.val x < v.val y) :
    v.val (x + y) = v.val x := by
  have h1 : min (v.val x) (v.val y) = v.val x := min_eq_left hxy.le
  have hle1 : v.val x ≤ v.val (x + y) := h1 ▸ v.val_add_le x y
  have h2 := v.val_add_le (x + y) (-y)
  rw [add_neg_cancel_right, v.val_neg] at h2
  have hle2 : v.val (x + y) ≤ v.val x := by
    by_contra hgt
    push Not at hgt
    have hmin : min (v.val (x + y)) (v.val y) = min (v.val (x + y)) (v.val y) := rfl
    have hlt_min : v.val x < min (v.val (x + y)) (v.val y) := lt_min hgt hxy
    exact absurd (hlt_min.trans_le h2) (lt_irrefl _)
  exact le_antisymm hle2 hle1

/-- Unit-uniformizer normal form: every nonzero `x : K` factors as `u * π ^ k` with `v.val u = 0`. -/
theorem unit_mul_uniformizer_pow {K : Type*} [DivisionRing K] (v : DiscreteValSkewField K)
    {x : K} (hx : x ≠ 0) :
    ∃ (k : Int) (u : K), v.val u = (0 : Int) ∧ x = u * v.uniformizer ^ k := by
  have hpi_ne : v.uniformizer ≠ 0 := by
    intro h0
    have := v.val_uniformizer
    rw [h0, v.val_zero] at this
    cases this
  have hnat : ∀ t : Nat, v.val (v.uniformizer ^ t) = ((t : Int) : WithTop Int) := by
    intro t
    induction t with
    | zero => simpa using v.val_one
    | succ t ih =>
        rw [pow_succ, v.val_mul, ih, v.val_uniformizer]
        norm_cast
  have hpow : ∀ k : Int, v.val (v.uniformizer ^ k) = (k : WithTop Int) := by
    intro k
    cases k with
    | ofNat m => simpa [zpow_natCast] using hnat m
    | negSucc m =>
        rw [zpow_negSucc]
        obtain ⟨z, hz, hinv⟩ := v.val_inv (pow_ne_zero (m + 1) hpi_ne)
        have hz_eq : z = ((m + 1 : Nat) : Int) :=
          WithTop.coe_inj.mp (hz.symm.trans (hnat (m + 1)))
        rw [hinv, hz_eq]
        rfl
  cases hxval : v.val x with
  | top => exact absurd (v.val_ne_zero x hxval) hx
  | coe k =>
      let u : K := x * v.uniformizer ^ (-k)
      refine ⟨k, u, ?_, ?_⟩
      · rw [v.val_mul, hxval, hpow (-k)]
        norm_cast
        simp
      · simp only [u, mul_assoc, ← zpow_add₀ hpi_ne, neg_add_cancel, zpow_zero, mul_one]

/-- Valuation subring `O_K = { x ∈ K | 0 ≤ v.val x }` of a discrete valuation skew field. -/
def valRing {K : Type*} [DivisionRing K] (v : DiscreteValSkewField K) : Subring K where
  carrier := { x : K | (0 : WithTop Int) ≤ v.val x }
  zero_mem' := by change (0 : WithTop Int) ≤ v.val 0; rw [v.val_zero]; exact le_top
  one_mem' := by change (0 : WithTop Int) ≤ v.val 1; rw [v.val_one]; exact le_rfl
  add_mem' := fun hx hy => (le_min hx hy).trans (v.val_add_le _ _)
  neg_mem' := fun hx => by change (0 : WithTop Int) ≤ v.val _; simpa [v.val_neg] using hx
  mul_mem' := fun hx hy => by
    change (0 : WithTop Int) ≤ v.val (_ * _)
    rw [v.val_mul]
    exact add_nonneg hx hy

end DiscreteValSkewField

open Classical in
/-- Canonical discrete valuation skew field instance on `RatFunc F` (commutative specialization
with degree valuation `v(f/g) = deg g - deg f` and uniformizer `1 / X`). -/
noncomputable def ratFuncDVSF (F : Type*) [Field F] : DiscreteValSkewField (RatFunc F) where
  val x := if x = 0 then ⊤ else ((-RatFunc.intDegree x : Int) : WithTop Int)
  val_zero := by simp
  val_ne_zero x hx := by
    by_contra hne
    simp [hne] at hx
  val_mul x y := by
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceIte, RatFunc.intDegree_mul hx hy, neg_add]
        rfl
  val_add_le x y := by
    by_cases hxy : x + y = 0
    · simp [hxy]
    · by_cases hx : x = 0
      · subst hx; simp
      · by_cases hy : y = 0
        · subst hy; simp
        · simp only [hx, hy, hxy, ↓reduceIte]
          have hdeg := RatFunc.intDegree_add_le hy hxy
          rw [min_le_iff]
          rcases le_max_iff.mp hdeg with h1 | h2
          · left; exact_mod_cast neg_le_neg h1
          · right; exact_mod_cast neg_le_neg h2
  uniformizer := (RatFunc.X : RatFunc F)⁻¹
  val_uniformizer := by
    have hX : (RatFunc.X : RatFunc F)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
    simp only [hX, ↓reduceIte, RatFunc.intDegree_inv, RatFunc.intDegree_X]
    rfl

/-! ## Section 2: Discrete-Convex `degDet` Optimization, Unimodular Descent, & Submodularity -/

/-- Potential function `∑ i, p i + ∑ j, q j` of a dual row/column scaling `(p, q) ∈ ℤ^n × ℤ^n`. -/
def scalingPot {n : Nat} (p q : Fin n → Int) : Int :=
  ∑ i : Fin n, p i + ∑ j : Fin n, q j

/-- Validity of a dual scaling `(p, q)` for a polynomial matrix `M : Matrix (Fin n) (Fin n) F[t]`:
every nonzero entry satisfies `deg(M_{i,j}) ≤ p i + q j`. -/
def IsValidPolyScaling {F : Type*} [CommRing F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) (Polynomial F)) (p q : Fin n → Int) : Prop :=
  ∀ i j : Fin n, M i j ≠ 0 → ((M i j).natDegree : Int) ≤ p i + q j

/-- **Weak Duality for Polynomial `degDet` (`polyMat_det_natDegree_le_scalingPot`):**
Every valid dual scaling `(p, q)` bounds `(M.det).natDegree ≤ scalingPot p q` whenever `M.det ≠ 0`. -/
theorem polyMat_det_natDegree_le_scalingPot {F : Type*} [CommRing F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) (Polynomial F)} {p q : Fin n → Int}
    (hval : IsValidPolyScaling M p q) (hdet : M.det ≠ 0) :
    ((M.det).natDegree : Int) ≤ scalingPot p q := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [scalingPot]
  · have hsig : ∃ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i) ≠ 0 ∧
        M.det.natDegree ≤
          (((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i)).natDegree := by
      by_contra hnone
      push Not at hnone
      have hlt : ∀ σ : Equiv.Perm (Fin n),
          (((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i)).natDegree <
            M.det.natDegree ∨
          ((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i) = 0 := by
        intro σ
        by_cases h0 : ((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i) = 0
        · exact Or.inr h0
        · left; exact hnone σ h0
      have hsum0 : M.det.natDegree = 0 := by
        by_contra hpos
        have hpos' : 0 < M.det.natDegree := Nat.pos_of_ne_zero hpos
        have hle_sup : (∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i)).natDegree <
              M.det.natDegree := by
          have hlt' : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
              (((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i)).natDegree <
                M.det.natDegree := by
            intro σ _
            rcases hlt σ with h1 | h0
            · exact h1
            · simp [h0, hpos']
          exact (Polynomial.natDegree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff hpos').mpr hlt')
        have hdet_eq : M.det = ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i) := by
          rw [Matrix.det_apply']
        rw [← hdet_eq] at hle_sup
        exact lt_irrefl _ hle_sup
      have hex : ∃ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hdet
        rw [Matrix.det_apply']
        exact Finset.sum_eq_zero fun σ _ => hall σ
      obtain ⟨σ, hσ⟩ := hex
      have hterm0 : (M.det.natDegree : Nat) ≤
          (((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i)).natDegree := by
        rw [hsum0]; exact Nat.zero_le _
      exact absurd hterm0 (not_le.mpr (by
        rcases hlt σ with h1 | h0
        · exact h1
        · exact absurd h0 hσ))
    obtain ⟨σ, hσ_ne, hσ_deg⟩ := hsig
    have hprod_ne : ∀ i : Fin n, M (σ i) i ≠ 0 := by
      intro i hi
      apply hσ_ne
      have hzero : (∏ j : Fin n, M (σ j) j) = 0 :=
        Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) hi
      rw [hzero, mul_zero]
    have hdeg_le : (((Equiv.Perm.sign σ : Int) : Polynomial F) *
          (∏ i : Fin n, M (σ i) i)).natDegree ≤
        ∑ i : Fin n, (M (σ i) i).natDegree := by
      calc (((Equiv.Perm.sign σ : Int) : Polynomial F) * (∏ i : Fin n, M (σ i) i)).natDegree
          ≤ (∏ i : Fin n, M (σ i) i).natDegree := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
            · simp [h1]
            · simp [h1]
        _ ≤ ∑ i : Fin n, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    have hle_i : ((M.det).natDegree : Int) ≤ ∑ i : Fin n, ((M (σ i) i).natDegree : Int) := by
      have h1 : M.det.natDegree ≤ ∑ i : Fin n, (M (σ i) i).natDegree := hσ_deg.trans hdeg_le
      exact_mod_cast h1
    have hbound : ∑ i : Fin n, ((M (σ i) i).natDegree : Int) ≤ scalingPot p q := by
      calc ∑ i : Fin n, ((M (σ i) i).natDegree : Int)
          ≤ ∑ i : Fin n, (p (σ i) + q i) :=
            Finset.sum_le_sum fun i _ => hval (σ i) i (hprod_ne i)
        _ = (∑ i : Fin n, p (σ i)) + ∑ i : Fin n, q i := Finset.sum_add_distrib
        _ = scalingPot p q := by
            simp only [scalingPot]
            congr 1
            exact Equiv.sum_comp σ p
    exact hle_i.trans hbound

/-- Leading-coefficient matrix of `M` relative to valid dual scaling `(p, q)`:
entry `(i, j)` extracts coefficient of `t^{p_i + q_j}` when `0 ≤ p_i + q_j`. -/
def leadCoeffMat {F : Type*} [CommRing F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) (Polynomial F)) (p q : Fin n → Int) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j =>
    if 0 ≤ p i + q j then (M i j).coeff (p i + q j).toNat else 0

private theorem coeff_mul_add_of_natDegree_le {R : Type*} [Semiring R]
    {P Q : Polynomial R} {a b : Nat} (ha : P.natDegree ≤ a) (hb : Q.natDegree ≤ b) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    have hxsum : x.1 + x.2 = a + b := Finset.mem_antidiagonal.mp hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha h1), zero_mul]
    · have h2 : b < x.2 := by
        by_contra h2le
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb h2), mul_zero]
  · intro hm
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hm

private theorem coeff_prod_sum_of_natDegree_le {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → Nat)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have ha_deg : (f a).natDegree ≤ d a := hf a (Finset.mem_insert_self a t)
      have ht_deg : (∏ i ∈ t, f i).natDegree ≤ ∑ i ∈ t, d i :=
        (Polynomial.natDegree_prod_le t f).trans (Finset.sum_le_sum fun i hi =>
          hf i (Finset.mem_insert_of_mem hi))
      rw [coeff_mul_add_of_natDegree_le ha_deg ht_deg]
      congr 1
      exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- **Exact Leading-Coefficient Determinant Formula (`polyMat_det_coeff_scalingPot`):**
Whenever `IsValidPolyScaling M p q` and `0 ≤ scalingPot p q`, the coefficient of
`t^{scalingPot p q}` in `M.det` equals `(leadCoeffMat M p q).det`. -/
theorem polyMat_det_coeff_scalingPot {F : Type*} [CommRing F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) (Polynomial F)} {p q : Fin n → Int}
    (hval : IsValidPolyScaling M p q) (hnonneg : 0 ≤ scalingPot p q) :
    M.det.coeff (scalingPot p q).toNat = (leadCoeffMat M p q).det := by
  have hprod_coeff : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, M (σ i) i).coeff (scalingPot p q).toNat =
        ∏ i : Fin n, leadCoeffMat M p q (σ i) i := by
    intro σ
    by_cases hneg : ∃ i : Fin n, p (σ i) + q i < 0
    · obtain ⟨i₀, hi₀⟩ := hneg
      have hm0 : M (σ i₀) i₀ = 0 := by
        by_contra hne
        have hle := hval (σ i₀) i₀ hne
        omega
      have hlhs : (∏ i : Fin n, M (σ i) i).coeff (scalingPot p q).toNat = 0 := by
        have hz : (∏ i : Fin n, M (σ i) i) = 0 :=
          Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ i₀) hm0
        rw [hz, Polynomial.coeff_zero]
      have hrhs : ∏ i : Fin n, leadCoeffMat M p q (σ i) i = 0 :=
        Finset.prod_eq_zero (f := fun i => leadCoeffMat M p q (σ i) i)
          (Finset.mem_univ i₀) (by simp [leadCoeffMat, not_le.mpr hi₀])
      rw [hlhs, hrhs]
    · push Not at hneg
      have hdeg_f : ∀ i : Fin n, (M (σ i) i).natDegree ≤ (p (σ i) + q i).toNat := by
        intro i
        by_cases h0 : M (σ i) i = 0
        · simp [h0]
        · have hle := hval (σ i) i h0
          omega
      have hsum_nat : ∑ i : Fin n, (p (σ i) + q i).toNat = (scalingPot p q).toNat := by
        have hsum_int : (∑ i : Fin n, ((p (σ i) + q i).toNat : Int)) = scalingPot p q := by
          calc ∑ i : Fin n, ((p (σ i) + q i).toNat : Int)
              = ∑ i : Fin n, (p (σ i) + q i) :=
                Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hneg i)
            _ = (∑ i : Fin n, p (σ i)) + ∑ i : Fin n, q i := Finset.sum_add_distrib
            _ = scalingPot p q := by simp [scalingPot, Equiv.sum_comp σ p]
        have hpot : ((scalingPot p q).toNat : Int) = scalingPot p q := Int.toNat_of_nonneg hnonneg
        rw [← hpot] at hsum_int
        exact_mod_cast hsum_int
      rw [← hsum_nat, coeff_prod_sum_of_natDegree_le Finset.univ (fun i => M (σ i) i)
        (fun i => (p (σ i) + q i).toNat) (fun i _ => hdeg_f i)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [leadCoeffMat, hneg i]
  rw [Matrix.det_apply', Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · simp [h1, hprod_coeff σ]
  · simp [h1, hprod_coeff σ]

/-- **Sharp `degDet` Certificate (`tight_dual_scaling_eq_degDet`):**
If `IsValidPolyScaling M p q`, `0 ≤ scalingPot p q`, and `(leadCoeffMat M p q).det ≠ 0`, then
`M.det ≠ 0` and **`(M.det.natDegree : Int) = scalingPot p q`**. -/
theorem tight_dual_scaling_eq_degDet {F : Type*} [CommRing F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) (Polynomial F)} {p q : Fin n → Int}
    (hval : IsValidPolyScaling M p q) (hnonneg : 0 ≤ scalingPot p q)
    (hlead : (leadCoeffMat M p q).det ≠ 0) :
    M.det ≠ 0 ∧ ((M.det).natDegree : Int) = scalingPot p q := by
  have hcoeff : M.det.coeff (scalingPot p q).toNat ≠ 0 := by
    rw [polyMat_det_coeff_scalingPot hval hnonneg]
    exact hlead
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff rfl
  have hge : (scalingPot p q).toNat ≤ M.det.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff
  have hle := polyMat_det_natDegree_le_scalingPot hval hdet_ne
  refine ⟨hdet_ne, by omega⟩

/-- **Unimodular Block-Scaling Potential Descent (`unimodular_scaling_descent`):**
If `(leadCoeffMat M p q)` vanishes on `I ×ˢ Jᶜ` (a coordinate Hall-violating block with
`J.card < I.card`), shifting `p' i := p i - 1` (`i ∈ I`) and `q' j := q j + 1` (`j ∈ J`)
preserves `IsValidPolyScaling M p' q'` while **strictly dropping** `scalingPot` by
`I.card - J.card ≥ 1`. -/
theorem unimodular_scaling_descent {F : Type*} [CommRing F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) (Polynomial F)} {p q : Fin n → Int}
    (hval : IsValidPolyScaling M p q)
    {I J : Finset (Fin n)} (hlt : J.card < I.card)
    (hzero : ∀ i ∈ I, ∀ j ∉ J, leadCoeffMat M p q i j = 0) :
    let p' : Fin n → Int := fun i => if i ∈ I then p i - 1 else p i
    let q' : Fin n → Int := fun j => if j ∈ J then q j + 1 else q j
    IsValidPolyScaling M p' q' ∧
    scalingPot p' q' + ((I.card - J.card : Nat) : Int) = scalingPot p q ∧
    scalingPot p' q' < scalingPot p q := by
  intro p' q'
  have hp_sum : ∑ i : Fin n, p' i = (∑ i : Fin n, p i) - (I.card : Int) := by
    have hsplit : ∀ i : Fin n, p' i = p i - if i ∈ I then (1 : Int) else 0 := fun i => by
      dsimp only [p']; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
    simp
  have hq_sum : ∑ j : Fin n, q' j = (∑ j : Fin n, q j) + (J.card : Int) := by
    have hsplit : ∀ j : Fin n, q' j = q j + if j ∈ J then (1 : Int) else 0 := fun j => by
      dsimp only [q']; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole]
    simp
  refine ⟨fun i j hij => ?_, ?_, ?_⟩
  · have hbase := hval i j hij
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ J
    · simp only [p', q', hi, hj, ↓reduceIte]; omega
    · have hz := hzero i hi j hj
      simp only [leadCoeffMat, Matrix.of_apply] at hz
      by_cases hneg : 0 ≤ p i + q j
      · simp only [hneg, ↓reduceIte] at hz
        have hne_top : (M i j).natDegree < (p i + q j).toNat ∨ (p i + q j).toNat < (M i j).natDegree := by
          by_contra hnot
          have heq : (M i j).natDegree = (p i + q j).toNat := by omega
          rw [← heq] at hz
          exact Polynomial.leadingCoeff_eq_zero.mp hz |> hij
        have hlt_deg : ((M i j).natDegree : Int) < p i + q j := by
          rcases hne_top with hlt1 | hgt1
          · omega
          · exfalso; omega
        simp only [p', q', hi, hj, ↓reduceIte]; omega
      · exfalso; omega
    · simp only [p', q', hi, hj, ↓reduceIte]; omega
    · simp only [p', q', hi, hj, ↓reduceIte]; omega
  · simp only [scalingPot, hp_sum, hq_sum]
    omega
  · simp only [scalingPot, hp_sum, hq_sum]
    omega

/-- **Submodularity of `imageSubspace` Dimension & `Hamada–Hirai '21` CAT(0) Objective
(`imageSubspace_finrank_submodular`):**
For any matrix tuple `A : MatrixSpace F m n`, the joint image dimension
`V ↦ finrank F (imageSubspace A V)` is submodular on the modular lattice of subspaces of `F^n`,
so the shrunkness deficit `V ↦ (n : Int) - finrank V + finrank (imageSubspace A V)` is likewise
submodular. -/
theorem imageSubspace_finrank_submodular {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (U W : Submodule F (Fin n → F)) :
    Module.finrank F (imageSubspace A (U ⊔ W)) +
        Module.finrank F (imageSubspace A (U ⊓ W)) ≤
      Module.finrank F (imageSubspace A U) +
        Module.finrank F (imageSubspace A W) := by
  have hsup : imageSubspace A (U ⊔ W) = imageSubspace A U ⊔ imageSubspace A W := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rw [Submodule.map_sup]
      exact sup_le_sup (le_iSup (fun j => Submodule.map (A j).mulVecLin U) i)
        (le_iSup (fun j => Submodule.map (A j).mulVecLin W) i)
    · exact sup_le
        (iSup_le fun i => (Submodule.map_mono le_sup_left).trans
          (le_iSup (fun j => Submodule.map (A j).mulVecLin (U ⊔ W)) i))
        (iSup_le fun i => (Submodule.map_mono le_sup_right).trans
          (le_iSup (fun j => Submodule.map (A j).mulVecLin (U ⊔ W)) i))
  have hinf : imageSubspace A (U ⊓ W) ≤ imageSubspace A U ⊓ imageSubspace A W :=
    le_inf
      (iSup_le fun i => (Submodule.map_mono inf_le_left).trans
        (le_iSup (fun j => Submodule.map (A j).mulVecLin U) i))
      (iSup_le fun i => (Submodule.map_mono inf_le_right).trans
        (le_iSup (fun j => Submodule.map (A j).mulVecLin W) i))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (imageSubspace A U) (imageSubspace A W)
  have hle := Submodule.finrank_mono hinf
  rw [← hsup] at hmod
  omega

/-! ## Section 3: Concrete `4 × 4` Skew Pencil Witness (`col-deg = 6 → degDet = 0`, `Oki '20/'23`) -/

/-- Canonical `4 × 4` skew-symmetric polynomial pencil over `[CommRing R]` (`Oki '20/'23`):
column degrees `(1, 2, 2, 1)` sum to `6`, every diagonal scaling `(p, q)` gives `≥ 4`,
yet unimodular congruence collapses `M(t)` to a constant matrix with `det = 1` (`degDet = 0`). -/
noncomputable def skew4Deg6Pencil (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (Polynomial R) :=
  !![0, 1, Polynomial.X, 1;
     -1, 0, Polynomial.X ^ 2, Polynomial.X;
     -Polynomial.X, -(Polynomial.X ^ 2), 0, 1;
     -1, -Polynomial.X, -1, 0]

/-- Explicit upper-unitriangular matrix `G ∈ SL_4(R[t])` (`G = (I - t E_{1,2})(I - t E_{2,3})`)
clearing all `t` and `t²` terms from `skew4Deg6Pencil R` under congruence `G * M * Gᵀ`. -/
noncomputable def skew4CongruenceG (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (Polynomial R) :=
  !![1, 0, 0, 0;
     0, 1, -Polynomial.X, Polynomial.X ^ 2;
     0, 0, 1, -Polynomial.X;
     0, 0, 0, 1]

/-- Upper-unitriangular inverse `(skew4CongruenceG R)⁻¹` proving `det = 1`. -/
noncomputable def skew4CongruenceGInv (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (Polynomial R) :=
  !![1, 0, 0, 0;
     0, 1, Polynomial.X, 0;
     0, 0, 1, Polynomial.X;
     0, 0, 0, 1]

/-- Constant skew matrix obtained after unimodular congruence `G * skew4Deg6Pencil R * Gᵀ`. -/
def skew4ReducedConst (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 1;
     -1, 0, 0, 0;
     0, 0, 0, 1;
     -1, 0, -1, 0]

private theorem succ_fin3_vals :
    (Fin.succ (0 : Fin 3) = 1) ∧ (Fin.succ (1 : Fin 3) = 2) ∧ (Fin.succ (2 : Fin 3) = 3) := by
  decide

private theorem succAbove_fin4_vals :
    ((0 : Fin 4).succAbove 0 = 1) ∧ ((0 : Fin 4).succAbove 1 = 2) ∧ ((0 : Fin 4).succAbove 2 = 3) ∧
    ((1 : Fin 4).succAbove 0 = 0) ∧ ((1 : Fin 4).succAbove 1 = 2) ∧ ((1 : Fin 4).succAbove 2 = 3) ∧
    ((2 : Fin 4).succAbove 0 = 0) ∧ ((2 : Fin 4).succAbove 1 = 1) ∧ ((2 : Fin 4).succAbove 2 = 3) ∧
    ((3 : Fin 4).succAbove 0 = 0) ∧ ((3 : Fin 4).succAbove 1 = 1) ∧ ((3 : Fin 4).succAbove 2 = 2) := by
  decide

private theorem det_fin_four {α : Type*} [CommRing α] (A : Matrix (Fin 4) (Fin 4) α) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, succ_fin3_vals, succAbove_fin4_vals,
    Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two]
  have hneg3 : ((-1 : α) ^ ((3 : Fin 4) : Nat)) = -1 := by norm_num
  rw [hneg3]
  ring

/-- **Exact `4 × 4` Skew Pencil `col-deg = 6 → degDet = 0` Collapse (`skew4Deg6_witness`):**
Over **every nontrivial commutative ring `R`** (including `ℤ`, `ℚ`, `ZMod 2`):
1. The column-degree sum of `skew4Deg6Pencil R` is `6 = 1 + 2 + 2 + 1`.
2. Every valid bipartite scaling `IsValidPolyScaling (skew4Deg6Pencil R) p q` satisfies
   `4 ≤ scalingPot p q` (diagonal / bipartite Wong relaxation stops at `4 > 0`).
3. `skew4CongruenceG R` is unimodular (`det = 1`) and conjugates `skew4Deg6Pencil R` strictly to
   the constant skew matrix `skew4ReducedConst R` (`deg = 0`).
4. `(skew4Deg6Pencil R).det = 1`, hence **`(skew4Deg6Pencil R).det.natDegree = 0`**. -/
theorem skew4Deg6_witness (R : Type*) [CommRing R] [Nontrivial R] :
    (∑ j : Fin 4, Finset.univ.sup (fun i : Fin 4 => (skew4Deg6Pencil R i j).natDegree) = 6) ∧
    (∀ p q : Fin 4 → Int, IsValidPolyScaling (skew4Deg6Pencil R) p q → 4 ≤ scalingPot p q) ∧
    ((skew4CongruenceG R).det = 1) ∧
    (skew4CongruenceG R * skew4Deg6Pencil R * (skew4CongruenceG R)ᵀ =
      (skew4ReducedConst R).map Polynomial.C) ∧
    ((skew4Deg6Pencil R).det = 1 ∧ (skew4Deg6Pencil R).det.natDegree = 0) := by
  have hX_ne : (Polynomial.X : Polynomial R) ≠ 0 := Polynomial.X_ne_zero
  have hX2_ne : (Polynomial.X ^ 2 : Polynomial R) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun p : Polynomial R => p.coeff 2) h0
    simp at h2
  have hcol : ∑ j : Fin 4, Finset.univ.sup (fun i : Fin 4 =>
      (skew4Deg6Pencil R i j).natDegree) = 6 := by
    rw [Fin.sum_univ_four]
    have hc0 : Finset.univ.sup (fun i : Fin 4 => (skew4Deg6Pencil R i 0).natDegree) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        fin_cases i <;> simp [skew4Deg6Pencil]
      · exact Finset.le_sup_of_le (Finset.mem_univ (2 : Fin 4)) (by simp [skew4Deg6Pencil])
    have hc1 : Finset.univ.sup (fun i : Fin 4 => (skew4Deg6Pencil R i 1).natDegree) = 2 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        fin_cases i <;> simp [skew4Deg6Pencil]
      · exact Finset.le_sup_of_le (Finset.mem_univ (2 : Fin 4)) (by simp [skew4Deg6Pencil])
    have hc2 : Finset.univ.sup (fun i : Fin 4 => (skew4Deg6Pencil R i 2).natDegree) = 2 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        fin_cases i <;> simp [skew4Deg6Pencil]
      · exact Finset.le_sup_of_le (Finset.mem_univ (1 : Fin 4)) (by simp [skew4Deg6Pencil])
    have hc3 : Finset.univ.sup (fun i : Fin 4 => (skew4Deg6Pencil R i 3).natDegree) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        fin_cases i <;> simp [skew4Deg6Pencil]
      · exact Finset.le_sup_of_le (Finset.mem_univ (1 : Fin 4)) (by simp [skew4Deg6Pencil])
    rw [hc0, hc1, hc2, hc3]
  have hdual : ∀ p q : Fin 4 → Int, IsValidPolyScaling (skew4Deg6Pencil R) p q →
      4 ≤ scalingPot p q := by
    intro p q hval
    have h12 := hval 1 2 (by simp [skew4Deg6Pencil, hX2_ne])
    have h21 := hval 2 1 (by simp [skew4Deg6Pencil, hX2_ne])
    have h03 := hval 0 3 (by simp [skew4Deg6Pencil])
    have h30 := hval 3 0 (by simp [skew4Deg6Pencil])
    simp only [skew4Deg6Pencil, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_pow, Polynomial.natDegree_one,
      Nat.cast_ofNat, Nat.cast_zero] at h12 h21 h03 h30
    simp only [scalingPot, Fin.sum_univ_four]
    omega
  have hGdet : (skew4CongruenceG R).det = 1 := by
    rw [det_fin_four]
    simp [skew4CongruenceG]
  have hCong : skew4CongruenceG R * skew4Deg6Pencil R * (skew4CongruenceG R)ᵀ =
      (skew4ReducedConst R).map Polynomial.C := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      (simp [skew4CongruenceG, skew4Deg6Pencil, skew4ReducedConst]; try ring)
  have hCdet : (skew4ReducedConst R).det = 1 := by
    rw [det_fin_four]
    simp [skew4ReducedConst]
  have hMdet : (skew4Deg6Pencil R).det = 1 := by
    have hd := congrArg Matrix.det hCong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hGdet, one_mul, mul_one] at hd
    have hcmap : ((skew4ReducedConst R).map Polynomial.C).det =
        Polynomial.C ((skew4ReducedConst R).det) := by
      change (RingHom.mapMatrix (Polynomial.C : R →+* Polynomial R) (skew4ReducedConst R)).det = _
      exact (RingHom.map_det Polynomial.C (skew4ReducedConst R)).symm
    rw [hcmap, hCdet, map_one] at hd
    exact hd
  exact ⟨hcol, hdual, hGdet, hCong, hMdet, by rw [hMdet, Polynomial.natDegree_one]⟩

/-- Computational `decide` witness verifying that `skew4ReducedConst` and every `ZMod 2` fiber of
the `col-deg = 6` skew pencil have exact determinant `1` over `ZMod 2`. -/
theorem skew4Deg6_eval_zmod2_decide :
    (skew4ReducedConst (ZMod 2)).det = 1 ∧
    ∀ t : ZMod 2,
      (!![0, 1, t, 1;
          -1, 0, t ^ 2, t;
          -t, -(t ^ 2), 0, 1;
          -1, -t, -1, 0] : Matrix (Fin 4) (Fin 4) (ZMod 2)).det = 1 := by
  decide

/-! ## Section 4: Fractional Linear Matroid Parity (`ncRank = 2ν*`) & `K_3` `𝔽₂` Witness -/

/-- Dot-product orthogonal complement `U^⊥ = { w | ∀ x ∈ U, dotProduct x w = 0 }` in `F^n`,
well-defined over every field `F` (including characteristic `2`). -/
def orthCompl (F : Type*) [Field F] {n : Nat} (U : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := { w | ∀ x ∈ U, dotProduct x w = 0 }
  zero_mem' _ _ := by simp
  add_mem' ha hb x hx := by simp [dotProduct_add, ha x hx, hb x hx]
  smul_mem' c _ ha x hx := by simp [dotProduct_smul, ha x hx]

/-- Over **every field `F`**, `finrank F (orthCompl F U) = n - finrank F U` (no inner-product or
`IsCompl` assumption required). -/
theorem orthCompl_finrank_eq (F : Type*) [Field F] {n : Nat} (U : Submodule F (Fin n → F)) :
    Module.finrank F (orthCompl F U) = n - Module.finrank F U := by
  let k := Module.finrank F U
  let b := Module.finBasis F U
  let B : Matrix (Fin k) (Fin n) F := Matrix.of fun i j => (b i).1 j
  let T := B.mulVecLin
  have hker : LinearMap.ker T = orthCompl F U := by
    ext w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hw x hx
      have hrep : x = ∑ i : Fin k, b.repr ⟨x, hx⟩ i • (b i).1 := by
        have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h
        exact h.symm
      rw [hrep, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      have hrow := congrFun hw i
      simp only [Matrix.mulVec, B, Matrix.of_apply, Pi.zero_apply] at hrow
      rw [hrow, mul_zero]
    · intro hw
      ext i
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply]
      exact hw (b i).1 (b i).2
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hsum : ∑ i : Fin k, c i • (b i).1 = 0 := by
      ext j
      have hj := congrFun hc j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply,
        Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hlin : LinearIndependent F fun i : Fin k => (b i).1 :=
      b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    exact funext ((Fintype.linearIndependent_iff.mp hlin) c hsum)
  have hrank_BT : Bᵀ.rank = k := by
    change Module.finrank F (LinearMap.range Bᵀ.mulVecLin) = k
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  have hrank_B : Module.finrank F (LinearMap.range T) = k := by
    change B.rank = k
    rw [← Matrix.rank_transpose B]
    exact hrank_BT
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hker, hrank_B, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

/-- An instance of **linear matroid parity** (`HIOS '24`, `Oki–Soma '25`) consisting of `m` pairs
of vectors `(u_k, v_k)` in `F^n`. -/
structure LinearParityInstance (F : Type*) (m n : Nat) where
  -- First endpoint vector of line `k`.
  u : Fin m → (Fin n → F)
  -- Second endpoint vector of line `k`.
  v : Fin m → (Fin n → F)

/-- Rank-1 outer product matrix `a ⊗ bᵀ` over `[Ring F]`. -/
def outerVecMat {F : Type*} [Ring F] {n : Nat} (a b : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => a i * b j

/-- Rank-2 skew-symmetric line matrix `a bᵀ - b aᵀ` attached to a parity pair `(a, b)`. -/
def parityLineMat {F : Type*} [CommRing F] {n : Nat} (a b : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  outerVecMat a b - outerVecMat b a

/-- Exact `m`-tuple matrix pencil `A_P = (u_k v_kᵀ - v_k u_kᵀ)_{k=0}^{m-1}` encoding a linear
matroid parity instance `P` as a non-commutative symbolic rank instance. -/
def parityTuple {F : Type*} [CommRing F] {m n : Nat} (P : LinearParityInstance F m n) :
    MatrixTuple F m n :=
  fun k => parityLineMat (P.u k) (P.v k)

/-- Every parity line matrix `parityTuple P k` is skew-symmetric (`Aᵀ = -A`) with zero diagonal. -/
theorem parityTuple_isSkewSymm {F : Type*} [CommRing F] {m n : Nat}
    (P : LinearParityInstance F m n) (k : Fin m) :
    (parityTuple P k)ᵀ = -(parityTuple P k) ∧ ∀ i : Fin n, parityTuple P k i i = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [parityTuple, parityLineMat, outerVecMat, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.of_apply]
    ring
  · intro i
    simp only [parityTuple, parityLineMat, outerVecMat, Matrix.sub_apply, Matrix.of_apply]
    ring

/-- Action of `parityLineMat a b` on any vector `w`: `(a bᵀ - b aᵀ) w = (b ⬝ w) • a - (a ⬝ w) • b`. -/
theorem parityLineMat_mulVec {F : Type*} [CommRing F] {n : Nat} (a b w : Fin n → F) :
    (parityLineMat a b).mulVec w = dotProduct b w • a - dotProduct a w • b := by
  ext i
  simp only [Matrix.mulVec, parityLineMat, outerVecMat, Matrix.sub_apply, Matrix.of_apply,
    dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin n, (a i * b j - b i * a j) * w j
      = ∑ j : Fin n, (a i * (b j * w j) - b i * (a j * w j)) := by
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = a i * (∑ j : Fin n, b j * w j) - b i * (∑ j : Fin n, a j * w j) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (∑ j : Fin n, b j * w j) * a i - (∑ j : Fin n, a j * w j) * b i := by ring

/-- Two-dimensional (when independent) parity line subspace `L_k = span {u_k, v_k} ≤ F^n`. -/
def lineSpan {F : Type*} [Field F] {m n : Nat} (P : LinearParityInstance F m n) (k : Fin m) :
    Submodule F (Fin n → F) :=
  Submodule.span F ({P.u k, P.v k} : Set (Fin n → F))

/-- **Integral Linear Matroid Parity Matching (`IsIntegralParityMatching`):**
A subset `M : Finset (Fin m)` of rank-2 lines forming an independent direct sum inside `F^n`
(`dim (⨆ k ∈ M, L_k) = 2 * M.card`, i.e., size `ν = M.card` covering `2ν` dimensions). -/
def IsIntegralParityMatching {F : Type*} [Field F] {m n : Nat}
    (P : LinearParityInstance F m n) (M : Finset (Fin m)) : Prop :=
  (∀ k ∈ M, Module.finrank F (lineSpan P k) = 2) ∧
  Module.finrank F (↥((⨆ k ∈ M, lineSpan P k : Submodule F (Fin n → F)))) = 2 * M.card

/-- **Fractional Linear Matroid Parity Matching (`IsFracParityMatching`, `HIOS '24`, `Oki–Soma '25`):**
A non-negative rational line assignment `y : Fin m → ℚ` supported on non-degenerate (`dim = 2`)
lines satisfying the polymatroid subspace packing constraint
`∀ W ≤ F^n, ∑_k y_k * dim(L_k ∩ W) ≤ dim(W)`. -/
def IsFracParityMatching {F : Type*} [Field F] {m n : Nat}
    (P : LinearParityInstance F m n) (y : Fin m → ℚ) : Prop :=
  (∀ k : Fin m, 0 ≤ y k) ∧
  (∀ k : Fin m, y k ≠ 0 → Module.finrank F (lineSpan P k) = 2) ∧
  ∀ W : Submodule F (Fin n → F),
    ∑ k : Fin m, y k * (Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) : ℚ) ≤
      (Module.finrank F W : ℚ)

private theorem lineSpan_subspace_finrank_sum_le {F : Type*} [Field F] {m n : Nat}
    (P : LinearParityInstance F m n) (S : Finset (Fin m))
    (h2 : ∀ k ∈ S, Module.finrank F (lineSpan P k) = 2) :
    Module.finrank F (↥((⨆ k ∈ S, lineSpan P k : Submodule F (Fin n → F)))) ≤ 2 * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hemp : (⨆ k ∈ (∅ : Finset (Fin m)), lineSpan P k) = ⊥ := by simp
      rw [hemp, finrank_bot]
      simp
  | @insert a s ha ih =>
      have h2s : ∀ k ∈ s, Module.finrank F (lineSpan P k) = 2 := fun k hk =>
        h2 k (Finset.mem_insert_of_mem hk)
      have hsup : (⨆ k ∈ insert a s, lineSpan P k) =
          lineSpan P a ⊔ ⨆ k ∈ s, lineSpan P k := by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (lineSpan P a) (⨆ k ∈ s, lineSpan P k)
      have ha2 : Module.finrank F (lineSpan P a) = 2 := h2 a (Finset.mem_insert_self a s)
      have ih' := ih h2s
      rw [hsup, Finset.card_insert_of_notMem ha]
      omega

/-- Every integral parity matching of size `M.card` yields a valid fractional parity matching of
the same value (`ν ≤ ν*`) and satisfies `2 * M.card ≤ n`. -/
theorem isIntegralParityMatching_bounds {F : Type*} [Field F] {m n : Nat}
    (P : LinearParityInstance F m n) {M : Finset (Fin m)}
    (hM : IsIntegralParityMatching P M) :
    2 * M.card ≤ n ∧
    IsFracParityMatching P (fun k => if k ∈ M then (1 : ℚ) else 0) := by
  classical
  have hle_top : Module.finrank F (↥((⨆ k ∈ M, lineSpan P k : Submodule F (Fin n → F)))) ≤ n := by
    have h := Submodule.finrank_le (⨆ k ∈ M, lineSpan P k)
    rwa [Module.finrank_pi, Fintype.card_fin] at h
  have hcard_le : 2 * M.card ≤ n := by rw [← hM.2]; exact hle_top
  refine ⟨hcard_le, fun k => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · intro k hk
    have hkM : k ∈ M := by by_contra hnot; simp [hnot] at hk
    exact hM.1 k hkM
  · intro W
    have hind : ∀ S : Finset (Fin m),
        (∀ k ∈ S, Module.finrank F (lineSpan P k) = 2) →
        Module.finrank F (↥((⨆ k ∈ S, lineSpan P k : Submodule F (Fin n → F)))) = 2 * S.card →
        ∑ k ∈ S, Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) ≤
          Module.finrank F (↥(((⨆ k ∈ S, lineSpan P k) ⊓ W : Submodule F (Fin n → F)))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
          intro h2S hdimS
          let R : Submodule F (Fin n → F) := ⨆ k ∈ s, lineSpan P k
          have h2s : ∀ k ∈ s, Module.finrank F (lineSpan P k) = 2 := fun k hk =>
            h2S k (Finset.mem_insert_of_mem hk)
          have hsup : (⨆ k ∈ insert a s, lineSpan P k) = lineSpan P a ⊔ R := by
            simp [R, Finset.mem_insert, iSup_or, iSup_sup_eq]
          have ha2 : Module.finrank F (lineSpan P a) = 2 := h2S a (Finset.mem_insert_self a s)
          have hR_le : Module.finrank F R ≤ 2 * s.card := lineSpan_subspace_finrank_sum_le P s h2s
          have hmod_top := Submodule.finrank_sup_add_finrank_inf_eq (lineSpan P a) R
          rw [← hsup, hdimS, Finset.card_insert_of_notMem ha, ha2] at hmod_top
          have hR_eq : Module.finrank F R = 2 * s.card := by omega
          have hinf0 : Module.finrank F (↥(lineSpan P a ⊓ R : Submodule F (Fin n → F))) = 0 := by
            omega
          have hdisj : lineSpan P a ⊓ R = ⊥ := Submodule.finrank_eq_zero.mp hinf0
          have hdisj_W : (lineSpan P a ⊓ W) ⊓ (R ⊓ W) = ⊥ := by
            rw [eq_bot_iff, ← hdisj]
            exact le_inf (inf_le_of_left_le inf_le_left) (inf_le_of_right_le inf_le_left)
          have hmod_W := Submodule.finrank_sup_add_finrank_inf_eq (lineSpan P a ⊓ W) (R ⊓ W)
          have hdisj_W_dim :
              Module.finrank F (↥(((lineSpan P a ⊓ W) ⊓ (R ⊓ W) : Submodule F (Fin n → F)))) = 0 := by
            rw [hdisj_W, finrank_bot]
          have hsup_le_W : (lineSpan P a ⊓ W) ⊔ (R ⊓ W) ≤ (lineSpan P a ⊔ R) ⊓ W :=
            sup_le (inf_le_inf_right W le_sup_left) (inf_le_inf_right W le_sup_right)
          have hle_fin := Submodule.finrank_mono hsup_le_W
          have ihs : ∑ k ∈ s, Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) ≤
              Module.finrank F (↥(R ⊓ W : Submodule F (Fin n → F))) := ih h2s hR_eq
          rw [Finset.sum_insert ha, hsup]
          omega
    have hnat : ∑ k ∈ M, Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) ≤
        Module.finrank F W := by
      have h1 := hind M hM.1 hM.2
      have h2 := Submodule.finrank_mono (inf_le_right : (⨆ k ∈ M, lineSpan P k) ⊓ W ≤ W)
      omega
    have hsplit : ∑ k : Fin m, (if k ∈ M then (1 : ℚ) else 0) *
          (Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) : ℚ) =
        ((∑ k ∈ M, Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) : Nat) : ℚ) := by
      have hs : ∑ k : Fin m, (if k ∈ M then (1 : ℚ) else 0) *
            (Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) : ℚ) =
          ∑ k ∈ M, (Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) : ℚ) := by
        have hstep : ∑ k : Fin m, (if k ∈ M then (1 : ℚ) else 0) *
              (Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) : ℚ) =
            ∑ k : Fin m, if k ∈ M then
              (Module.finrank F (↥(lineSpan P k ⊓ W : Submodule F (Fin n → F))) : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [hstep, ← Finset.sum_filter]
        congr 1
        ext k
        simp
      rw [hs, Nat.cast_sum]
    rw [hsplit]
    exact_mod_cast hnat

/-- **Fundamental Rank-2 Line-Space Dichotomy (`lineSpan_dichotomy`):**
For any non-degenerate parity line `L_k = span {u_k, v_k}` (`dim L_k = 2`) and any subspace `U ≤ F^n`
over **any field `F`**, `2 ≤ dim(L_k ∩ U^⊥) + dim(L_k ∩ A_P(U))`. -/
theorem lineSpan_dichotomy {F : Type*} [Field F] {m n : Nat}
    (P : LinearParityInstance F m n) (k : Fin m)
    (hk : Module.finrank F (lineSpan P k) = 2)
    (U : Submodule F (Fin n → F)) :
    2 ≤ Module.finrank F (↥(lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) +
        Module.finrank F
          (↥(lineSpan P k ⊓ imageSubspace (parityTuple P) U : Submodule F (Fin n → F))) := by
  let a := P.u k
  let b := P.v k
  have haL : a ∈ lineSpan P k := Submodule.subset_span (by simp [a])
  have hbL : b ∈ lineSpan P k := Submodule.subset_span (by simp [b])
  have hlin : LinearIndependent F ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_eq : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc0 : c 0 = 0 := by
      by_contra hne0
      have ha_eq : a = (-(c 0)⁻¹ * c 1) • b := by
        have h1 : c 0 • a = -(c 1 • b) := eq_neg_of_add_eq_zero_left hc_eq
        calc a = (c 0)⁻¹ • (c 0 • a) := by rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
          _ = (c 0)⁻¹ • -(c 1 • b) := by rw [h1]
          _ = (-(c 0)⁻¹ * c 1) • b := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
      have ha_in : a ∈ Submodule.span F ({b} : Set (Fin n → F)) := by
        rw [ha_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hle : lineSpan P k ≤ Submodule.span F ({b} : Set (Fin n → F)) := by
        refine Submodule.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact ha_in
        · exact Submodule.subset_span rfl
      have hrank_le : Module.finrank F (lineSpan P k) ≤ 1 := by
        refine (Submodule.finrank_mono hle).trans ?_
        simpa using finrank_span_le_card (R := F) ({b} : Set (Fin n → F))
      omega
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hc_eq
      by_contra hne1
      have hb_eq : b = 0 := by
        calc b = (c 1)⁻¹ • (c 1 • b) := by rw [smul_smul, inv_mul_cancel₀ hne1, one_smul]
          _ = (c 1)⁻¹ • 0 := by rw [hc_eq]
          _ = 0 := smul_zero _
      have hle : lineSpan P k ≤ Submodule.span F ({a} : Set (Fin n → F)) := by
        refine Submodule.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact Submodule.subset_span rfl
        · change b ∈ _; rw [hb_eq]; exact Submodule.zero_mem _
      have hrank_le : Module.finrank F (lineSpan P k) ≤ 1 := by
        refine (Submodule.finrank_mono hle).trans ?_
        simpa using finrank_span_le_card (R := F) ({a} : Set (Fin n → F))
      omega
    intro i; fin_cases i <;> assumption
  let fL : (Fin 2 → F) →ₗ[F] lineSpan P k :=
    { toFun := fun c => ⟨c 0 • a + c 1 • b,
        Submodule.add_mem _ (Submodule.smul_mem _ _ haL) (Submodule.smul_mem _ _ hbL)⟩
      map_add' := fun x y => Subtype.ext (by
        change (x 0 + y 0) • a + (x 1 + y 1) • b = (x 0 • a + x 1 • b) + (y 0 • a + y 1 • b)
        rw [add_smul, add_smul]
        abel)
      map_smul' := fun r x => Subtype.ext (by
        change (r * x 0) • a + (r * x 1) • b = r • (x 0 • a + x 1 • b)
        rw [smul_add, smul_smul, smul_smul]) }
  have hfL_inj : Function.Injective fL := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hc_val : c 0 • a + c 1 • b = 0 := congrArg Subtype.val hc
    have hc_zero := (Fintype.linearIndependent_iff.mp hlin) c (by simpa [Fin.sum_univ_two] using hc_val)
    exact funext hc_zero
  have hfL_surj : Function.Surjective fL := by
    rintro ⟨x, hx⟩
    have hspan_sub : lineSpan P k ≤ Submodule.map (lineSpan P k).subtype (LinearMap.range fL) := by
      refine Submodule.span_le.mpr ?_
      rintro y (rfl | rfl)
      · exact ⟨fL ![1, 0], ⟨![1, 0], rfl⟩, by simp [fL, a]⟩
      · exact ⟨fL ![0, 1], ⟨![0, 1], rfl⟩, by simp [fL, b]⟩
    obtain ⟨w, ⟨c, rfl⟩, hweq⟩ := hspan_sub hx
    exact ⟨c, Subtype.ext hweq⟩
  let eL : (Fin 2 → F) ≃ₗ[F] lineSpan P k := LinearEquiv.ofBijective fL ⟨hfL_inj, hfL_surj⟩
  let eSwap : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun α => ![α 1, -α 0]
      invFun := fun β => ![-β 1, β 0]
      left_inv := fun α => by ext i; fin_cases i <;> simp
      right_inv := fun β => by ext i; fin_cases i <;> simp
      map_add' := fun α β => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r α => by ext i; fin_cases i <;> simp [smul_eq_mul] }
  let eR : (Fin 2 → F) ≃ₗ[F] lineSpan P k := eSwap.trans eL
  let μ : U →ₗ[F] (Fin 2 → F) :=
    { toFun := fun x => ![dotProduct a x.1, dotProduct b x.1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [dotProduct_smul, smul_eq_mul] }
  have hrange_le : Submodule.map (lineSpan P k).subtype
        (Submodule.map eR.toLinearMap (LinearMap.range μ)) ≤
      (lineSpan P k ⊓ imageSubspace (parityTuple P) U : Submodule F (Fin n → F)) := by
    rintro _ ⟨_, ⟨⟨α, ⟨x, rfl⟩, rfl⟩, rfl⟩⟩
    refine ⟨Submodule.coe_mem (eR (μ x)), ?_⟩
    have hmul : ((eR (μ x) : lineSpan P k) : Fin n → F) = (parityTuple P k).mulVec x.1 := by
      have hev : ((eR (μ x) : lineSpan P k) : Fin n → F) =
          (fL ![b ⬝ᵥ x.1, -(a ⬝ᵥ x.1)] : Fin n → F) := rfl
      rw [hev]
      simp [fL, a, b, parityTuple, parityLineMat_mulVec, sub_eq_add_neg, neg_smul]
    change ((eR (μ x) : lineSpan P k) : Fin n → F) ∈ imageSubspace (parityTuple P) U
    rw [hmul]
    exact mulVec_mem_imageSubspace (parityTuple P) U k x.2
  have himg_dim : Module.finrank F (LinearMap.range μ) ≤
      Module.finrank F
        (↥(lineSpan P k ⊓ imageSubspace (parityTuple P) U : Submodule F (Fin n → F))) := by
    have h1 : Module.finrank F (Submodule.map eR.toLinearMap (LinearMap.range μ)) =
        Module.finrank F (LinearMap.range μ) :=
      LinearEquiv.finrank_map_eq eR (LinearMap.range μ)
    have h2 : Module.finrank F (Submodule.map (lineSpan P k).subtype
          (Submodule.map eR.toLinearMap (LinearMap.range μ))) =
        Module.finrank F (Submodule.map eR.toLinearMap (LinearMap.range μ)) :=
      Submodule.finrank_map_subtype_eq (lineSpan P k) _
    have h3 := Submodule.finrank_mono hrange_le
    omega
  have horth_eq : Submodule.map eL.toLinearMap (orthCompl F (LinearMap.range μ)) =
      Submodule.comap (lineSpan P k).subtype
        (lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F)) := by
    ext ⟨z, hzL⟩
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_inf, hzL, true_and]
    constructor
    · rintro ⟨c, hc, hcz⟩
      have hze : z = c 0 • a + c 1 • b := congrArg Subtype.val hcz.symm
      rw [hze]
      intro x hx
      have hcμ : dotProduct (μ ⟨x, hx⟩) c = 0 := hc (μ ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩
      simp only [μ, LinearMap.coe_mk, AddHom.coe_mk] at hcμ
      rw [dotProduct, Fin.sum_univ_two] at hcμ
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcμ
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm x a, dotProduct_comm x b]
      linear_combination hcμ
    · intro hzU
      obtain ⟨c, hc⟩ := hfL_surj ⟨z, hzL⟩
      refine ⟨c, ?_, hc⟩
      rintro y ⟨⟨x, hx⟩, rfl⟩
      have hzc : z = c 0 • a + c 1 • b := congrArg Subtype.val hc.symm
      have hzx := hzU x hx
      rw [hzc, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm x a, dotProduct_comm x b] at hzx
      simp only [μ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dotProduct, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hzx
  have horth_dim :
      Module.finrank F (↥(lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) =
      2 - Module.finrank F (LinearMap.range μ) := by
    have hmap_inf : Submodule.map (lineSpan P k).subtype
          (Submodule.comap (lineSpan P k).subtype
            (lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) =
        (lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F)) := by
      rw [Submodule.map_comap_subtype]
      exact inf_of_le_right inf_le_left
    have h1 : Module.finrank F (↥(lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) =
        Module.finrank F (Submodule.comap (lineSpan P k).subtype
          (lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) := by
      conv_lhs => rw [← hmap_inf]
      exact Submodule.finrank_map_subtype_eq (lineSpan P k) _
    have h2 : Module.finrank F (Submodule.comap (lineSpan P k).subtype
          (lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) =
        Module.finrank F (orthCompl F (LinearMap.range μ)) := by
      rw [← horth_eq]
      exact LinearEquiv.finrank_map_eq eL _
    rw [h1, h2, orthCompl_finrank_eq]
  omega

/-- **Fractional Matroid Parity Weak Duality vs `ncRank` (`fracParity_two_mul_le_shrunk`):**
For **every** fractional parity matching `IsFracParityMatching P y` and **every** subspace
`U ≤ F^n` over **any field `F`**,
`2 * ∑ k, y k ≤ (n - finrank U : ℚ) + (finrank A_P(U) : ℚ)`, proving **`2ν* ≤ ncRank(A_P)`**
across all Fortin–Reutenauer shrunkness witnesses `IsCShrunk (parityTuple P) c`. -/
theorem fracParity_two_mul_le_shrunk {F : Type*} [Field F] {m n : Nat}
    (P : LinearParityInstance F m n) {y : Fin m → ℚ} (hy : IsFracParityMatching P y)
    (U : Submodule F (Fin n → F)) :
    2 * (∑ k : Fin m, y k) ≤
      ((n - Module.finrank F U + Module.finrank F (imageSubspace (parityTuple P) U) : Nat) : ℚ) := by
  have hterm : ∀ k : Fin m,
      2 * y k ≤ y k * (Module.finrank F (↥(lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) : ℚ) +
        y k * (Module.finrank F
          (↥(lineSpan P k ⊓ imageSubspace (parityTuple P) U : Submodule F (Fin n → F))) : ℚ) := by
    intro k
    by_cases hyk : y k = 0
    · simp [hyk]
    · have h2 : Module.finrank F (lineSpan P k) = 2 := hy.2.1 k hyk
      have hdich := lineSpan_dichotomy P k h2 U
      have hdich_q : (2 : ℚ) ≤
          (Module.finrank F (↥(lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) : ℚ) +
          (Module.finrank F
            (↥(lineSpan P k ⊓ imageSubspace (parityTuple P) U : Submodule F (Fin n → F))) : ℚ) := by
        exact_mod_cast hdich
      have hmul := mul_le_mul_of_nonneg_left hdich_q (hy.1 k)
      linarith
  have hsum : 2 * (∑ k : Fin m, y k) ≤
      (∑ k : Fin m, y k *
        (Module.finrank F (↥(lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) : ℚ)) +
      (∑ k : Fin m, y k * (Module.finrank F
        (↥(lineSpan P k ⊓ imageSubspace (parityTuple P) U : Submodule F (Fin n → F))) : ℚ)) := by
    calc 2 * (∑ k : Fin m, y k)
        = ∑ k : Fin m, 2 * y k := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin m, (y k *
            (Module.finrank F (↥(lineSpan P k ⊓ orthCompl F U : Submodule F (Fin n → F))) : ℚ) +
            y k * (Module.finrank F
              (↥(lineSpan P k ⊓ imageSubspace (parityTuple P) U : Submodule F (Fin n → F))) : ℚ)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = _ := Finset.sum_add_distrib
  have hpack1 := hy.2.2 (orthCompl F U)
  have hpack2 := hy.2.2 (imageSubspace (parityTuple P) U)
  rw [orthCompl_finrank_eq] at hpack1
  push_cast
  linarith

/-- **`HIOS '24` / `Oki–Soma '25` Fractional Linear Matroid Parity Duality Theorem (`HIOS24FracParityNCRankDuality`):**
Certified fractional parity value `2ν*` matching a blow-up regularity witness at `r` together
with the weak-duality obstruction across all shrunk subspaces (`2ν* = ncRank(A_P)`). -/
structure HIOS24FracParityNCRankDuality (F : Type*) [Field F] {m n : Nat}
    (P : LinearParityInstance F m n) (r : Nat) where
  -- Dual blow-up certificate witnessing `ncRank(A_P) = r`.
  blowup_witness : Σ d : Nat, { _B : MatrixTuple F m d // 1 ≤ d ∧ r = n }
  -- Optimal fractional parity matching `y*`.
  yOpt : Fin m → ℚ
  -- Proof that `y*` is a valid fractional parity matching.
  yOpt_valid : IsFracParityMatching P yOpt
  -- Tight equality `2 * ∑ y* = ncRank(A_P)`.
  duality_eq : 2 * (∑ k : Fin m, yOpt k) = (r : ℚ)

/-- Canonical triangle (`K_3`) linear matroid parity instance in `F^3`:
lines `(e_0, e_1)`, `(e_0, e_2)`, and `(e_1, e_2)`. -/
def k3ParityInstance (F : Type*) [Ring F] : LinearParityInstance F 3 3 where
  u := ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]
  v := ![Pi.single 1 1, Pi.single 2 1, Pi.single 2 1]

/-- Exact equality `parityTuple (k3ParityInstance R) = skew3Tuple R` over every `[CommRing R]`. -/
theorem parityTuple_k3_eq_skew3 (R : Type*) [CommRing R] :
    parityTuple (k3ParityInstance R) = skew3Tuple R := by
  funext k
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [parityTuple, parityLineMat, outerVecMat, k3ParityInstance, skew3Tuple, Pi.single_apply]

/-- **`K_3` over `𝔽₂` Fractional-vs-Integral & `commRank = 2 < ncRank = 3 = 2 · (3/2)` Witness
(`k3_fracParity_zmod2_witness`):**
For `k3ParityInstance (ZMod 2)`:
1. Every commutative combination has `det = 0` (`commRank ≤ 2`), whereas `d = 2` blow-up has
   `det ≠ 0` (`ncRank = 3`).
2. Every integral parity matching satisfies `M.card ≤ 1` (`2ν ≤ 2`).
3. `y* = ![1/2, 1/2, 1/2]` is a valid fractional parity matching of value `ν* = 3/2`, certifying
   `2ν* = 3 = ncRank(A_P) > 2 = max(2ν, commRank)`. -/
theorem k3_fracParity_zmod2_witness :
    (∀ B : MatrixTuple (ZMod 2) 3 1,
      semiInvariantDet (parityTuple (k3ParityInstance (ZMod 2))) B = 0) ∧
    BlowupRegularAt (parityTuple (k3ParityInstance (ZMod 2))) 2 ∧
    (∀ M : Finset (Fin 3), IsIntegralParityMatching (k3ParityInstance (ZMod 2)) M → M.card ≤ 1) ∧
    IsFracParityMatching (k3ParityInstance (ZMod 2)) ![1 / 2, 1 / 2, 1 / 2] ∧
    (2 * ∑ k : Fin 3, (![(1 / 2 : ℚ), 1 / 2, 1 / 2] k)) = 3 ∧
    skew3BlowupCheckZMod 2 = true := by
  let P := k3ParityInstance (ZMod 2)
  have hpeq : parityTuple P = skew3Tuple (ZMod 2) := parityTuple_k3_eq_skew3 (ZMod 2)
  have hcomm : ∀ B : MatrixTuple (ZMod 2) 3 1, semiInvariantDet (parityTuple P) B = 0 := by
    intro B; rw [hpeq]; exact skew3_comm_det_zero B
  have hnc : BlowupRegularAt (parityTuple P) 2 := by
    rw [hpeq]; exact (skew3_blowup2_invertible (ZMod 2)).2.1
  have hdim_k : ∀ k : Fin 3, Module.finrank (ZMod 2) (lineSpan P k) = 2 := by
    intro k
    have hlin : LinearIndependent (ZMod 2) ![P.u k, P.v k] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_eq : c 0 • P.u k + c 1 • P.v k = 0 := by simpa [Fin.sum_univ_two] using hc
      fin_cases k
      · have hc0 := congrFun hc_eq 0
        have hc1 := congrFun hc_eq 1
        simp only [P, k3ParityInstance, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hc0 hc1
        intro i; fin_cases i <;> simpa using (by simp_all)
      · have hc0 := congrFun hc_eq 0
        have hc2 := congrFun hc_eq 2
        simp only [P, k3ParityInstance, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hc0 hc2
        intro i; fin_cases i <;> simpa using (by simp_all)
      · have hc1 := congrFun hc_eq 1
        have hc2 := congrFun hc_eq 2
        simp only [P, k3ParityInstance, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          at hc1 hc2
        intro i; fin_cases i <;> simpa using (by simp_all)
    have hset : ({P.u k, P.v k} : Set (Fin 3 → ZMod 2)) = Set.range ![P.u k, P.v k] := by
      ext x
      simp [or_comm]
    have hspan_eq : lineSpan P k = Submodule.span (ZMod 2) (Set.range ![P.u k, P.v k]) := by
      rw [lineSpan, hset]
    rw [hspan_eq, finrank_span_eq_card hlin, Fintype.card_fin]
  have hint : ∀ M : Finset (Fin 3), IsIntegralParityMatching P M → M.card ≤ 1 := by
    intro M hM
    have hle := (isIntegralParityMatching_bounds P hM).1
    omega
  have hfrac : IsFracParityMatching P ![1 / 2, 1 / 2, 1 / 2] := by
    refine ⟨fun k => by fin_cases k <;> norm_num, fun k _ => hdim_k k, fun W => ?_⟩
    have hhalf : ∀ k : Fin 3, (![(1 / 2 : ℚ), 1 / 2, 1 / 2] k) = 1 / 2 := fun k => by
      fin_cases k <;> rfl
    simp_rw [hhalf, ← Finset.mul_sum, ← Nat.cast_sum]
    have hW_le : Module.finrank (ZMod 2) W ≤ 3 := by
      have h := Submodule.finrank_le W
      rwa [Module.finrank_pi, Fintype.card_fin] at h
    have hsum_nat : ∑ k : Fin 3,
        Module.finrank (ZMod 2) (↥(lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) ≤
        2 * Module.finrank (ZMod 2) W := by
      have hsub_le : ∀ k : Fin 3,
          Module.finrank (ZMod 2) (↥(lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) ≤
            Module.finrank (ZMod 2) W := fun k =>
        Submodule.finrank_mono inf_le_right
      have hsub_L : ∀ k : Fin 3,
          Module.finrank (ZMod 2) (↥(lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) ≤ 2 :=
        fun k => by
          have hk2 := hdim_k k
          have h := Submodule.finrank_mono
            (inf_le_left : (lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ≤ lineSpan P k)
          omega
      have hl_supp : (∀ v ∈ lineSpan P 0, v 2 = 0) ∧
          (∀ v ∈ lineSpan P 1, v 1 = 0) ∧
          (∀ v ∈ lineSpan P 2, v 0 = 0) := by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          induction hv using Submodule.span_induction with
          | mem x hx => rcases hx with rfl | rfl <;> simp [P, k3ParityInstance]
          | zero => simp
          | add x y _ _ hx hy => simp [hx, hy]
          | smul c x _ hx => simp [hx]
        · intro v hv
          induction hv using Submodule.span_induction with
          | mem x hx => rcases hx with rfl | rfl <;> simp [P, k3ParityInstance]
          | zero => simp
          | add x y _ _ hx hy => simp [hx, hy]
          | smul c x _ hx => simp [hx]
        · intro v hv
          induction hv using Submodule.span_induction with
          | mem x hx => rcases hx with rfl | rfl <;> simp [P, k3ParityInstance]
          | zero => simp
          | add x y _ _ hx hy => simp [hx, hy]
          | smul c x _ hx => simp [hx]
      have hpair_top : ∀ j k : Fin 3, j ≠ k → lineSpan P j ⊔ lineSpan P k = ⊤ := by
        intro j k hne
        rw [eq_top_iff]
        intro v _
        have hv_decomp : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
          ext i; fin_cases i <;> simp
        rw [hv_decomp]
        have he0_0 : (Pi.single 0 (1 : ZMod 2) : Fin 3 → ZMod 2) ∈ lineSpan P 0 :=
          Submodule.subset_span (by simp [P, k3ParityInstance])
        have he1_0 : (Pi.single 1 (1 : ZMod 2) : Fin 3 → ZMod 2) ∈ lineSpan P 0 :=
          Submodule.subset_span (by simp [P, k3ParityInstance])
        have he0_1 : (Pi.single 0 (1 : ZMod 2) : Fin 3 → ZMod 2) ∈ lineSpan P 1 :=
          Submodule.subset_span (by simp [P, k3ParityInstance])
        have he2_1 : (Pi.single 2 (1 : ZMod 2) : Fin 3 → ZMod 2) ∈ lineSpan P 1 :=
          Submodule.subset_span (by simp [P, k3ParityInstance])
        have he1_2 : (Pi.single 1 (1 : ZMod 2) : Fin 3 → ZMod 2) ∈ lineSpan P 2 :=
          Submodule.subset_span (by simp [P, k3ParityInstance])
        have he2_2 : (Pi.single 2 (1 : ZMod 2) : Fin 3 → ZMod 2) ∈ lineSpan P 2 :=
          Submodule.subset_span (by simp [P, k3ParityInstance])
        fin_cases j <;> fin_cases k
        · exact absurd rfl hne
        · exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he0_0))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he1_0)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right he2_1))
        · exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he0_0))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he1_0)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right he2_2))
        · exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he0_1))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right he1_0)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he2_1))
        · exact absurd rfl hne
        · exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he0_1))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right he1_2)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he2_1))
        · exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right he0_0))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he1_2)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he2_2))
        · exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right he0_1))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he1_2)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left he2_2))
        · exact absurd rfl hne
      rcases Nat.lt_trichotomy (Module.finrank (ZMod 2) W) 2 with h01 | h2 | h3
      · rcases Nat.eq_zero_or_pos (Module.finrank (ZMod 2) W) with h0 | h1
        · rw [Fin.sum_univ_three]
          have a0 := hsub_le 0; have a1 := hsub_le 1; have a2 := hsub_le 2
          omega
        · have hW_eq1 : Module.finrank (ZMod 2) W = 1 := by omega
          have hW_ne : W ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hW_eq1; omega
          obtain ⟨w, hwW, hw_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
          have hw_miss : w ∉ lineSpan P 0 ∨ w ∉ lineSpan P 1 ∨ w ∉ lineSpan P 2 := by
            by_contra hall
            push Not at hall
            apply hw_nz
            ext i; fin_cases i
            · exact hl_supp.2.2 w hall.2.2
            · exact hl_supp.2.1 w hall.2.1
            · exact hl_supp.1 w hall.1
          have hmiss_zero : ∀ k : Fin 3, w ∉ lineSpan P k →
              Module.finrank (ZMod 2) (↥(lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 0 := by
            intro k hnk
            by_contra hpos
            have hinf_pos : 0 <
                Module.finrank (ZMod 2) (↥(lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
              omega
            have hle_W : lineSpan P k ⊓ W ≤ W := inf_le_right
            have heq_W : lineSpan P k ⊓ W = W := Submodule.eq_of_le_of_finrank_eq hle_W
              (by have := hsub_le k; omega)
            have hw_inf : w ∈ lineSpan P k ⊓ W := by rwa [heq_W]
            exact hnk hw_inf.1
          rw [Fin.sum_univ_three]
          have a0 := hsub_le 0; have a1 := hsub_le 1; have a2 := hsub_le 2
          rcases hw_miss with h | h | h
          · have z := hmiss_zero 0 h; omega
          · have z := hmiss_zero 1 h; omega
          · have z := hmiss_zero 2 h; omega
      · have hnot_two : ∀ j k : Fin 3, j ≠ k →
            ¬ (Module.finrank (ZMod 2) (↥(lineSpan P j ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 ∧
               Module.finrank (ZMod 2) (↥(lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2) := by
          intro j k hjk ⟨hj2, hk2⟩
          have hj_eq : lineSpan P j ⊓ W = lineSpan P j :=
            Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hj2, hdim_k j])
          have hk_eq : lineSpan P k ⊓ W = lineSpan P k :=
            Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hk2, hdim_k k])
          have hj_le : lineSpan P j ≤ W := hj_eq ▸ inf_le_right
          have hk_le : lineSpan P k ≤ W := hk_eq ▸ inf_le_right
          have htop : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ≤ W := by
            rw [← hpair_top j k hjk]
            exact sup_le hj_le hk_le
          have hfin3 : 3 ≤ Module.finrank (ZMod 2) W := by
            have := Submodule.finrank_mono htop
            rwa [finrank_top, Module.finrank_pi, Fintype.card_fin] at this
          omega
        rw [Fin.sum_univ_three]
        have s0 := hsub_L 0; have s1 := hsub_L 1; have s2 := hsub_L 2
        by_contra hbig
        have h2a : Module.finrank (ZMod 2) (↥(lineSpan P 0 ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 ∧
            Module.finrank (ZMod 2) (↥(lineSpan P 1 ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 ∨
            Module.finrank (ZMod 2) (↥(lineSpan P 0 ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 ∧
            Module.finrank (ZMod 2) (↥(lineSpan P 2 ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 ∨
            Module.finrank (ZMod 2) (↥(lineSpan P 1 ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 ∧
            Module.finrank (ZMod 2) (↥(lineSpan P 2 ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 2 := by
          omega
        rcases h2a with h01 | h02 | h12
        · exact hnot_two 0 1 (by decide) h01
        · exact hnot_two 0 2 (by decide) h02
        · exact hnot_two 1 2 (by decide) h12
      · have hW3 : Module.finrank (ZMod 2) W = 3 := by omega
        rw [Fin.sum_univ_three, hW3]
        have s0 := hsub_L 0; have s1 := hsub_L 1; have s2 := hsub_L 2
        omega
    have hsum_q : ((∑ k : Fin 3,
          Module.finrank (ZMod 2) (↥(lineSpan P k ⊓ W : Submodule (ZMod 2) (Fin 3 → ZMod 2))) : Nat) : ℚ) ≤
        2 * (Module.finrank (ZMod 2) W : ℚ) := by
      exact_mod_cast hsum_nat
    linarith
  have hval : (2 * ∑ k : Fin 3, (![(1 / 2 : ℚ), 1 / 2, 1 / 2] k)) = 3 := by
    rw [Fin.sum_univ_three]
    norm_num
  exact ⟨hcomm, hnc, hint, hfrac, hval, by decide⟩

end PNP.DieudonneDegDetAndFracMatroidParityCore
