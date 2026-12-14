/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

/-!
# Dhar-Dvir (2024) Hasse Multiplicity and EVAL Matrix Rank Core

This module provides a standalone, characteristic-free Lean 4 formalization of Sections 6.1 and 6.2
of Manik Dhar and Zeev Dvir, *"Linear Hashing with ell_infinity guarantees and two-sided Kakeya
bounds"* (TheoretiCS Vol. 3 Art. 8, DOI `10.46298/theoretics.24.8`; FOCS 2022, DOI
`10.1109/focs54457.2022.00047`), generalized directly to arbitrary flat dimension `k >= 1`:

1. **Exponent Tuples and Monomial Counting (`Section 1`):**
   - Defines exponent weights `expWt`, bounded-degree monomial index sets `monomSet n d` (`W_{d,n}`)
     of exact cardinality `Nat.choose (d + n) n`, and Hasse derivative index sets `derivSet n m` of
     cardinality `Nat.choose (m - 1 + n) n` for `m >= 1`.
2. **Characteristic-Free Multivariate Hasse Derivatives and Multiplicities (`Section 2`):**
   - Defines `mvHasseDeriv`, Taylor shift `shiftPoly`, vanishing to order `m` (`vanishesToOrder`),
     and exact multiplicity `polyMult` over arbitrary commutative rings and fields of any
     characteristic.
   - Proves the Taylor coefficient identity (`coeff_shiftPoly_eq_eval_hasseDeriv`), the iterated
     Hasse chain rule (`lemma_6_2_hasse_iter`, Lemma 6.2), composition monotonicity
     (`lemma_6_4_vanishesToOrder_comp` and `lemma_6_4_polyMult_comp`, Lemma 6.4), and the
     multiplicity Schwartz-Zippel bound (`lemma_6_5_mult_schwartz_zippel`, Lemma 6.5).
3. **Coefficient Matrices, `F`-Rank, and `EVAL^m(S, W)` Rank Bounds (`Section 3`):**
   - Defines the base-field column rank `fRank`, the `k`-variable polynomial coefficient matrix
     `coeffMat` (Definition 6.6) with `fRank E = (coeffMat d E).rank`, and the derivative
     evaluation matrix `evalMat` (`EVAL^m(S, W)`, Definition 6.7).
   - Proves full rank on `VSet` (`lemma_6_8_evalMat_VSet_fRank`, Lemma 6.8, fixing the p. 24
     `M_{d,n}` vs `W_{d,n}` typo and the `n = 0` boundary), full rank on `VFullSet`
     (`lemma_6_9_evalMat_VFullSet_fRank`, Lemma 6.9 for all `k <= n`), `GL_n(F)` rank invariance
     (`claim_6_11_evalMat_gl_action_fRank`, Claim 6.11 via Lemma 6.4), row-sampling rank lower
     bounds (`lemma_6_10_evalMat_subset_fRank_nat`, Lemma 6.10), and the good monomial subset
     extraction (`corollary_6_12_good_monom_subset`, Corollary 6.12).
-/

namespace PNP.DD24EvalMatrixRankCore

open MvPolynomial
open scoped BigOperators Matrix

/-! ## Section 1: Exponent Tuples, Weights, and Monomial Counting -/

/-- Total weight (sum of entries) of a finitely supported exponent tuple in `Fin n ->_0 Nat`. -/
def expWt {n : ℕ} (e : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, e i

/-- The weight of the zero exponent tuple is `0`. -/
@[simp]
theorem expWt_zero (n : ℕ) : expWt (0 : Fin n →₀ ℕ) = 0 := by
  simp [expWt]

/-- Exponent weight is additive under pointwise addition. -/
@[simp]
theorem expWt_add {n : ℕ} (e₁ e₂ : Fin n →₀ ℕ) :
    expWt (e₁ + e₂) = expWt e₁ + expWt e₂ := by
  simp [expWt, Finset.sum_add_distrib]

/-- Exponent weight of a single-variable monomial exponent. -/
@[simp]
theorem expWt_single {n : ℕ} (i : Fin n) (a : ℕ) :
    expWt (Finsupp.single i a) = a := by
  simp [expWt, Finsupp.single_apply]

/-- Exponent weight agrees with `Finsupp.sum`. -/
theorem expWt_eq_finsupp_sum {n : ℕ} (e : Fin n →₀ ℕ) :
    expWt e = e.sum (fun _ k => k) := by
  rw [expWt, Finsupp.sum_fintype]
  intro _
  rfl

/-- Componentwise order on exponent tuples implies inequality of total weights. -/
theorem expWt_le_of_le {n : ℕ} {e₁ e₂ : Fin n →₀ ℕ} (h : e₁ ≤ e₂) :
    expWt e₁ ≤ expWt e₂ :=
  Finset.sum_le_sum fun i _ => h i

/-- Subtracting a smaller exponent tuple subtracts total weights. -/
theorem expWt_sub_of_le {n : ℕ} {e₁ e₂ : Fin n →₀ ℕ} (h : e₁ ≤ e₂) :
    expWt (e₂ - e₁) = expWt e₂ - expWt e₁ := by
  have hadd : e₂ - e₁ + e₁ = e₂ := tsub_add_cancel_of_le h
  have hwt := congrArg expWt hadd
  rw [expWt_add] at hwt
  omega

/-- Each coordinate of an exponent tuple is bounded by its total weight. -/
theorem apply_le_expWt {n : ℕ} (e : Fin n →₀ ℕ) (i : Fin n) :
    e i ≤ expWt e :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Every exponent in the support of a polynomial has weight at most its `totalDegree`. -/
theorem expWt_le_totalDegree {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} {e : Fin n →₀ ℕ} (he : e ∈ f.support) :
    expWt e ≤ f.totalDegree := by
  rw [expWt_eq_finsupp_sum]
  exact MvPolynomial.le_totalDegree he

/-- Total degree is bounded by `d` iff every support monomial has weight at most `d`. -/
theorem totalDegree_le_iff_expWt {R : Type*} [CommSemiring R] {n d : ℕ}
    {f : MvPolynomial (Fin n) R} :
    f.totalDegree ≤ d ↔ ∀ e ∈ f.support, expWt e ≤ d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  refine ⟨fun h e he => ?_, fun h e he => ?_⟩
  · rw [expWt_eq_finsupp_sum]
    exact h e he
  · rw [← expWt_eq_finsupp_sum]
    exact h e he

/-- The finite set `W_{d,n}` of all `n`-variable exponent tuples of total weight at most `d`. -/
noncomputable def monomSet (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).image
    Finsupp.equivFunOnFinite.symm).filter (fun e => expWt e ≤ d)

/-- Membership in `monomSet n d` is equivalent to `expWt e <= d`. -/
@[simp]
theorem mem_monomSet {n d : ℕ} {e : Fin n →₀ ℕ} :
    e ∈ monomSet n d ↔ expWt e ≤ d := by
  simp only [monomSet, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  refine ⟨fun i => e i, fun i => ?_, ?_⟩
  · exact Nat.lt_succ_of_le ((apply_le_expWt e i).trans hle)
  · ext i
    rfl

/-- For `n = 0`, `monomSet 0 d` is the singleton `{0}`. -/
theorem monomSet_zero_left (d : ℕ) : monomSet 0 d = {0} := by
  ext e
  simp only [mem_monomSet, Finset.mem_singleton]
  constructor
  · intro _
    ext i
    exact Fin.elim0 i
  · intro h
    subst h
    simp

/-- For `d = 0`, `monomSet n 0` is the singleton `{0}`. -/
theorem monomSet_zero_right (n : ℕ) : monomSet n 0 = {0} := by
  ext e
  simp only [mem_monomSet, Finset.mem_singleton, Nat.le_zero]
  constructor
  · intro h
    ext i
    have hi := apply_le_expWt e i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · intro h
    subst h
    simp

/-- Prepend a leading exponent coordinate to a finitely supported tuple. -/
noncomputable def consExp {n : ℕ} (a : ℕ) (e : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons a (fun i => e i))

/-- Leading coordinate of `consExp a e` is `a`. -/
@[simp]
theorem consExp_zero {n : ℕ} (a : ℕ) (e : Fin n →₀ ℕ) : consExp a e 0 = a := rfl

/-- Tail coordinates of `consExp a e` are `e i`. -/
@[simp]
theorem consExp_succ {n : ℕ} (a : ℕ) (e : Fin n →₀ ℕ) (i : Fin n) :
    consExp a e i.succ = e i := rfl

/-- Weight of `consExp a e` is `a + expWt e`. -/
@[simp]
theorem expWt_consExp {n : ℕ} (a : ℕ) (e : Fin n →₀ ℕ) :
    expWt (consExp a e) = a + expWt e := by
  simp [expWt, Fin.sum_univ_succ]

/-- Tail projection of a finitely supported tuple on `Fin (n + 1)`. -/
noncomputable def tailExp {n : ℕ} (e : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => e i.succ)

/-- Coordinates of `tailExp e` are `e i.succ`. -/
@[simp]
theorem tailExp_apply {n : ℕ} (e : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    tailExp e i = e i.succ := rfl

/-- Reconstructing an exponent tuple from its head and tail. -/
theorem consExp_head_tail {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    consExp (e 0) (tailExp e) = e := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

/-- Cardinality of `monomSet n d` equals `Nat.choose (d + n) n`. -/
theorem card_monomSet (n d : ℕ) : (monomSet n d).card = Nat.choose (d + n) n := by
  induction n generalizing d with
  | zero =>
    simp [monomSet_zero_left]
  | succ n ih =>
    induction d with
    | zero =>
      simp [monomSet_zero_right]
    | succ d ihd =>
      let S₀ := (monomSet (n + 1) (d + 1)).filter (fun e => e 0 = 0)
      let S₁ := (monomSet (n + 1) (d + 1)).filter (fun e => e 0 ≠ 0)
      have hsplit : (monomSet (n + 1) (d + 1)).card = S₀.card + S₁.card := by
        simpa [S₀, S₁] using
          (Finset.card_filter_add_card_filter_not (s := monomSet (n + 1) (d + 1))
            (p := fun e => e 0 = 0)).symm
      have hS₀ : S₀.card = (monomSet n (d + 1)).card := by
        refine Finset.card_bij (fun e _ => tailExp e) ?_ ?_ ?_
        · intro e he
          simp only [S₀, Finset.mem_filter, mem_monomSet] at he ⊢
          have hwt : expWt e = e 0 + expWt (tailExp e) := by
            simpa [consExp_head_tail] using expWt_consExp (e 0) (tailExp e)
          omega
        · intro e₁ he₁ e₂ he₂ hEq
          simp only [S₀, Finset.mem_filter] at he₁ he₂
          rw [← consExp_head_tail e₁, ← consExp_head_tail e₂, he₁.2, he₂.2, hEq]
        · intro e he
          refine ⟨consExp 0 e, ?_, ?_⟩
          · simp only [S₀, Finset.mem_filter, mem_monomSet] at he ⊢
            exact ⟨by simpa using he, by simp⟩
          · ext i; simp
      have hS₁ : S₁.card = (monomSet (n + 1) d).card := by
        refine Finset.card_bij (fun e _ => consExp (e 0 - 1) (tailExp e)) ?_ ?_ ?_
        · intro e he
          simp only [S₁, Finset.mem_filter, mem_monomSet] at he ⊢
          have hwt : expWt e = e 0 + expWt (tailExp e) := by
            simpa [consExp_head_tail] using expWt_consExp (e 0) (tailExp e)
          have hpos : 1 ≤ e 0 := Nat.pos_of_ne_zero he.2
          simp only [expWt_consExp]
          omega
        · intro e₁ he₁ e₂ he₂ hEq
          simp only [S₁, Finset.mem_filter] at he₁ he₂
          have h0 : e₁ 0 - 1 = e₂ 0 - 1 := by
            have := congrArg (fun f => f 0) hEq
            simpa using this
          have h0' : e₁ 0 = e₂ 0 := by
            have h1 := Nat.pos_of_ne_zero he₁.2
            have h2 := Nat.pos_of_ne_zero he₂.2
            omega
          have ht : tailExp e₁ = tailExp e₂ := by
            ext i
            have := congrArg (fun f => f i.succ) hEq
            simpa using this
          rw [← consExp_head_tail e₁, ← consExp_head_tail e₂, h0', ht]
        · intro e he
          refine ⟨consExp (e 0 + 1) (tailExp e), ?_, ?_⟩
          · simp only [S₁, Finset.mem_filter, mem_monomSet] at he ⊢
            have hwt : expWt e = e 0 + expWt (tailExp e) := by
              simpa [consExp_head_tail] using expWt_consExp (e 0) (tailExp e)
            exact ⟨by simp only [expWt_consExp]; omega, by simp⟩
          · ext i
            refine Fin.cases ?_ ?_ i <;> simp
      rw [hsplit, hS₀, hS₁, ih (d + 1), ihd]
      have h1 : d + 1 + n = d + n + 1 := by omega
      have h2 : d + (n + 1) = d + n + 1 := by omega
      have h3 : d + 1 + (n + 1) = (d + n + 1) + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ (d + n + 1) n).symm

/-- Alternative binomial form `Nat.choose (d + n) d` for `card_monomSet`. -/
theorem card_monomSet_eq_choose_d (n d : ℕ) :
    (monomSet n d).card = Nat.choose (d + n) d := by
  rw [card_monomSet, ← Nat.choose_symm_add]

/-- The finite set of Hasse derivative multi-indices of weight strictly less than `m`. -/
noncomputable def derivSet (n m : ℕ) : Finset (Fin n →₀ ℕ) :=
  match m with
  | 0 => ∅
  | m' + 1 => monomSet n m'

/-- Membership in `derivSet n m` is equivalent to `expWt j < m`. -/
@[simp]
theorem mem_derivSet {n m : ℕ} {j : Fin n →₀ ℕ} :
    j ∈ derivSet n m ↔ expWt j < m := by
  cases m with
  | zero => simp [derivSet]
  | succ m' =>
    simp [derivSet]

/-- Cardinality of `derivSet n m` for `m >= 1` is `Nat.choose (m - 1 + n) n`. -/
theorem card_derivSet {n m : ℕ} (hm : 1 ≤ m) :
    (derivSet n m).card = Nat.choose (m - 1 + n) n := by
  cases m with
  | zero => omega
  | succ m' =>
    simp [derivSet, card_monomSet]

/-! ## Section 2: Characteristic-Free Multivariate Hasse Derivatives and Multiplicities -/

/-- Multivariate Hasse derivative `f^{(j)}` over an arbitrary commutative semiring (Definition 6.1). -/
noncomputable def mvHasseDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (j : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ e ∈ f.support,
    if j ≤ e then
      MvPolynomial.monomial (e - j) (((∏ i : Fin n, Nat.choose (e i) (j i) : ℕ) : R) * f.coeff e)
    else 0

/-- Exact coefficient formula for `mvHasseDeriv j f`. -/
theorem coeff_mvHasseDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (j a : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) :
    (mvHasseDeriv j f).coeff a =
      ((∏ i : Fin n, Nat.choose (a i + j i) (j i) : ℕ) : R) * f.coeff (a + j) := by
  unfold mvHasseDeriv
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : a + j ∈ f.support
  · rw [Finset.sum_eq_single (a + j)]
    · have hle : j ≤ a + j := le_add_self
      simp [hle]
    · intro e _ hne
      by_cases hle : j ≤ e
      · have hne' : e - j ≠ a := by
          intro hEq
          apply hne
          rw [← hEq, tsub_add_cancel_of_le hle]
        simp [hle, hne']
      · simp [hle]
    · intro habs
      exact absurd hmem habs
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun e he => ?_
    by_cases hle : j ≤ e
    · have hne' : e - j ≠ a := by
        intro hEq
        apply hmem
        rw [← hEq, tsub_add_cancel_of_le hle]
        exact he
      simp [hle, hne']
    · simp [hle]

/-- The `0`-th Hasse derivative is the identity. -/
@[simp]
theorem mvHasseDeriv_zero_idx {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv 0 f = f := by
  ext a
  simp [coeff_mvHasseDeriv]

/-- Hasse derivative of `0` is `0`. -/
@[simp]
theorem mvHasseDeriv_zero {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n →₀ ℕ) :
    mvHasseDeriv j (0 : MvPolynomial (Fin n) R) = 0 := by
  ext a
  rw [coeff_mvHasseDeriv]
  simp

/-- Hasse derivatives are additive. -/
theorem mvHasseDeriv_add {R : Type*} [CommSemiring R] {n : ℕ}
    (j : Fin n →₀ ℕ) (f g : MvPolynomial (Fin n) R) :
    mvHasseDeriv j (f + g) = mvHasseDeriv j f + mvHasseDeriv j g := by
  ext a
  simp [coeff_mvHasseDeriv, mul_add]

/-- Hasse derivatives commute with scalar multiplication. -/
theorem mvHasseDeriv_smul {R : Type*} [CommSemiring R] {n : ℕ}
    (j : Fin n →₀ ℕ) (c : R) (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv j (c • f) = c • mvHasseDeriv j f := by
  ext a
  simp only [MvPolynomial.coeff_smul, coeff_mvHasseDeriv, smul_eq_mul]
  ring

/-- Hasse derivatives commute with negation over a commutative ring. -/
theorem mvHasseDeriv_neg {R : Type*} [CommRing R] {n : ℕ}
    (j : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv j (-f) = -mvHasseDeriv j f := by
  ext a
  simp [coeff_mvHasseDeriv]

/-- Hasse derivatives commute with subtraction over a commutative ring. -/
theorem mvHasseDeriv_sub {R : Type*} [CommRing R] {n : ℕ}
    (j : Fin n →₀ ℕ) (f g : MvPolynomial (Fin n) R) :
    mvHasseDeriv j (f - g) = mvHasseDeriv j f - mvHasseDeriv j g := by
  ext a
  simp [coeff_mvHasseDeriv, mul_sub]

/-- Hasse derivative as an `R`-linear map. -/
noncomputable def mvHasseDerivLin {R : Type*} [CommSemiring R] {n : ℕ}
    (j : Fin n →₀ ℕ) : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun := mvHasseDeriv j
  map_add' := mvHasseDeriv_add j
  map_smul' := mvHasseDeriv_smul j

/-- Hasse derivatives commute with finite sums. -/
theorem mvHasseDeriv_sum {R : Type*} [CommSemiring R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (j : Fin n →₀ ℕ) (g : ι → MvPolynomial (Fin n) R) :
    mvHasseDeriv j (∑ i ∈ s, g i) = ∑ i ∈ s, mvHasseDeriv j (g i) :=
  map_sum (mvHasseDerivLin j) g s

/-- Hasse derivative of a monomial. -/
theorem mvHasseDeriv_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (j e : Fin n →₀ ℕ) (c : R) :
    mvHasseDeriv j (MvPolynomial.monomial e c) =
      if j ≤ e then
        MvPolynomial.monomial (e - j) (((∏ i : Fin n, Nat.choose (e i) (j i) : ℕ) : R) * c)
      else 0 := by
  ext a
  rw [coeff_mvHasseDeriv]
  by_cases hle : j ≤ e
  · simp only [hle, ↓reduceIte, MvPolynomial.coeff_monomial]
    by_cases hEq : e - j = a
    · have hadd : e = a + j := by rw [← hEq, tsub_add_cancel_of_le hle]
      subst hadd
      simp
    · have hne : e ≠ a + j := by
        intro h
        apply hEq
        rw [h, add_tsub_cancel_right]
      simp [hEq, hne]
  · have hne : e ≠ a + j := fun hEq => hle (hEq ▸ le_add_self)
    simp [hle, hne]

/-- Hasse derivatives commute with coefficient ring homomorphisms. -/
theorem mvHasseDeriv_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (j : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv j (MvPolynomial.map φ f) = MvPolynomial.map φ (mvHasseDeriv j f) := by
  ext a
  rw [coeff_mvHasseDeriv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, coeff_mvHasseDeriv,
    map_mul, map_natCast]

/-- Taking the `j`-th Hasse derivative lowers total degree by at least `expWt j`. -/
theorem totalDegree_mvHasseDeriv_le {R : Type*} [CommSemiring R] {n : ℕ}
    (j : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) :
    (mvHasseDeriv j f).totalDegree ≤ f.totalDegree - expWt j := by
  rw [totalDegree_le_iff_expWt]
  intro a ha
  have hne : (mvHasseDeriv j f).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  rw [coeff_mvHasseDeriv] at hne
  have hcoeff : f.coeff (a + j) ≠ 0 := right_ne_zero_of_mul hne
  have hmem : a + j ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff
  have hdeg := expWt_le_totalDegree hmem
  rw [expWt_add] at hdeg
  omega

/-- Any Hasse derivative of weight exceeding `f.totalDegree` is identically zero. -/
theorem mvHasseDeriv_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R] {n : ℕ}
    {j : Fin n →₀ ℕ} {f : MvPolynomial (Fin n) R} (h : f.totalDegree < expWt j) :
    mvHasseDeriv j f = 0 := by
  ext a
  rw [coeff_mvHasseDeriv]
  have hzero : f.coeff (a + j) = 0 := by
    by_contra hne
    have hdeg := expWt_le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [expWt_add] at hdeg
    omega
  rw [hzero, mul_zero]
  rfl

/-- Lemma 6.2 (iterated Hasse derivatives): `(f^{(i)})^{(j)} = prod_r choose(i_r + j_r, i_r) * f^{(i + j)}`. -/
theorem lemma_6_2_hasse_iter {R : Type*} [CommSemiring R] {n : ℕ}
    (i j : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) :
    mvHasseDeriv j (mvHasseDeriv i f) =
      ((∏ r : Fin n, Nat.choose (i r + j r) (i r) : ℕ) : R) • mvHasseDeriv (i + j) f := by
  ext a
  rw [coeff_mvHasseDeriv, coeff_mvHasseDeriv, MvPolynomial.coeff_smul, coeff_mvHasseDeriv,
    smul_eq_mul]
  have hcomb :
      (∏ r : Fin n, Nat.choose (a r + j r) (j r)) *
        (∏ r : Fin n, Nat.choose (a r + j r + i r) (i r)) =
      (∏ r : Fin n, Nat.choose (i r + j r) (i r)) *
        (∏ r : Fin n, Nat.choose (a r + (i r + j r)) (i r + j r)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 : a r + j r + i r = a r + (i r + j r) := by omega
    rw [h1]
    have hmul := Nat.choose_mul (n := a r + (i r + j r)) (k := i r + j r) (s := i r)
      (Nat.le_add_right _ _)
    have hsub1 : a r + (i r + j r) - i r = a r + j r := by omega
    have hsub2 : i r + j r - i r = j r := by omega
    rw [hsub1, hsub2] at hmul
    linarith
  have hadd : a + j + i = a + (i + j) := by
    ext r
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  rw [hadd]
  have hcast :
      (((∏ r : Fin n, Nat.choose (a r + j r) (j r) : ℕ) : R) *
        ((∏ r : Fin n, Nat.choose (a r + j r + i r) (i r) : ℕ) : R)) =
      (((∏ r : Fin n, Nat.choose (i r + j r) (i r) : ℕ) : R) *
        ((∏ r : Fin n, Nat.choose (a r + (i r + j r)) (i r + j r) : ℕ) : R)) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hcomb]
  calc
    ((∏ r : Fin n, Nat.choose (a r + j r) (j r) : ℕ) : R) *
        (((∏ r : Fin n, Nat.choose (a r + j r + i r) (i r) : ℕ) : R) *
          f.coeff (a + (i + j)))
      = (((∏ r : Fin n, Nat.choose (a r + j r) (j r) : ℕ) : R) *
          ((∏ r : Fin n, Nat.choose (a r + j r + i r) (i r) : ℕ) : R)) *
          f.coeff (a + (i + j)) := by ring
    _ = (((∏ r : Fin n, Nat.choose (i r + j r) (i r) : ℕ) : R) *
          ((∏ r : Fin n, Nat.choose (a r + (i r + j r)) (i r + j r) : ℕ) : R)) *
          f.coeff (a + (i + j)) := by rw [hcast]
    _ = ((∏ r : Fin n, Nat.choose (i r + j r) (i r) : ℕ) : R) *
          (((∏ r : Fin n, Nat.choose (a r + (i r + j r)) (i r + j r) : ℕ) : R) *
            f.coeff (a + (i + j))) := by ring

/-- Taylor translation `z |-> f(a + z)` of a multivariate polynomial at `a`. -/
noncomputable def shiftPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i) f

/-- `shiftPoly a` as an `R`-algebra homomorphism. -/
noncomputable def shiftPolyAlgHom {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i)

/-- Evaluative equality between `shiftPolyAlgHom` and `shiftPoly`. -/
@[simp]
theorem shiftPolyAlgHom_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    shiftPolyAlgHom a f = shiftPoly a f := rfl

/-- Composing two Taylor shifts adds the translation vectors. -/
theorem shiftPoly_shiftPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (a b : Fin n → R) (f : MvPolynomial (Fin n) R) :
    shiftPoly b (shiftPoly a f) = shiftPoly (a + b) f := by
  change (shiftPolyAlgHom b).comp (shiftPolyAlgHom a) f = shiftPolyAlgHom (a + b) f
  congr 1
  ext i
  simp [shiftPolyAlgHom, add_assoc]

/-- Shifting by `0` is the identity. -/
@[simp]
theorem shiftPoly_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) :
    shiftPoly 0 f = f := by
  change shiftPolyAlgHom 0 f = AlgHom.id R _ f
  congr 1
  ext i
  simp [shiftPolyAlgHom]

/-- Shifting by `-a` inverts shifting by `a` over any commutative ring. -/
theorem shiftPoly_neg_shiftPoly {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    shiftPoly (-a) (shiftPoly a f) = f := by
  rw [shiftPoly_shiftPoly, add_neg_cancel, shiftPoly_zero]

/-- A polynomial vanishes identically iff its Taylor shift at `a` vanishes identically. -/
theorem shiftPoly_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    shiftPoly a f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← shiftPoly_neg_shiftPoly a f, h]
    exact map_zero (shiftPolyAlgHom (-a))
  · intro h
    rw [h]
    exact map_zero (shiftPolyAlgHom a)

/-- Helper: product of binomial expansions `(C (a i) + X i) ^ (e i)`. -/
private theorem prod_C_add_X_pow {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (e : Fin n →₀ ℕ) :
    ∏ i : Fin n, (MvPolynomial.C (a i) + MvPolynomial.X i) ^ (e i) =
      ∑ j ∈ Fintype.piFinset (fun i : Fin n => Finset.range (e i + 1)),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j)
          (∏ i : Fin n, (Nat.choose (e i) (j i) : R) * a i ^ (e i - j i)) := by
  have hfactor : ∀ i : Fin n,
      (MvPolynomial.C (a i) + MvPolynomial.X i) ^ (e i) =
        ∑ k ∈ Finset.range (e i + 1),
          MvPolynomial.C ((Nat.choose (e i) k : R) * a i ^ (e i - k)) * MvPolynomial.X i ^ k := by
    intro i
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_natCast MvPolynomial.C, map_mul]
    ring
  calc
    ∏ i : Fin n, (MvPolynomial.C (a i) + MvPolynomial.X i) ^ (e i)
      = ∏ i : Fin n, ∑ k ∈ Finset.range (e i + 1),
          MvPolynomial.C ((Nat.choose (e i) k : R) * a i ^ (e i - k)) * MvPolynomial.X i ^ k := by
        refine Finset.prod_congr rfl fun i _ => hfactor i
    _ = ∑ j ∈ Fintype.piFinset (fun i : Fin n => Finset.range (e i + 1)),
          ∏ i : Fin n, MvPolynomial.C ((Nat.choose (e i) (j i) : R) * a i ^ (e i - j i)) *
            MvPolynomial.X i ^ (j i) := by
        rw [Finset.prod_univ_sum]
    _ = ∑ j ∈ Fintype.piFinset (fun i : Fin n => Finset.range (e i + 1)),
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j)
            (∏ i : Fin n, (Nat.choose (e i) (j i) : R) * a i ^ (e i - j i)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.prod_mul_distrib, ← map_prod]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
        · rfl
        · intro _; simp

/-- Taylor expansion coefficient identity (Definition 6.1): `(shiftPoly a f).coeff j = f^{(j)}(a)`. -/
theorem coeff_shiftPoly_eq_eval_hasseDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n → R) (j : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) R) :
    (shiftPoly a f).coeff j = MvPolynomial.eval a (mvHasseDeriv j f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [mvHasseDeriv_monomial]
    have hshift : shiftPoly a (MvPolynomial.monomial e c) =
        MvPolynomial.C c * ∏ i : Fin n, (MvPolynomial.C (a i) + MvPolynomial.X i) ^ (e i) := by
      simp only [shiftPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype]
      intro _; simp
    rw [hshift, prod_C_add_X_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
    by_cases hle : j ≤ e
    · simp only [hle, ↓reduceIte]
      have hmem : (fun i => j i) ∈ Fintype.piFinset (fun i : Fin n => Finset.range (e i + 1)) := by
        rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))
      rw [Finset.sum_eq_single (fun i => j i)]
      · have hsymm : (Finsupp.equivFunOnFinite.symm (fun i => j i)) = j := by ext i; rfl
        rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, hsymm]
        simp only [↓reduceIte, MvPolynomial.eval_monomial]
        rw [Finsupp.prod_fintype]
        · simp only [Finsupp.coe_tsub, Pi.sub_apply]
          rw [Finset.prod_mul_distrib, Nat.cast_prod]
          ring
        · intro _; simp
      · intro k _ hne
        have hne' : (Finsupp.equivFunOnFinite.symm k) ≠ j := by
          intro hEq
          apply hne
          ext i
          exact congrFun (congrArg DFunLike.coe hEq) i
        rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
        simp [hne']
      · intro habs
        exact absurd hmem habs
    · simp only [hle, ↓reduceIte, map_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne' : (Finsupp.equivFunOnFinite.symm k) ≠ j := by
        intro hEq
        apply hle
        intro i
        rw [Fintype.mem_piFinset] at hk
        have hki : k i = j i := congrFun (congrArg DFunLike.coe hEq) i
        rw [← hki]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk i))
      rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      simp [hne']
  | add p q hp hq =>
    have hs : shiftPoly a (p + q) = shiftPoly a p + shiftPoly a q :=
      map_add (shiftPolyAlgHom a) p q
    rw [hs, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mvHasseDeriv_add, map_add, hp, hq]

/-- A polynomial `f` vanishes to order at least `m` at `a` when all Hasse derivatives of weight
`< m` vanish at `a`. -/
def vanishesToOrder {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (a : Fin n → R) (m : ℕ) : Prop :=
  ∀ j : Fin n →₀ ℕ, expWt j < m → MvPolynomial.eval a (mvHasseDeriv j f) = 0

/-- Vanishing to order `m` is equivalent to `shiftPoly a f` having no monomials of weight `< m`. -/
theorem vanishesToOrder_iff_shiftPoly_coeff {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (a : Fin n → R) (m : ℕ) :
    vanishesToOrder f a m ↔ ∀ j : Fin n →₀ ℕ, expWt j < m → (shiftPoly a f).coeff j = 0 := by
  simp only [vanishesToOrder, coeff_shiftPoly_eq_eval_hasseDeriv]

/-- Every polynomial vanishes to order `0` at every point. -/
theorem vanishesToOrder_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (a : Fin n → R) :
    vanishesToOrder f a 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Monotonicity of `vanishesToOrder` in the order `m`. -/
theorem vanishesToOrder_mono {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} {a : Fin n → R} {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (hv : vanishesToOrder f a m₂) :
    vanishesToOrder f a m₁ :=
  fun j hj => hv j (lt_of_lt_of_le hj h)

/-- Subtraction preserves vanishing to order `m`. -/
theorem vanishesToOrder_sub {R : Type*} [CommRing R] {n : ℕ}
    {f g : MvPolynomial (Fin n) R} {a : Fin n → R} {m : ℕ}
    (hf : vanishesToOrder f a m) (hg : vanishesToOrder g a m) :
    vanishesToOrder (f - g) a m := by
  intro j hj
  rw [mvHasseDeriv_sub, map_sub, hf j hj, hg j hj, sub_self]

/-- Scalar multiplication preserves vanishing to order `m`. -/
theorem vanishesToOrder_smul {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} {a : Fin n → R} {m : ℕ} (c : R)
    (hf : vanishesToOrder f a m) :
    vanishesToOrder (c • f) a m := by
  intro j hj
  rw [mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hf j hj, mul_zero]

/-- If `f` vanishes to order `m` at `a`, then `f^{(j)}` vanishes to order `m - expWt j` at `a`. -/
theorem vanishesToOrder_hasseDeriv {R : Type*} [CommSemiring R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} {a : Fin n → R} {m : ℕ} (j : Fin n →₀ ℕ)
    (hf : vanishesToOrder f a m) :
    vanishesToOrder (mvHasseDeriv j f) a (m - expWt j) := by
  intro i hi
  rw [lemma_6_2_hasse_iter, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hlt : expWt (j + i) < m := by
    rw [expWt_add]
    omega
  rw [hf (j + i) hlt, mul_zero]

/-- Vanishing to order `m` is preserved and reflected by injective ring homomorphisms. -/
theorem vanishesToOrder_map_iff {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (hφ : Function.Injective φ)
    (f : MvPolynomial (Fin n) R) (a : Fin n → R) (m : ℕ) :
    vanishesToOrder (MvPolynomial.map φ f) (φ ∘ a) m ↔ vanishesToOrder f a m := by
  have hev : ∀ g : MvPolynomial (Fin n) R,
      MvPolynomial.eval (φ ∘ a) (MvPolynomial.map φ g) = φ (MvPolynomial.eval a g) := by
    intro g
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.hom_eval₂ g (RingHom.id R) φ a).symm
  constructor
  · intro h j hj
    have h0 := h j hj
    rw [mvHasseDeriv_map, hev] at h0
    exact hφ (h0.trans (map_zero φ).symm)
  · intro h j hj
    rw [mvHasseDeriv_map, hev, h j hj, map_zero]

/-- Multiplicity `mult(f, a)` of a polynomial `f` at `a` (Definition 6.3); returns `0` if `f = 0`. -/
noncomputable def polyMult {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (a : Fin n → R) : ℕ :=
  if h : (shiftPoly a f).support.Nonempty then
    ((shiftPoly a f).support.image expWt).min' (h.image _)
  else 0

/-- For nonzero `f`, `m <= polyMult f a` iff `f` vanishes to order `m` at `a`. -/
theorem le_polyMult_iff_vanishesToOrder {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (a : Fin n → R) (m : ℕ) :
    m ≤ polyMult f a ↔ vanishesToOrder f a m := by
  have hne : (shiftPoly a f).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hf
    rw [← shiftPoly_eq_zero_iff a f]
    exact MvPolynomial.support_eq_empty.mp hemp
  simp only [polyMult, hne, ↓reduceDIte, vanishesToOrder_iff_shiftPoly_coeff]
  constructor
  · intro hle j hj
    by_contra hnz
    have hmem : expWt j ∈ (shiftPoly a f).support.image expWt :=
      Finset.mem_image_of_mem expWt (MvPolynomial.mem_support_iff.mpr hnz)
    have hmin : ((shiftPoly a f).support.image expWt).min' (hne.image _) ≤ expWt j :=
      Finset.min'_le _ _ hmem
    omega
  · intro h
    refine Finset.le_min' _ _ _ fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
    by_contra hlt
    push Not at hlt
    exact MvPolynomial.mem_support_iff.mp hj (h j hlt)

/-- Every nonzero polynomial vanishes at `a` to order `polyMult f a`. -/
theorem vanishesToOrder_polyMult {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (a : Fin n → R) :
    vanishesToOrder f a (polyMult f a) :=
  (le_polyMult_iff_vanishesToOrder hf a (polyMult f a)).mp le_rfl

/-- For nonzero `f`, there exists an index `j` of weight `polyMult f a` with `f^{(j)}(a) != 0`. -/
theorem exists_hasseDeriv_ne_zero_at_polyMult {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (a : Fin n → R) :
    ∃ j : Fin n →₀ ℕ, expWt j = polyMult f a ∧ MvPolynomial.eval a (mvHasseDeriv j f) ≠ 0 := by
  have hne : (shiftPoly a f).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hf ((shiftPoly_eq_zero_iff a f).mp (MvPolynomial.support_eq_empty.mp hemp))
  have hmem := Finset.min'_mem ((shiftPoly a f).support.image expWt) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hwt⟩
  refine ⟨j, ?_, ?_⟩
  · simp only [polyMult, hne, ↓reduceDIte]
    exact hwt
  · rw [← coeff_shiftPoly_eq_eval_hasseDeriv]
    exact MvPolynomial.mem_support_iff.mp hj

/-- For nonzero `f`, `polyMult f a <= f.totalDegree`. -/
theorem polyMult_le_totalDegree {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : f ≠ 0) (a : Fin n → R) :
    polyMult f a ≤ f.totalDegree := by
  rcases exists_hasseDeriv_ne_zero_at_polyMult hf a with ⟨j, hwt, hne⟩
  by_contra hgt
  push Not at hgt
  rw [← hwt] at hgt
  rw [mvHasseDeriv_eq_zero_of_totalDegree_lt hgt, map_zero] at hne
  exact hne rfl

/-- Helper: multiplying polynomials with all support weights `>= d1, d2` gives weights `>= d1 + d2`. -/
private theorem coeff_mul_eq_zero_of_low_weight {R : Type*} [CommSemiring R] {k : ℕ}
    {p q : MvPolynomial (Fin k) R} {d₁ d₂ : ℕ}
    (hp : ∀ e, expWt e < d₁ → p.coeff e = 0)
    (hq : ∀ e, expWt e < d₂ → q.coeff e = 0) :
    ∀ e, expWt e < d₁ + d₂ → (p * q).coeff e = 0 := by
  intro e he
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hwt : expWt x.1 + expWt x.2 = expWt e := by
    rw [← expWt_add, hx]
  by_cases h1 : expWt x.1 < d₁
  · rw [hp x.1 h1, zero_mul]
  · have h2 : expWt x.2 < d₂ := by omega
    rw [hq x.2 h2, mul_zero]

/-- Helper: a power of a polynomial with zero constant term has no terms of weight `< r`. -/
private theorem coeff_pow_eq_zero_of_const_zero {R : Type*} [CommSemiring R] {k : ℕ}
    {g : MvPolynomial (Fin k) R} (hg0 : g.coeff 0 = 0) (r : ℕ) :
    ∀ e, expWt e < r → (g ^ r).coeff e = 0 := by
  induction r with
  | zero =>
    intro _ h
    exact absurd h (Nat.not_lt_zero _)
  | succ r ih =>
    rw [pow_succ]
    refine coeff_mul_eq_zero_of_low_weight ih ?_
    intro e he
    have he0 : e = 0 := by
      ext i
      have hi := apply_le_expWt e i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst he0
    exact hg0

/-- Helper: product of powers of zero-constant polynomials has no terms of weight `< expWt e`. -/
private theorem coeff_prod_pow_eq_zero_of_const_zero {R : Type*} [CommSemiring R] {n k : ℕ}
    (g : Fin n → MvPolynomial (Fin k) R) (hg0 : ∀ i, (g i).coeff 0 = 0)
    (e : Fin n →₀ ℕ) :
    ∀ j, expWt j < expWt e → (∏ i : Fin n, g i ^ (e i)).coeff j = 0 := by
  have haux : ∀ s : Finset (Fin n), ∀ j,
      expWt j < ∑ i ∈ s, e i → (∏ i ∈ s, g i ^ (e i)).coeff j = 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro _ h
      simp at h
    | cons a s ha ih =>
      intro j hj
      rw [Finset.prod_cons]
      rw [Finset.sum_cons] at hj
      exact coeff_mul_eq_zero_of_low_weight
        (coeff_pow_eq_zero_of_const_zero (hg0 a) (e a)) ih j hj
  exact haux Finset.univ

/-- Lemma 6.4 (composition preserves vanishing order): if `f` vanishes to order `m` at `H(a)`, then
`f o H` vanishes to order `m` at `a`. -/
theorem lemma_6_4_vanishesToOrder_comp {R : Type*} [CommRing R] {n k m : ℕ}
    (f : MvPolynomial (Fin n) R) (H : Fin n → MvPolynomial (Fin k) R) (a : Fin k → R)
    (hv : vanishesToOrder f (fun i => MvPolynomial.eval a (H i)) m) :
    vanishesToOrder (MvPolynomial.aeval H f) a m := by
  rw [vanishesToOrder_iff_shiftPoly_coeff] at hv ⊢
  let b : Fin n → R := fun i => MvPolynomial.eval a (H i)
  let g : Fin n → MvPolynomial (Fin k) R := fun i => shiftPoly a (H i) - MvPolynomial.C (b i)
  have hg0 : ∀ i, (g i).coeff 0 = 0 := by
    intro i
    simp only [g, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, ↓reduceIte]
    rw [coeff_shiftPoly_eq_eval_hasseDeriv, mvHasseDeriv_zero_idx]
    exact sub_self _
  have hcomp : shiftPoly a (MvPolynomial.aeval H f) = MvPolynomial.aeval g (shiftPoly b f) := by
    change (shiftPolyAlgHom a).comp (MvPolynomial.aeval H) f =
      (MvPolynomial.aeval g).comp (shiftPolyAlgHom b) f
    congr 1
    ext i
    simp [shiftPolyAlgHom, g, b]
    rfl
  rw [hcomp]
  intro j hj
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  have hge : m ≤ expWt e := by
    by_contra hlt
    push Not at hlt
    exact MvPolynomial.mem_support_iff.mp he (hv e hlt)
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
  rw [coeff_prod_pow_eq_zero_of_const_zero g hg0 e j (lt_of_lt_of_le hj hge), mul_zero]

/-- Lemma 6.4 (multiplicity form): `polyMult f (H(a)) <= polyMult (f o H) a` when `f o H != 0`. -/
theorem lemma_6_4_polyMult_comp {R : Type*} [CommRing R] {n k : ℕ}
    (f : MvPolynomial (Fin n) R) (H : Fin n → MvPolynomial (Fin k) R) (a : Fin k → R)
    (hne : MvPolynomial.aeval H f ≠ 0) :
    polyMult f (fun i => MvPolynomial.eval a (H i)) ≤ polyMult (MvPolynomial.aeval H f) a := by
  by_cases hf : f = 0
  · subst hf
    exact absurd (map_zero (MvPolynomial.aeval H)) hne
  · rw [le_polyMult_iff_vanishesToOrder hne]
    exact lemma_6_4_vanishesToOrder_comp f H a (vanishesToOrder_polyMult hf _)

/-- Univariate slice obtained by taking the tail Hasse derivative `(0, j')` of `f` and evaluating
the last `n` variables at `b`. -/
noncomputable def tailHasseSlice {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (j' : Fin n →₀ ℕ) (b : Fin n → R) : Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun i => Polynomial.C (b i)))
    (mvHasseDeriv (consExp 0 j') f)

/-- Helper: `finSuccEquiv` on a monomial. -/
private theorem coeff_finSuccEquiv_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (e : Fin (n + 1) →₀ ℕ) (c : R) (i : ℕ) :
    (MvPolynomial.finSuccEquiv R n (MvPolynomial.monomial e c)).coeff i =
      if e 0 = i then MvPolynomial.monomial (tailExp e) c else 0 := by
  have h1 : MvPolynomial.monomial e c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ (e 0) *
        ∏ r : Fin n, MvPolynomial.X r.succ ^ (e r.succ)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_succ]
    intro _; simp
  rw [h1, map_mul, map_mul, map_pow, map_prod]
  have hC : MvPolynomial.finSuccEquiv R n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    have hsymm : (MvPolynomial.finSuccEquiv R n).symm (Polynomial.C (MvPolynomial.C c)) =
        MvPolynomial.C c := by
      simpa [RingHom.comp_apply] using
        congrFun (congrArg DFunLike.coe (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := R) n)) c
    rw [← hsymm, AlgEquiv.apply_symm_apply]
  have hprod : ∏ r : Fin n, MvPolynomial.finSuccEquiv R n (MvPolynomial.X r.succ ^ (e r.succ)) =
      Polynomial.C (∏ r : Fin n, MvPolynomial.X r ^ (e r.succ)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_pow, MvPolynomial.finSuccEquiv_X_succ, map_pow]
  rw [hC, MvPolynomial.finSuccEquiv_X_zero, hprod]
  have hrearr :
      Polynomial.C (MvPolynomial.C c) *
        (Polynomial.X ^ (e 0) * Polynomial.C (∏ r : Fin n, MvPolynomial.X r ^ (e r.succ))) =
      Polynomial.C (MvPolynomial.monomial (tailExp e) c) * Polynomial.X ^ (e 0) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    · simp only [tailExp_apply, map_mul]
      ring
    · intro _; simp
  rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : i = e 0
  · subst h; simp
  · have h' : e 0 ≠ i := Ne.symm h
    simp [h, h']

/-- The `i`-th coefficient of `tailHasseSlice f j' b` equals the `j'`-th Hasse derivative of the
`i`-th `X 0`-coefficient of `f` evaluated at `b`. -/
theorem coeff_tailHasseSlice {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (j' : Fin n →₀ ℕ) (b : Fin n → R) (i : ℕ) :
    (tailHasseSlice f j' b).coeff i =
      MvPolynomial.eval b (mvHasseDeriv j' ((MvPolynomial.finSuccEquiv R n f).coeff i)) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [tailHasseSlice, mvHasseDeriv_monomial, coeff_finSuccEquiv_monomial]
    have hle_iff : consExp 0 j' ≤ e ↔ j' ≤ tailExp e := by
      constructor
      · intro h r
        have hr := h r.succ
        simpa using hr
      · intro h r
        refine Fin.cases ?_ ?_ r
        · simp
        · intro r'
          simpa using h r'
    by_cases hle : j' ≤ tailExp e
    · have hle' : consExp 0 j' ≤ e := hle_iff.mpr hle
      simp only [hle', ↓reduceIte]
      have hprod_ch : (∏ r : Fin (n + 1), Nat.choose (e r) (consExp 0 j' r)) =
          ∏ r : Fin n, Nat.choose (tailExp e r) (j' r) := by
        rw [Fin.prod_univ_succ]
        simp
      rw [hprod_ch, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_succ]
      · simp only [Fin.cases_zero, Fin.cases_succ, Finsupp.coe_tsub, Pi.sub_apply, consExp_zero,
          Nat.sub_zero, consExp_succ]
        have htail_prod :
            ∏ r : Fin n, Polynomial.C (b r) ^ (e r.succ - j' r) =
              Polynomial.C (∏ r : Fin n, b r ^ (e r.succ - j' r)) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun r _ => (map_pow Polynomial.C _ _).symm
        rw [htail_prod]
        have hrearr :
            Polynomial.C (((∏ r : Fin n, Nat.choose (tailExp e r) (j' r) : ℕ) : R) * c) *
              (Polynomial.X ^ (e 0) * Polynomial.C (∏ r : Fin n, b r ^ (e r.succ - j' r))) =
            Polynomial.C ((((∏ r : Fin n, Nat.choose (tailExp e r) (j' r) : ℕ) : R) * c) *
              ∏ r : Fin n, b r ^ (e r.succ - j' r)) * Polynomial.X ^ (e 0) := by
          simp only [map_mul]; ring
        rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hi : e 0 = i
        · subst hi
          simp only [↓reduceIte, mul_one, mvHasseDeriv_monomial, hle, MvPolynomial.eval_monomial]
          rw [Finsupp.prod_fintype]
          · simp [Finsupp.coe_tsub, Pi.sub_apply]
          · intro _; simp
        · have hi' : i ≠ e 0 := Ne.symm hi
          simp [hi, hi']
      · intro _; simp
    · have hle' : ¬ consExp 0 j' ≤ e := fun h => hle (hle_iff.mp h)
      simp only [hle', ↓reduceIte, map_zero, Polynomial.coeff_zero]
      by_cases hi : e 0 = i
      · simp [hi, mvHasseDeriv_monomial, hle]
      · simp [hi]
  | add p q hp hq =>
    simp only [tailHasseSlice, mvHasseDeriv_add, map_add, Polynomial.coeff_add] at hp hq ⊢
    rw [hp, hq]

/-- Shifting `tailHasseSlice f j' b` by `a0` yields the `(i, j')` Hasse derivatives of `f` at
`(a0, b)`. -/
theorem coeff_comp_tailHasseSlice {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (j' : Fin n →₀ ℕ) (b : Fin n → R) (a₀ : R) (i : ℕ) :
    ((tailHasseSlice f j' b).comp (Polynomial.X + Polynomial.C a₀)).coeff i =
      MvPolynomial.eval (Fin.cons a₀ b) (mvHasseDeriv (consExp i j') f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [tailHasseSlice, mvHasseDeriv_monomial, mvHasseDeriv_monomial]
    have hle_iff0 : consExp 0 j' ≤ e ↔ j' ≤ tailExp e := by
      constructor
      · intro h r; simpa using h r.succ
      · intro h r; refine Fin.cases (by simp) (fun r' => by simpa using h r') r
    have hle_iffi : consExp i j' ≤ e ↔ i ≤ e 0 ∧ j' ≤ tailExp e := by
      constructor
      · intro h
        exact ⟨by simpa using h 0, fun r => by simpa using h r.succ⟩
      · rintro ⟨hi, hj⟩ r
        refine Fin.cases (by simpa using hi) (fun r' => by simpa using hj r') r
    by_cases hle : j' ≤ tailExp e
    · have hle0 : consExp 0 j' ≤ e := hle_iff0.mpr hle
      simp only [hle0, ↓reduceIte]
      have hprod0 : (∏ r : Fin (n + 1), Nat.choose (e r) (consExp 0 j' r)) =
          ∏ r : Fin n, Nat.choose (e r.succ) (j' r) := by
        rw [Fin.prod_univ_succ]; simp
      rw [hprod0, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_succ]
      · simp only [Fin.cases_zero, Fin.cases_succ, Finsupp.coe_tsub, Pi.sub_apply, consExp_zero,
          Nat.sub_zero, consExp_succ]
        have htail : ∏ r : Fin n, Polynomial.C (b r) ^ (e r.succ - j' r) =
            Polynomial.C (∏ r : Fin n, b r ^ (e r.succ - j' r)) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun r _ => (map_pow Polynomial.C _ _).symm
        rw [htail]
        set K : R := (((∏ r : Fin n, Nat.choose (e r.succ) (j' r) : ℕ) : R) * c) *
            ∏ r : Fin n, b r ^ (e r.succ - j' r)
        have hpoly :
            Polynomial.C (((∏ r : Fin n, Nat.choose (e r.succ) (j' r) : ℕ) : R) * c) *
              (Polynomial.X ^ (e 0) * Polynomial.C (∏ r : Fin n, b r ^ (e r.succ - j' r))) =
            Polynomial.C K * Polynomial.X ^ (e 0) := by
          simp only [K, map_mul]; ring
        rw [hpoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
        by_cases hi : i ≤ e 0
        · have hlei : consExp i j' ≤ e := hle_iffi.mpr ⟨hi, hle⟩
          simp only [hlei, ↓reduceIte]
          have hmem : i ∈ Finset.range (e 0 + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
          rw [Finset.sum_eq_single i]
          · rw [← map_pow, ← map_natCast Polynomial.C]
            have hterm : (Polynomial.X ^ i * Polynomial.C (a₀ ^ (e 0 - i)) *
                Polynomial.C (Nat.choose (e 0) i : R)).coeff i =
                a₀ ^ (e 0 - i) * (Nat.choose (e 0) i : R) := by
              have hr : Polynomial.X ^ i * Polynomial.C (a₀ ^ (e 0 - i)) *
                  Polynomial.C (Nat.choose (e 0) i : R) =
                  Polynomial.C (a₀ ^ (e 0 - i) * (Nat.choose (e 0) i : R)) * Polynomial.X ^ i := by
                simp only [map_mul]; ring
              rw [hr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              simp
            rw [hterm, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_succ]
            · simp only [Fin.cons_zero, Fin.cons_succ, Finsupp.coe_tsub, Pi.sub_apply, consExp_zero,
                consExp_succ, Fin.prod_univ_succ, Nat.cast_mul, K]
              ring
            · intro _; simp
          · intro k _ hne
            have hr : Polynomial.X ^ k * Polynomial.C a₀ ^ (e 0 - k) * ((Nat.choose (e 0) k : ℕ) : Polynomial R) =
                Polynomial.C (a₀ ^ (e 0 - k) * (Nat.choose (e 0) k : R)) * Polynomial.X ^ k := by
              rw [← map_pow, ← map_natCast Polynomial.C]; simp only [map_mul]; ring
            rw [hr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            simp [Ne.symm hne]
          · intro habs
            exact absurd hmem habs
        · have hnei : ¬ consExp i j' ≤ e := fun h => hi (hle_iffi.mp h).1
          simp only [hnei, ↓reduceIte, map_zero]
          have hsum0 : ∑ m ∈ Finset.range (e 0 + 1),
              (Polynomial.X ^ m * Polynomial.C a₀ ^ (e 0 - m) *
                ((Nat.choose (e 0) m : ℕ) : Polynomial R)).coeff i = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hlt : k < i := by
              have hk' := Finset.mem_range.mp hk
              omega
            have hr : Polynomial.X ^ k * Polynomial.C a₀ ^ (e 0 - k) * ((Nat.choose (e 0) k : ℕ) : Polynomial R) =
                Polynomial.C (a₀ ^ (e 0 - k) * (Nat.choose (e 0) k : R)) * Polynomial.X ^ k := by
              rw [← map_pow, ← map_natCast Polynomial.C]; simp only [map_mul]; ring
            rw [hr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            simp [ne_of_gt hlt]
          rw [hsum0, mul_zero]
      · intro _; simp
    · have hne0 : ¬ consExp 0 j' ≤ e := fun h => hle (hle_iff0.mp h)
      have hnei : ¬ consExp i j' ≤ e := fun h => hle (hle_iffi.mp h).2
      simp [hne0, hnei]
  | add p q hp hq =>
    simp only [tailHasseSlice, mvHasseDeriv_add, map_add, Polynomial.add_comp,
      Polynomial.coeff_add] at hp hq ⊢
    rw [hp, hq]

/-- Helper: vanishing of low-degree coefficients of `h(X + a)` implies `t <= h.rootMultiplicity a`. -/
private theorem le_rootMultiplicity_of_comp_shift {F : Type*} [Field F]
    {h : Polynomial F} (hh : h ≠ 0) (a : F) (t : ℕ)
    (hcoeff : ∀ i < t, (h.comp (Polynomial.X + Polynomial.C a)).coeff i = 0) :
    t ≤ h.rootMultiplicity a := by
  rw [Polynomial.le_rootMultiplicity_iff hh]
  set p := h.comp (Polynomial.X + Polynomial.C a)
  have hdvd : Polynomial.X ^ t ∣ p := Polynomial.X_pow_dvd_iff.mpr hcoeff
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q.comp (Polynomial.X - Polynomial.C a), ?_⟩
  have hcomp : p.comp (Polynomial.X - Polynomial.C a) = h := by
    simp only [p, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hsub : Polynomial.X - Polynomial.C a + Polynomial.C a = Polynomial.X := sub_add_cancel _ _
    rw [hsub, Polynomial.comp_X]
  rw [← hcomp, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

/-- Helper: sum of `rootMultiplicity` over any finite subset `U` is at most `h.natDegree`. -/
private theorem sum_rootMultiplicity_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    {h : Polynomial F} (U : Finset F) :
    ∑ a ∈ U, h.rootMultiplicity a ≤ h.natDegree := by
  have h1 : ∑ a ∈ U, h.rootMultiplicity a = ∑ a ∈ U, Multiset.count a h.roots := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.count_roots]
  rw [h1]
  have h2 : ∑ a ∈ U, Multiset.count a h.roots ≤ h.roots.card := by
    have hsub : U.val.bind (fun a => Multiset.replicate (Multiset.count a h.roots) a) ≤ h.roots := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_bind]
      by_cases hx : x ∈ U
      · change ∑ b ∈ U, Multiset.count x (Multiset.replicate (Multiset.count b h.roots) b) ≤
            Multiset.count x h.roots
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hne
          simp [Multiset.count_replicate, hne]
        · intro habs
          exact absurd hx habs
      · have h0 : (U.val.map fun a => Multiset.count x (Multiset.replicate (Multiset.count a h.roots) a)).sum = 0 := by
          change ∑ a ∈ U, Multiset.count x (Multiset.replicate (Multiset.count a h.roots) a) = 0
          refine Finset.sum_eq_zero fun a ha => ?_
          have hne : a ≠ x := fun h => hx (h ▸ ha)
          simp [Multiset.count_replicate, hne]
        rw [h0]
        exact Nat.zero_le _
    have hcard := Multiset.card_le_card hsub
    simpa [Multiset.card_bind, Multiset.card_replicate] using hcard
  exact h2.trans (Polynomial.card_roots' h)

/-- Helper: `(finSuccEquiv R n f).coeff k` has `e'`-coefficient equal to `f.coeff (consExp k e')`. -/
private theorem coeff_coeff_finSuccEquiv {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (k : ℕ) (e' : Fin n →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv R n f).coeff k).coeff e' = f.coeff (consExp k e') := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [coeff_finSuccEquiv_monomial]
    by_cases hk : e 0 = k
    · simp only [hk, ↓reduceIte, MvPolynomial.coeff_monomial]
      by_cases ht : tailExp e = e'
      · have hEq : e = consExp k e' := by rw [← consExp_head_tail e, hk, ht]
        subst hEq
        simp [ht]
      · have hne' : e ≠ consExp k e' := by
          intro h; apply ht; rw [h]; ext r; simp
        simp [ht, hne']
    · have hne' : e ≠ consExp k e' := fun h => hk (by rw [h]; simp)
      simp [hk, hne']
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hp hq ⊢
    rw [hp, hq]

/-- Helper: total degree of the `k`-th `X 0`-coefficient of `f` is at most `f.totalDegree - k`. -/
private theorem totalDegree_coeff_finSuccEquiv_le {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv R n f).coeff k).totalDegree ≤ f.totalDegree - k := by
  rw [totalDegree_le_iff_expWt]
  intro e' he'
  have hne : ((MvPolynomial.finSuccEquiv R n f).coeff k).coeff e' ≠ 0 :=
    MvPolynomial.mem_support_iff.mp he'
  rw [coeff_coeff_finSuccEquiv] at hne
  have hdeg := expWt_le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [expWt_consExp] at hdeg
  omega

/-- Helper: `natDegree (finSuccEquiv F n f) <= f.totalDegree`. -/
private theorem natDegree_finSuccEquiv_le_totalDegree {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) F) :
    (MvPolynomial.finSuccEquiv F n f).natDegree ≤ f.totalDegree := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hP : MvPolynomial.finSuccEquiv F n f ≠ 0 := by
      intro h; exact hf ((MvPolynomial.finSuccEquiv F n).injective (by simpa using h))
    set k := (MvPolynomial.finSuccEquiv F n f).natDegree
    have hlc : (MvPolynomial.finSuccEquiv F n f).coeff k ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hP
    obtain ⟨e', he'⟩ := MvPolynomial.support_nonempty.mpr hlc
    have hne : ((MvPolynomial.finSuccEquiv F n f).coeff k).coeff e' ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he'
    rw [coeff_coeff_finSuccEquiv] at hne
    have hdeg := expWt_le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [expWt_consExp] at hdeg
    omega

/-- Helper: every nonzero `0`-variable polynomial has multiplicity `0` at the unique point. -/
private theorem polyMult_fin0_eq_zero {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 0) R} (hf : f ≠ 0) (a : Fin 0 → R) :
    polyMult f a = 0 := by
  have hne : (shiftPoly a f).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hf ((shiftPoly_eq_zero_iff a f).mp (MvPolynomial.support_eq_empty.mp hemp))
  have hzero_mem : (0 : Fin 0 →₀ ℕ) ∈ (shiftPoly a f).support := by
    rcases hne with ⟨e, he⟩
    have he0 : e = 0 := by ext i; exact Fin.elim0 i
    rwa [← he0]
  simp only [polyMult, hne, ↓reduceDIte]
  have hle : ((shiftPoly a f).support.image expWt).min' (hne.image _) ≤
      expWt (0 : Fin 0 →₀ ℕ) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem expWt hzero_mem)
  simp only [expWt_zero] at hle
  exact Nat.le_zero.mp hle

/-- Lemma 6.5 (Multiplicity Schwartz-Zippel over an arbitrary field `F`): for any nonzero
`f in F[x_1, ..., x_n]` of total degree `<= d` and any finite subset `U <= F`,
`sum_{a in U^n} polyMult f a <= d * |U|^(n - 1)`. -/
theorem lemma_6_5_mult_schwartz_zippel {F : Type*} [Field F] [DecidableEq F] :
    ∀ (n d : ℕ) (f : MvPolynomial (Fin n) F), f ≠ 0 → f.totalDegree ≤ d →
      ∀ (U : Finset F),
        ∑ a ∈ Fintype.piFinset (fun _ : Fin n => U), polyMult f a ≤ d * U.card ^ (n - 1) := by
  intro n
  induction n with
  | zero =>
    intro d f hf _ U
    simp [polyMult_fin0_eq_zero hf]
  | succ n ih =>
    intro d f hf hdeg U
    let P := MvPolynomial.finSuccEquiv F n f
    have hP : P ≠ 0 := by
      intro h; exact hf ((MvPolynomial.finSuccEquiv F n).injective (by simpa [P] using h))
    set k := P.natDegree
    let gk : MvPolynomial (Fin n) F := P.coeff k
    have hgk_ne : gk ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hk_le : k ≤ d := (natDegree_finSuccEquiv_le_totalDegree f).trans hdeg
    have hgk_deg : gk.totalDegree ≤ d - k :=
      (totalDegree_coeff_finSuccEquiv_le f k).trans (Nat.sub_le_sub_right hdeg k)
    have hfiber : ∀ b : Fin n → F,
        ∑ a₀ ∈ U, polyMult f (Fin.cons a₀ b) ≤ k + U.card * polyMult gk b := by
      intro b
      rcases exists_hasseDeriv_ne_zero_at_polyMult hgk_ne b with ⟨j', hj'_wt, hj'_ne⟩
      let h : Polynomial F := tailHasseSlice f j' b
      have hh_k : h.coeff k ≠ 0 := by
        rw [coeff_tailHasseSlice]
        exact hj'_ne
      have hh_ne : h ≠ 0 := fun hz => hh_k (by simp [hz])
      have hh_deg : h.natDegree ≤ k := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
        rw [coeff_tailHasseSlice]
        have hPi : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
        rw [hPi, mvHasseDeriv_zero, map_zero]
      have hpt : ∀ a₀ ∈ U, polyMult f (Fin.cons a₀ b) ≤ polyMult gk b + h.rootMultiplicity a₀ := by
        intro a₀ _
        by_cases hcmp : polyMult f (Fin.cons a₀ b) ≤ polyMult gk b
        · omega
        · push Not at hcmp
          set t := polyMult f (Fin.cons a₀ b) - polyMult gk b
          have ht : t ≤ h.rootMultiplicity a₀ := by
            refine le_rootMultiplicity_of_comp_shift hh_ne a₀ t fun i hi => ?_
            rw [coeff_comp_tailHasseSlice]
            have hwt_lt : expWt (consExp i j') < polyMult f (Fin.cons a₀ b) := by
              rw [expWt_consExp, hj'_wt]
              omega
            exact vanishesToOrder_polyMult hf (Fin.cons a₀ b) (consExp i j') hwt_lt
          omega
      calc
        ∑ a₀ ∈ U, polyMult f (Fin.cons a₀ b)
          ≤ ∑ a₀ ∈ U, (polyMult gk b + h.rootMultiplicity a₀) := Finset.sum_le_sum hpt
        _ = U.card * polyMult gk b + ∑ a₀ ∈ U, h.rootMultiplicity a₀ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ U.card * polyMult gk b + h.natDegree :=
            Nat.add_le_add_left (sum_rootMultiplicity_le_natDegree U) _
        _ ≤ k + U.card * polyMult gk b := by omega
    have hsum_eq :
        ∑ a ∈ Fintype.piFinset (fun _ : Fin (n + 1) => U), polyMult f a =
          ∑ b ∈ Fintype.piFinset (fun _ : Fin n => U), ∑ a₀ ∈ U, polyMult f (Fin.cons a₀ b) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun a _ => (fun i => a i.succ, a 0)) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_product, Fintype.mem_piFinset] at ha ⊢
        exact ⟨fun i => ha i.succ, ha 0⟩
      · intro a₁ _ a₂ _ hEq
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        ext i
        refine Fin.cases ?_ ?_ i
        · exact h2
        · intro r
          exact congrFun h1 r
      · intro ⟨b, a₀⟩ hba
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hba
        refine ⟨Fin.cons a₀ b, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa using hba.2
          · intro r; simpa using hba.1 r
        · ext <;> simp
      · intro a _
        congr 1
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
    rw [hsum_eq]
    have hcard_pi : (Fintype.piFinset (fun _ : Fin n => U)).card = U.card ^ n := by
      simp [Fintype.card_piFinset]
    have hstep1 :
        ∑ b ∈ Fintype.piFinset (fun _ : Fin n => U), ∑ a₀ ∈ U, polyMult f (Fin.cons a₀ b) ≤
          U.card ^ n * k + U.card * ∑ b ∈ Fintype.piFinset (fun _ : Fin n => U), polyMult gk b := by
      calc
        ∑ b ∈ Fintype.piFinset (fun _ : Fin n => U), ∑ a₀ ∈ U, polyMult f (Fin.cons a₀ b)
          ≤ ∑ b ∈ Fintype.piFinset (fun _ : Fin n => U), (k + U.card * polyMult gk b) :=
            Finset.sum_le_sum fun b _ => hfiber b
        _ = U.card ^ n * k + U.card * ∑ b ∈ Fintype.piFinset (fun _ : Fin n => U), polyMult gk b := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_pi, ← Finset.mul_sum]
    cases n with
    | zero =>
      have hgk0 : ∑ b ∈ Fintype.piFinset (fun _ : Fin 0 => U), polyMult gk b = 0 := by
        simp [polyMult_fin0_eq_zero hgk_ne]
      rw [hgk0] at hstep1
      simpa using hstep1.trans (by simpa using hk_le)
    | succ n' =>
      have hih := ih (d - k) gk hgk_ne hgk_deg U
      have hstep2 :
          U.card ^ (n' + 1) * k +
              U.card * ∑ b ∈ Fintype.piFinset (fun _ : Fin (n' + 1) => U), polyMult gk b ≤
            U.card ^ (n' + 1) * k + U.card * ((d - k) * U.card ^ n') :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hih) _
      refine (hstep1.trans hstep2).trans_eq ?_
      have hpow : U.card * ((d - k) * U.card ^ n') = (d - k) * U.card ^ (n' + 1) := by
        rw [pow_succ]; ring
      have hsum_dk : k + (d - k) = d := Nat.add_sub_cancel' hk_le
      simp only [Nat.add_sub_cancel]
      rw [hpow]
      calc
        U.card ^ (n' + 1) * k + (d - k) * U.card ^ (n' + 1)
          = (k + (d - k)) * U.card ^ (n' + 1) := by ring
        _ = d * U.card ^ (n' + 1) := by rw [hsum_dk]

/-- Product-grid consequence of Lemma 6.5: a nonzero polynomial of degree `<= d` vanishing to order
`m` at every point of `U^n` (`n >= 1`) satisfies `m * |U|^n <= d * |U|^(n - 1)`. -/
theorem mult_schwartz_zippel_vanish_grid {F : Type*} [Field F] [DecidableEq F]
    {n d m : ℕ} {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hdeg : f.totalDegree ≤ d)
    (U : Finset F) (hvan : ∀ a ∈ Fintype.piFinset (fun _ : Fin n => U), vanishesToOrder f a m) :
    m * U.card ^ n ≤ d * U.card ^ (n - 1) := by
  have hlow : m * U.card ^ n ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin n => U), polyMult f a := by
    calc
      m * U.card ^ n
        = ∑ _a ∈ Fintype.piFinset (fun _ : Fin n => U), m := by
          rw [Finset.sum_const, smul_eq_mul, Fintype.card_piFinset]
          simp [mul_comm]
      _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin n => U), polyMult f a :=
          Finset.sum_le_sum fun a ha => (le_polyMult_iff_vanishesToOrder hf a m).mpr (hvan a ha)
  exact hlow.trans (lemma_6_5_mult_schwartz_zippel n d f hf hdeg U)

/-! ## Section 3: Coefficient Matrix, `F`-Rank, and `EVAL^m(S, W)` Rank Bounds -/

/-- `F`-linear map sending a column coefficient vector `c : beta -> F` to the corresponding
`F`-linear combination of columns of a matrix `E : Matrix alpha beta M` over an `F`-module `M`. -/
noncomputable def fColMap (F : Type*) {M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {α β : Type*} [Fintype β] (E : Matrix α β M) : (β → F) →ₗ[F] (α → M) where
  toFun c i := ∑ j : β, c j • E i j
  map_add' c₁ c₂ := by
    ext i
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext i
    simp [Finset.smul_sum, mul_smul]

/-- Base-field rank `rank_F(E)`: dimension over `F` of the `F`-span of the columns of `E`. -/
noncomputable def fRank (F : Type*) {M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {α β : Type*} [Fintype β] (E : Matrix α β M) : ℕ :=
  Module.finrank F (LinearMap.range (fColMap F E))

/-- `fRank F E` plus the nullity of `fColMap F E` equals the number of columns `|beta|`. -/
theorem fRank_add_ker_eq_card (F : Type*) {M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {α β : Type*} [Fintype β] (E : Matrix α β M) :
    fRank F E + Module.finrank F (LinearMap.ker (fColMap F E)) = Fintype.card β := by
  have h := LinearMap.finrank_range_add_finrank_ker (fColMap F E)
  rwa [Module.finrank_fintype_fun_eq_card] at h

/-- `fRank F E` is at most the number of columns `|beta|`. -/
theorem fRank_le_card_cols (F : Type*) {M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {α β : Type*} [Fintype β] (E : Matrix α β M) :
    fRank F E ≤ Fintype.card β := by
  have h := fRank_add_ker_eq_card F E
  omega

/-- If `fColMap F E` has trivial kernel, then `fRank F E = |beta|`. -/
theorem fRank_eq_card_cols_of_ker_eq_bot (F : Type*) {M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {α β : Type*} [Fintype β] {E : Matrix α β M} (hker : LinearMap.ker (fColMap F E) = ⊥) :
    fRank F E = Fintype.card β := by
  have h := fRank_add_ker_eq_card F E
  rw [hker, finrank_bot, add_zero] at h
  exact h

/-- Two matrices with identical `F`-linear column kernels have identical `F`-ranks. -/
theorem fRank_eq_of_ker_eq (F : Type*) {M₁ M₂ : Type*} [Field F] [AddCommGroup M₁] [Module F M₁]
    [AddCommGroup M₂] [Module F M₂] {α₁ α₂ β : Type*} [Fintype β]
    {E₁ : Matrix α₁ β M₁} {E₂ : Matrix α₂ β M₂}
    (hker : LinearMap.ker (fColMap F E₁) = LinearMap.ker (fColMap F E₂)) :
    fRank F E₁ = fRank F E₂ := by
  have h1 := fRank_add_ker_eq_card F E₁
  have h2 := fRank_add_ker_eq_card F E₂
  rw [hker] at h1
  omega

/-- Coefficient matrix `Coeff(E)` of a matrix `E` with entries in `F[t_1, ..., t_k]_{<= d}`
(Definition 6.6 generalized to `k` formal variables). -/
noncomputable def coeffMat {F : Type*} [Field F] {k : ℕ} {α β : Type*}
    (d : ℕ) (E : Matrix α β (MvPolynomial (Fin k) F)) :
    Matrix (monomSet k d × α) β F :=
  fun ⟨e, i⟩ j => (E i j).coeff e.1

/-- `fRank F E` equals the `F`-matrix rank of `coeffMat d E` when all entries have total degree `<= d`
(Definition 6.6 rank equality). -/
theorem fRank_eq_coeffMat_rank {F : Type*} [Field F] {k d : ℕ} {α β : Type*} [Fintype β]
    (E : Matrix α β (MvPolynomial (Fin k) F))
    (hdeg : ∀ i j, (E i j).totalDegree ≤ d) :
    fRank F E = (coeffMat d E).rank := by
  have hker : LinearMap.ker (fColMap F E) = LinearMap.ker (coeffMat d E).mulVecLin := by
    ext c
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, fColMap, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, coeffMat]
    constructor
    · intro h ⟨e, i⟩
      have hi := congrArg (fun p : MvPolynomial (Fin k) F => p.coeff e.1) (h i)
      simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm] using hi
    · intro h i
      ext e
      rw [MvPolynomial.coeff_sum]
      by_cases he : expWt e ≤ d
      · have hmem : e ∈ monomSet k d := mem_monomSet.mpr he
        have hi := h ⟨⟨e, hmem⟩, i⟩
        simpa [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm] using hi
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        have hzero : (E i j).coeff e = 0 := by
          by_contra hne
          have hle := (expWt_le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans (hdeg i j)
          exact he hle
        rw [hzero, mul_zero]
  have h1 := fRank_add_ker_eq_card F E
  have h2 := LinearMap.finrank_range_add_finrank_ker (coeffMat d E).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [hker] at h1
  change fRank F E = Module.finrank F (LinearMap.range (coeffMat d E).mulVecLin)
  omega

/-- Over any field `F`, a matrix `A` has a subset of `A.rank` linearly independent rows. -/
theorem exists_linIndep_rows_card_eq_rank {F : Type*} [Field F] {α β : Type*}
    [Fintype α] [Fintype β] (A : Matrix α β F) :
    ∃ R : Finset α, R.card = A.rank ∧ LinearIndependent F (fun r : R => A.row r.1) := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent F (Set.range A.row)
  have ht_fin : t.Finite := (Set.toFinite (Set.range A.row)).subset ht_sub
  let tFin : Finset (β → F) := ht_fin.toFinset
  have hchoose : ∀ v ∈ tFin, ∃ r : α, A.row r = v := fun v hv => ht_sub (ht_fin.mem_toFinset.mp hv)
  let pick : (v : β → F) → v ∈ tFin → α := fun v hv => Classical.choose (hchoose v hv)
  have hpick_spec : ∀ (v : β → F) (hv : v ∈ tFin), A.row (pick v hv) = v :=
    fun v hv => Classical.choose_spec (hchoose v hv)
  let R : Finset α := tFin.attach.image (fun x => pick x.1 x.2)
  have hpick_inj : Function.Injective (fun x : tFin => pick x.1 x.2) := by
    intro x y hEq
    dsimp only at hEq
    ext1
    rw [← hpick_spec x.1 x.2, ← hpick_spec y.1 y.2, hEq]
  have hR_card : R.card = tFin.card := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
  have hrow_range : Set.range (fun r : R => A.row r.1) = t := by
    ext v
    constructor
    · rintro ⟨⟨r, hr⟩, rfl⟩
      rcases Finset.mem_image.mp hr with ⟨⟨w, hw⟩, _, rfl⟩
      dsimp only
      rw [hpick_spec w hw]
      exact ht_fin.mem_toFinset.mp hw
    · intro hv
      have hv' : v ∈ tFin := ht_fin.mem_toFinset.mpr hv
      refine ⟨⟨pick v hv', Finset.mem_image.mpr ⟨⟨v, hv'⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
      exact hpick_spec v hv'
  have hR_li : LinearIndependent F (fun r : R => A.row r.1) := by
    have hinj : Function.Injective (fun r : R => A.row r.1) := by
      intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hEq
      rcases Finset.mem_image.mp hr₁ with ⟨⟨v₁, hv₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨⟨v₂, hv₂⟩, _, rfl⟩
      dsimp only at hEq
      rw [hpick_spec v₁ hv₁, hpick_spec v₂ hv₂] at hEq
      subst hEq
      rfl
    have hli_set : LinearIndependent F ((↑) : Set.range (fun r : R => A.row r.1) → (β → F)) := by
      rw [hrow_range]
      exact ht_li
    exact hli_set.comp (fun r : R => ⟨A.row r.1, Set.mem_range_self r⟩)
      (fun r₁ r₂ h => hinj (congrArg Subtype.val h))
  refine ⟨R, ?_, hR_li⟩
  have hfin : Module.finrank F (Submodule.span F (Set.range (fun r : R => A.row r.1))) =
      Fintype.card R := finrank_span_eq_card hR_li
  rw [Fintype.card_coe] at hfin
  rw [← hfin, hrow_range, ht_span, A.rank_eq_finrank_span_row]

/-- Over any field `F`, a matrix `A` has a subset of `A.rank` linearly independent columns. -/
theorem exists_linIndep_cols_card_eq_rank {F : Type*} [Field F] {α β : Type*}
    [Fintype α] [Fintype β] (A : Matrix α β F) :
    ∃ P : Finset β, P.card = A.rank ∧ LinearIndependent F (fun j : P => A.col j.1) := by
  obtain ⟨P, hcard, hli⟩ := exists_linIndep_rows_card_eq_rank Aᵀ
  rw [Matrix.rank_transpose] at hcard
  exact ⟨P, hcard, hli⟩

/-- Evaluation matrix `EVAL^m(S, W)` (Definition 6.7): rows are indexed by `(x, j)` with `x in S`
and `expWt j < m`, columns by `W`, and entry `((x, j), alpha)` is `(X^alpha)^{(j)}(x)`. -/
noncomputable def evalMat {R : Type*} [CommRing R] {n : ℕ} (m : ℕ)
    (S : Finset (Fin n → R)) (W : Finset (Fin n →₀ ℕ)) :
    Matrix (S × derivSet n m) W R :=
  fun ⟨x, j⟩ α => MvPolynomial.eval x.1 (mvHasseDeriv j.1 (MvPolynomial.monomial α.1 (1 : R)))

/-- Polynomial in `F[x_1, ..., x_n]` determined by a coefficient vector `c : W -> F`. -/
noncomputable def polyOfCoeffs {F : Type*} [Field F] {n : ℕ}
    (W : Finset (Fin n →₀ ℕ)) (c : W → F) : MvPolynomial (Fin n) F :=
  ∑ α : W, MvPolynomial.monomial α.1 (c α)

/-- Coefficients of `polyOfCoeffs W c`. -/
theorem coeff_polyOfCoeffs {F : Type*} [Field F] {n : ℕ}
    (W : Finset (Fin n →₀ ℕ)) (c : W → F) (e : Fin n →₀ ℕ) :
    (polyOfCoeffs W c).coeff e = if h : e ∈ W then c ⟨e, h⟩ else 0 := by
  unfold polyOfCoeffs
  rw [MvPolynomial.coeff_sum]
  by_cases h : e ∈ W
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨e, h⟩]
    · simp
    · intro α _ hne
      have hne' : α.1 ≠ e := fun hEq => hne (Subtype.ext hEq)
      simp [hne']
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun α _ => ?_
    have hne : α.1 ≠ e := fun hEq => h (hEq ▸ α.2)
    simp [hne]

/-- `polyOfCoeffs W c` is supported in `W`. -/
theorem support_polyOfCoeffs_subset {F : Type*} [Field F] {n : ℕ}
    (W : Finset (Fin n →₀ ℕ)) (c : W → F) :
    (polyOfCoeffs W c).support ⊆ W := by
  intro e he
  by_contra hnot
  have h0 : (polyOfCoeffs W c).coeff e = 0 := by
    rw [coeff_polyOfCoeffs]
    simp [hnot]
  exact MvPolynomial.mem_support_iff.mp he h0

/-- `polyOfCoeffs W` is injective. -/
theorem polyOfCoeffs_injective {F : Type*} [Field F] {n : ℕ} (W : Finset (Fin n →₀ ℕ)) :
    Function.Injective (polyOfCoeffs (F := F) W) := by
  intro c₁ c₂ hEq
  ext ⟨e, he⟩
  have h := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff e) hEq
  simpa [coeff_polyOfCoeffs, he] using h

/-- Every polynomial supported in `W` arises from `polyOfCoeffs W`. -/
theorem polyOfCoeffs_surj_of_support_subset {F : Type*} [Field F] {n : ℕ}
    {W : Finset (Fin n →₀ ℕ)} {f : MvPolynomial (Fin n) F} (hsupp : f.support ⊆ W) :
    polyOfCoeffs W (fun α : W => f.coeff α.1) = f := by
  ext e
  rw [coeff_polyOfCoeffs]
  by_cases he : e ∈ W
  · simp [he]
  · simp only [he, ↓reduceDIte]
    exact (MvPolynomial.notMem_support_iff.mp (fun hmem => he (hsupp hmem))).symm

/-- Kernel characterization for `evalMat m S W`: `c` is in the `F`-kernel iff `polyOfCoeffs W c`
vanishes to order `m` on every point `x in S`. -/
theorem mem_ker_fColMap_evalMat_iff {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {n m : ℕ} (S : Finset (Fin n → R)) (W : Finset (Fin n →₀ ℕ)) (c : W → F) :
    c ∈ LinearMap.ker (fColMap F (evalMat m S W)) ↔
      ∀ x ∈ S, vanishesToOrder (MvPolynomial.map (algebraMap F R) (polyOfCoeffs W c)) x m := by
  have heval_lin : ∀ (x : Fin n → R) (j : Fin n →₀ ℕ),
      ∑ α : W, c α • MvPolynomial.eval x (mvHasseDeriv j (MvPolynomial.monomial α.1 (1 : R))) =
        MvPolynomial.eval x (mvHasseDeriv j (MvPolynomial.map (algebraMap F R) (polyOfCoeffs W c))) := by
    intro x j
    have hmap : MvPolynomial.map (algebraMap F R) (polyOfCoeffs W c) =
        ∑ α : W, MvPolynomial.C (algebraMap F R (c α)) * MvPolynomial.monomial α.1 (1 : R) := by
      unfold polyOfCoeffs
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmap, mvHasseDeriv_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, Algebra.smul_def]
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, fColMap, LinearMap.coe_mk,
    AddHom.coe_mk, evalMat, vanishesToOrder]
  constructor
  · intro h x hx j hj
    rw [← heval_lin x j]
    exact h ⟨⟨x, hx⟩, ⟨j, mem_derivSet.mpr hj⟩⟩
  · intro h ⟨⟨x, hx⟩, ⟨j, hj⟩⟩
    rw [heval_lin x j]
    exact h x hx j (mem_derivSet.mp hj)

/-- A `k`-tuple of vectors in `F^n`. -/
abbrev Tuple (F : Type*) (k n : ℕ) := Fin k → (Fin n → F)

/-- Homogeneous linear-form vector `sum_{s=1}^k u_s t_s in (F[t_1, ..., t_k])^n`. -/
noncomputable def linFormVec {F : Type*} [Field F] {k n : ℕ} (u : Tuple F k n) :
    Fin n → MvPolynomial (Fin k) F :=
  fun i => ∑ s : Fin k, MvPolynomial.C (u s i) * MvPolynomial.X s

/-- The map `u |-> linFormVec u` is injective. -/
theorem linFormVec_injective {F : Type*} [Field F] {k n : ℕ} :
    Function.Injective (linFormVec (F := F) (k := k) (n := n)) := by
  intro u v hEq
  ext s i
  have hi := congrArg (fun p : MvPolynomial (Fin k) F => p.coeff (Finsupp.single s 1))
    (congrFun hEq i)
  have hcoeff : ∀ w : Tuple F k n,
      (linFormVec w i).coeff (Finsupp.single s 1) = w s i := by
    intro w
    unfold linFormVec
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single s]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro s' _ hne
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne' : Finsupp.single s' 1 ≠ Finsupp.single s 1 := by
        intro h
        exact hne ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0)) h)
      simp [hne']
    · intro habs
      exact absurd (Finset.mem_univ s) habs
  simpa [hcoeff] using hi

/-- The set `V_k = { sum_{s=1}^k u_s t_s | u_1, ..., u_k in F^n } <= (F[t_1, ..., t_k])^n`. -/
noncomputable def VSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    Finset (Fin n → MvPolynomial (Fin k) F) :=
  Finset.univ.image (linFormVec (F := F) (k := k) (n := n))

/-- The set of linearly independent `k`-tuples of vectors in `F^n`. -/
noncomputable def VFullTuples (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    Finset (Tuple F k n) :=
  letI := Classical.decPred (fun u : Tuple F k n => LinearIndependent F u)
  Finset.univ.filter (fun u : Tuple F k n => LinearIndependent F u)

/-- Membership in `VFullTuples F k n` is equivalent to `LinearIndependent F u`. -/
@[simp]
theorem mem_VFullTuples {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}
    {u : Tuple F k n} :
    u ∈ VFullTuples F k n ↔ LinearIndependent F u := by
  simp [VFullTuples]

/-- The set `V_{k, full} <= V_k` of linear-form vectors with linearly independent coefficients. -/
noncomputable def VFullSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    Finset (Fin n → MvPolynomial (Fin k) F) :=
  (VFullTuples F k n).image (linFormVec (F := F) (k := k) (n := n))

/-- `VFullSet F k n` is a subset of `VSet F k n`. -/
theorem VFullSet_subset_VSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    VFullSet F k n ⊆ VSet F k n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩

/-- `VFullSet` and `VFullTuples` have equal cardinality. -/
theorem card_VFullSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    (VFullSet F k n).card = (VFullTuples F k n).card :=
  Finset.card_image_of_injective _ linFormVec_injective

/-- Every `VFullTuples F k n` is nonempty when `k <= n`. -/
theorem VFullTuples_nonempty {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) : (VFullTuples F k n).Nonempty := by
  let u : Tuple F k n := fun s => Pi.single ⟨s.1, lt_of_lt_of_le s.2 hkn⟩ (1 : F)
  refine ⟨u, mem_VFullTuples.mpr ?_⟩
  let hbas := Pi.basisFun F (Fin n)
  have hli := hbas.linearIndependent.comp
    (fun s : Fin k => (⟨s.1, lt_of_lt_of_le s.2 hkn⟩ : Fin n))
    (fun s₁ s₂ h => Fin.ext (by simpa using congrArg Fin.val h))
  convert hli using 1
  ext s i
  simp [u, hbas]

/-- Cardinality of `VFullSet F k n` is strictly positive when `k <= n`. -/
theorem card_VFullSet_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) : 0 < (VFullSet F k n).card := by
  rw [card_VFullSet]
  exact Finset.card_pos.mpr (VFullTuples_nonempty hkn)

/-- Every entry of `evalMat m S (monomSet n d)` evaluated on `S <= VSet F k n` has total degree
at most `d` in the formal variables `t_1, ..., t_k`. -/
theorem totalDegree_evalMat_VSet_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n m d : ℕ} {S : Finset (Fin n → MvPolynomial (Fin k) F)}
    (hS : S ⊆ VSet F k n) (row : S × derivSet n m) (col : monomSet n d) :
    (evalMat m S (monomSet n d) row col).totalDegree ≤ d := by
  classical
  rcases row with ⟨⟨x, hx⟩, ⟨j, hj⟩⟩
  rcases Finset.mem_image.mp (hS hx) with ⟨u, _, rfl⟩
  simp only [evalMat, mvHasseDeriv_monomial]
  by_cases hle : j ≤ col.1
  · simp only [hle, ↓reduceIte, MvPolynomial.eval_monomial]
    have hlin_deg : ∀ i : Fin n, (linFormVec u i).totalDegree ≤ 1 := by
      intro i
      unfold linFormVec
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun s _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hprod_deg : ((col.1 - j).prod fun i e => (linFormVec u i) ^ e).totalDegree ≤
        expWt (col.1 - j) := by
      rw [Finsupp.prod_fintype]
      · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        unfold expWt
        refine Finset.sum_le_sum fun i _ => ?_
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left ((col.1 - j) i) (hlin_deg i))
      · intro _; simp
    have hwt : expWt (col.1 - j) ≤ d := by
      rw [expWt_sub_of_le hle]
      have hc := mem_monomSet.mp col.2
      omega
    have hcoeff_deg :
        (((∏ i : Fin n, Nat.choose (col.1 i) (j i) : ℕ) : MvPolynomial (Fin k) F) * 1).totalDegree = 0 := by
      rw [mul_one, ← map_natCast MvPolynomial.C]
      exact MvPolynomial.totalDegree_C _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hcoeff_deg, zero_add]; exact hprod_deg.trans hwt)
  · simp [hle]

/-- Lemma 6.8 (generalized to arbitrary `k >= 1`, fixing the p. 24 `M_{d,n}` vs `W_{d,n}` typo and
the `n = 0` boundary): for `d < m * q^k`, `rank_F(EVAL^m(V_k, W_{d,n})) = |W_{d,n}| = choose(d+n, n)`. -/
theorem lemma_6_8_evalMat_VSet_fRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n m d : ℕ} (hd : d < m * (Fintype.card F) ^ k) :
    fRank F (evalMat m (VSet F k n) (monomSet n d)) = Nat.choose (d + n) n := by
  classical
  have hker : LinearMap.ker (fColMap F (evalMat m (VSet F k n) (monomSet n d))) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    by_contra hne
    let f : MvPolynomial (Fin n) F := polyOfCoeffs (monomSet n d) c
    have hf_ne : f ≠ 0 := fun h0 =>
      hne (polyOfCoeffs_injective (monomSet n d) (by simpa [f, polyOfCoeffs] using h0))
    have hf_deg : f.totalDegree ≤ d := by
      rw [totalDegree_le_iff_expWt]
      intro e he
      exact mem_monomSet.mp (support_polyOfCoeffs_subset (monomSet n d) c he)
    have hvan : ∀ x ∈ VSet F k n,
        vanishesToOrder (MvPolynomial.map MvPolynomial.C f) x m :=
      (mem_ker_fColMap_evalMat_iff (VSet F k n) (monomSet n d) c).mp hc
    -- Embed `F[t_1, ..., t_k]` into its fraction field `K_k = FractionRing (F[t_1, ..., t_k])`
    let Rk := MvPolynomial (Fin k) F
    let Kk := FractionRing Rk
    let φ : Rk →+* Kk := algebraMap Rk Kk
    have hφ_inj : Function.Injective φ := IsFractionRing.injective Rk Kk
    let fK : MvPolynomial (Fin n) Kk := MvPolynomial.map φ (MvPolynomial.map MvPolynomial.C f)
    have hfK_ne : fK ≠ 0 := by
      intro h0
      apply hf_ne
      have h1 : MvPolynomial.map MvPolynomial.C f = 0 :=
        MvPolynomial.map_injective φ hφ_inj (by simpa [fK] using h0)
      exact MvPolynomial.map_injective MvPolynomial.C (MvPolynomial.C_injective (Fin k) F) (by simpa using h1)
    have hfK_deg : fK.totalDegree ≤ d := by
      rw [totalDegree_le_iff_expWt]
      intro e he
      have hne' : fK.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have hfe : f.coeff e ≠ 0 := by
        intro h0
        apply hne'
        simp [fK, MvPolynomial.coeff_map, h0]
      exact (expWt_le_totalDegree (MvPolynomial.mem_support_iff.mpr hfe)).trans hf_deg
    -- Construct the 1D coordinate grid `Uk` of size `q^k` inside `Kk`
    let lin1 : (Fin k → F) → Rk := fun a => ∑ s : Fin k, MvPolynomial.C (a s) * MvPolynomial.X s
    have hlin1_inj : Function.Injective lin1 := by
      intro a b hEq
      ext s
      have hc1 : ∀ w : Fin k → F, (lin1 w).coeff (Finsupp.single s 1) = w s := by
        intro w
        unfold lin1
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single s]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          simp
        · intro s' _ hne'
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hs' : Finsupp.single s' 1 ≠ Finsupp.single s 1 := fun h =>
            hne' ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0)) h)
          simp [hs']
        · intro habs; exact absurd (Finset.mem_univ s) habs
      simpa [hc1] using congrArg (fun p : Rk => p.coeff (Finsupp.single s 1)) hEq
    let Uk : Finset Kk := Finset.univ.image (φ ∘ lin1)
    have hUk_card : Uk.card = (Fintype.card F) ^ k := by
      rw [Finset.card_image_of_injective _ (hφ_inj.comp hlin1_inj), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin]
    have hvan_grid : ∀ a ∈ Fintype.piFinset (fun _ : Fin n => Uk), vanishesToOrder fK a m := by
      intro a ha
      rw [Fintype.mem_piFinset] at ha
      have hcoord : ∀ i : Fin n, ∃ cᵢ : Fin k → F, φ (lin1 cᵢ) = a i := fun i => by
        rcases Finset.mem_image.mp (ha i) with ⟨cᵢ, _, hEq⟩
        exact ⟨cᵢ, hEq⟩
      let u : Tuple F k n := fun s i => Classical.choose (hcoord i) s
      have ha_eq : a = φ ∘ linFormVec u := by
        funext i
        exact (Classical.choose_spec (hcoord i)).symm
      rw [ha_eq]
      exact (vanishesToOrder_map_iff φ hφ_inj (MvPolynomial.map MvPolynomial.C f)
        (linFormVec u) m).mpr (hvan (linFormVec u) (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))
    cases n with
    | zero =>
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        simp only [Nat.not_le, Nat.lt_one_iff] at hm0
        subst hm0; simp at hd
      have hv0 := hvan_grid (fun i => Fin.elim0 i) (by rw [Fintype.mem_piFinset]; intro i; exact Fin.elim0 i)
      have hle := (le_polyMult_iff_vanishesToOrder hfK_ne _ m).mpr hv0
      rw [polyMult_fin0_eq_zero hfK_ne] at hle
      omega
    | succ n' =>
      have hsz := mult_schwartz_zippel_vanish_grid hfK_ne hfK_deg Uk hvan_grid
      rw [hUk_card, Nat.add_sub_cancel] at hsz
      have hq_pos : 0 < ((Fintype.card F) ^ k) ^ n' :=
        pow_pos (pow_pos Fintype.card_pos k) n'
      have hmul : m * (Fintype.card F) ^ k * ((Fintype.card F) ^ k) ^ n' ≤
          d * ((Fintype.card F) ^ k) ^ n' := by
        simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hsz
      have hle : m * (Fintype.card F) ^ k ≤ d := Nat.le_of_mul_le_mul_right hmul hq_pos
      omega
  rw [fRank_eq_card_cols_of_ker_eq_bot F hker, Fintype.card_coe, card_monomSet]

/-- Helper: extend any linearly independent `k`-tuple in `F^n` (`k <= n`) to a basis of `F^n`. -/
theorem exists_basis_extending_linIndep {F : Type*} [Field F] {k n : ℕ} (hkn : k ≤ n)
    {u : Tuple F k n} (hu : LinearIndependent F u) :
    ∃ b : Module.Basis (Fin n) F (Fin n → F),
      ∀ s : Fin k, b ⟨s.1, lt_of_lt_of_le s.2 hkn⟩ = u s := by
  classical
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range u)
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hfinW : Module.finrank F W = k := by
    simpa [W] using finrank_span_eq_card hu
  have hfinTot : Module.finrank F W + Module.finrank F W' = n := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    simpa [Module.finrank_fintype_fun_eq_card] using h
  have hfinW' : Module.finrank F W' = n - k := by omega
  let bW : Module.Basis (Fin k) F W := Module.Basis.span hu
  let bW' : Module.Basis (Fin (n - k)) F W' := Module.finBasisOfFinrankEq F W' hfinW'
  let eProd : (W × W') ≃ₗ[F] (Fin n → F) := Submodule.prodEquivOfIsCompl W W' hcompl
  let bProd : Module.Basis (Fin k ⊕ Fin (n - k)) F (Fin n → F) :=
    (bW.prod bW').map eProd
  let eIdx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  refine ⟨bProd.reindex eIdx, fun s => ?_⟩
  have hidx : eIdx (Sum.inl s) = ⟨s.1, lt_of_lt_of_le s.2 hkn⟩ := by
    ext
    simp [eIdx]
  rw [← hidx, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  have hbProd_inl : bProd (Sum.inl s) = eProd (bW s, 0) := by
    simp [bProd, Module.Basis.map_apply, Module.Basis.prod_apply]
  rw [hbProd_inl]
  change (bW s : Fin n → F) + (0 : W') = u s
  rw [Submodule.coe_zero, add_zero]
  exact congrArg Subtype.val (Module.Basis.span_apply hu s)

/-- Helper: every `k`-tuple of vectors in `F^n` (`k <= n`) lies in the `F`-span of some linearly
independent `k`-tuple. -/
theorem exists_VFullTuple_spanning {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) (u : Tuple F k n) :
    ∃ (v : Tuple F k n) (A : Fin k → Fin k → F),
      v ∈ VFullTuples F k n ∧ ∀ s : Fin k, u s = ∑ j : Fin k, A j s • v j := by
  classical
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range u)
  set r := Module.finrank F W
  have hr_le : r ≤ k := by
    have h1 : Module.finrank F W ≤ (Set.range u).toFinset.card := by
      simpa [W] using finrank_span_le_card (R := F) (Set.range u)
    have h2 : (Set.range u).toFinset.card ≤ k := by
      calc
        (Set.range u).toFinset.card = (Finset.univ.image u).card := by
          congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = k := by simp
    exact h1.trans h2
  have hrn : r ≤ n := hr_le.trans hkn
  let bW : Module.Basis (Fin r) F W := Module.finBasisOfFinrankEq F W rfl
  let w : Tuple F r n := fun i => (bW i : Fin n → F)
  have hw_li : LinearIndependent F w :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨b, hb⟩ := exists_basis_extending_linIndep hrn hw_li
  let v : Tuple F k n := fun j => b ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
  have hv_li : LinearIndependent F v :=
    b.linearIndependent.comp (fun j : Fin k => (⟨j.1, lt_of_lt_of_le j.2 hkn⟩ : Fin n))
      (fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h))
  let bv : Module.Basis (Fin k) F (Submodule.span F (Set.range v)) := Module.Basis.span hv_li
  have hsub : W ≤ Submodule.span F (Set.range v) := by
    intro x hx
    have hmem : ∀ y : W, (y : Fin n → F) ∈ Submodule.span F (Set.range v) := by
      intro y
      rw [← bW.sum_repr y, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [SetLike.val_smul]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨i.1, lt_of_lt_of_le i.2 hr_le⟩, ?_⟩
      change b ⟨i.1, _⟩ = (bW i : Fin n → F)
      exact hb i
    exact hmem ⟨x, hx⟩
  refine ⟨v, fun j s => bv.repr ⟨u s, hsub (Submodule.subset_span ⟨s, rfl⟩)⟩ j,
    mem_VFullTuples.mpr hv_li, fun s => ?_⟩
  have hrepr := bv.sum_repr ⟨u s, hsub (Submodule.subset_span ⟨s, rfl⟩)⟩
  have hval := congrArg Subtype.val hrepr
  rw [Submodule.coe_sum] at hval
  symm
  refine Eq.trans ?_ hval
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SetLike.val_smul]
  congr 1
  exact (congrArg Subtype.val (Module.Basis.span_apply hv_li j)).symm

/-- Lemma 6.9 (generalized to arbitrary `k <= n`): restricting `EVAL^m` to `VFullSet` preserves
full `F`-rank `|W_{d,n}| = choose(d+n, n)` whenever `d < m * q^k`. -/
theorem lemma_6_9_evalMat_VFullSet_fRank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n m d : ℕ} (hkn : k ≤ n) (hd : d < m * (Fintype.card F) ^ k) :
    fRank F (evalMat m (VFullSet F k n) (monomSet n d)) = Nat.choose (d + n) n := by
  classical
  have hker_sub : LinearMap.ker (fColMap F (evalMat m (VFullSet F k n) (monomSet n d))) ≤
      LinearMap.ker (fColMap F (evalMat m (VSet F k n) (monomSet n d))) := by
    intro c hc
    rw [mem_ker_fColMap_evalMat_iff] at hc ⊢
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    obtain ⟨v, A, hv_mem, huv⟩ := exists_VFullTuple_spanning hkn u
    have hv_van := hc (linFormVec v) (Finset.mem_image.mpr ⟨v, hv_mem, rfl⟩)
    let Φ : MvPolynomial (Fin k) F →ₐ[F] MvPolynomial (Fin k) F :=
      MvPolynomial.aeval (fun j : Fin k => ∑ s : Fin k, MvPolynomial.C (A j s) * MvPolynomial.X s)
    have hlin_eq : linFormVec u = fun i => Φ (linFormVec v i) := by
      funext i
      unfold linFormVec
      rw [map_sum]
      have hstep : ∑ j : Fin k, Φ (MvPolynomial.C (v j i) * MvPolynomial.X j) =
          ∑ j : Fin k, ∑ s : Fin k, MvPolynomial.C (A j s * v j i) * MvPolynomial.X s := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, ← map_mul, mul_comm (v j i)]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [huv s, Finset.sum_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.smul_apply, smul_eq_mul]
    intro j hj
    rw [hlin_eq]
    have hev : ∀ g : MvPolynomial (Fin n) F,
        MvPolynomial.eval (fun i => Φ (linFormVec v i))
            (MvPolynomial.map (algebraMap F (MvPolynomial (Fin k) F)) g) =
          Φ (MvPolynomial.eval (linFormVec v)
            (MvPolynomial.map (algebraMap F (MvPolynomial (Fin k) F)) g)) := by
      intro g
      rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
      have hcomp : Φ.toRingHom.comp (algebraMap F (MvPolynomial (Fin k) F)) =
          algebraMap F (MvPolynomial (Fin k) F) := by
        ext a; simp [Φ]
      have h1 := MvPolynomial.hom_eval₂ g (algebraMap F (MvPolynomial (Fin k) F)) Φ.toRingHom (linFormVec v)
      rw [hcomp] at h1
      exact h1.symm
    rw [mvHasseDeriv_map, hev, ← mvHasseDeriv_map, hv_van j hj, map_zero]
  have hker_bot : LinearMap.ker (fColMap F (evalMat m (VSet F k n) (monomSet n d))) = ⊥ := by
    have hfull := lemma_6_8_evalMat_VSet_fRank (F := F) (k := k) (n := n) hd
    have hsum := fRank_add_ker_eq_card F (evalMat m (VSet F k n) (monomSet n d))
    rw [hfull, Fintype.card_coe, card_monomSet] at hsum
    have h0 : Module.finrank F (LinearMap.ker (fColMap F (evalMat m (VSet F k n) (monomSet n d)))) = 0 := by
      omega
    exact Submodule.finrank_eq_zero.mp h0
  rw [hker_bot, le_bot_iff] at hker_sub
  rw [fRank_eq_card_cols_of_ker_eq_bot F hker_sub, Fintype.card_coe, card_monomSet]

/-- Action of `M in GL_n(F)` on a `k`-tuple of vectors in `F^n`. -/
def glActTuple {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (u : Tuple F k n) : Tuple F k n :=
  fun s => M.1.mulVec (u s)

/-- Action of `M in GL_n(F)` on a vector of linear forms `x in (F[t_1, ..., t_k])^n`. -/
noncomputable def glActVec {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → MvPolynomial (Fin k) F) :
    Fin n → MvPolynomial (Fin k) F :=
  fun i => ∑ r : Fin n, MvPolynomial.C (M.1 i r) * x r

/-- `glActVec` and `glActTuple` intertwine `linFormVec`. -/
theorem glActVec_linFormVec {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (u : Tuple F k n) :
    glActVec M (linFormVec u) = linFormVec (glActTuple M u) := by
  funext i
  unfold glActVec linFormVec glActTuple
  simp only [Matrix.mulVec, dotProduct]
  have h1 : ∑ r : Fin n, MvPolynomial.C (M.1 i r) *
        ∑ s : Fin k, MvPolynomial.C (u s r) * MvPolynomial.X s =
      ∑ r : Fin n, ∑ s : Fin k, MvPolynomial.C (M.1 i r * u s r) * MvPolynomial.X s := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← map_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum, Finset.sum_mul]

/-- Multiplicativity of `glActTuple`. -/
theorem glActTuple_mul {F : Type*} [Field F] {k n : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) F) (u : Tuple F k n) :
    glActTuple (M₁ * M₂) u = glActTuple M₁ (glActTuple M₂ u) := by
  ext s i
  simp [glActTuple, Matrix.mulVec_mulVec]

/-- Identity law for `glActTuple`. -/
@[simp]
theorem glActTuple_one {F : Type*} [Field F] {k n : ℕ} (u : Tuple F k n) :
    glActTuple (1 : Matrix.GeneralLinearGroup (Fin n) F) u = u := by
  ext s i
  simp [glActTuple]

/-- Multiplicativity of `glActVec`. -/
theorem glActVec_mul {F : Type*} [Field F] {k n : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → MvPolynomial (Fin k) F) :
    glActVec (M₁ * M₂) x = glActVec M₁ (glActVec M₂ x) := by
  funext i
  unfold glActVec
  have h1 : ∑ r : Fin n, MvPolynomial.C (M₁.1 i r) *
        ∑ t : Fin n, MvPolynomial.C (M₂.1 r t) * x t =
      ∑ r : Fin n, ∑ t : Fin n, MvPolynomial.C (M₁.1 i r * M₂.1 r t) * x t := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, ← map_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change MvPolynomial.C ((M₁.1 * M₂.1) i t) * x t = _
  rw [Matrix.mul_apply, map_sum, Finset.sum_mul]

/-- Identity law for `glActVec`. -/
@[simp]
theorem glActVec_one {F : Type*} [Field F] {k n : ℕ} (x : Fin n → MvPolynomial (Fin k) F) :
    glActVec (1 : Matrix.GeneralLinearGroup (Fin n) F) x = x := by
  ext i
  unfold glActVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hne
    have h0 : (1 : Matrix (Fin n) (Fin n) F) i r = 0 := Matrix.one_apply_ne (Ne.symm hne)
    change MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) F) i r) * x r = 0
    rw [h0, map_zero, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ i) habs

/-- `glActVec M` is injective. -/
theorem glActVec_injective {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Injective (glActVec (k := k) M) := by
  intro x y hEq
  have h := congrArg (glActVec M⁻¹) hEq
  simpa [← glActVec_mul] using h

/-- `glActTuple M` preserves `VFullTuples F k n`. -/
theorem glActTuple_mem_VFullTuples {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) {u : Tuple F k n} (hu : u ∈ VFullTuples F k n) :
    glActTuple M u ∈ VFullTuples F k n := by
  rw [mem_VFullTuples] at hu ⊢
  have hinj : Function.Injective M.1.mulVecLin := by
    intro v₁ v₂ hEq
    have h := congrArg M⁻¹.1.mulVec hEq
    simpa [Matrix.mulVec_mulVec] using h
  exact hu.map' M.1.mulVecLin (LinearMap.ker_eq_bot.mpr hinj)

/-- `glActVec M` preserves `VFullSet F k n`. -/
theorem glActVec_mem_VFullSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) {x : Fin n → MvPolynomial (Fin k) F}
    (hx : x ∈ VFullSet F k n) :
    glActVec M x ∈ VFullSet F k n := by
  classical
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  rw [glActVec_linFormVec]
  exact Finset.mem_image.mpr ⟨glActTuple M u, glActTuple_mem_VFullTuples M hu, rfl⟩

/-- `GL_n(F)` acts transitively on `VFullTuples F k n` (when `k <= n`). -/
theorem gl_acts_transitively_on_VFullTuples {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) {u v : Tuple F k n}
    (hu : u ∈ VFullTuples F k n) (hv : v ∈ VFullTuples F k n) :
    ∃ M : Matrix.GeneralLinearGroup (Fin n) F, glActTuple M u = v := by
  obtain ⟨bu, hbu⟩ := exists_basis_extending_linIndep hkn (mem_VFullTuples.mp hu)
  obtain ⟨bv, hbv⟩ := exists_basis_extending_linIndep hkn (mem_VFullTuples.mp hv)
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := bu.equiv bv (Equiv.refl (Fin n))
  let A : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.toLinearMap
  let B : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    have hcomp : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    calc
      A * B = LinearMap.toMatrix' (e.toLinearMap ∘ₗ e.symm.toLinearMap) :=
        (LinearMap.toMatrix'_comp e.toLinearMap e.symm.toLinearMap).symm
      _ = LinearMap.toMatrix' LinearMap.id := by rw [hcomp]
      _ = 1 := LinearMap.toMatrix'_id
  have hBA : B * A = 1 := by
    have hcomp : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
      ext v; simp
    calc
      B * A = LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ e.toLinearMap) :=
        (LinearMap.toMatrix'_comp e.symm.toLinearMap e.toLinearMap).symm
      _ = LinearMap.toMatrix' LinearMap.id := by rw [hcomp]
      _ = 1 := LinearMap.toMatrix'_id
  let M : Matrix.GeneralLinearGroup (Fin n) F := ⟨A, B, hAB, hBA⟩
  refine ⟨M, ?_⟩
  ext s i
  have hmul : A.mulVec (u s) = e (u s) := LinearMap.toMatrix'_mulVec e.toLinearMap (u s)
  have heu : e (u s) = v s := by
    rw [← hbu s, ← hbv s]
    simp [e]
  exact congrFun (hmul.trans heu) i

/-- `GL_n(F)` acts transitively on `VFullSet F k n` (when `k <= n`). -/
theorem gl_acts_transitively_on_VFullSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) {x y : Fin n → MvPolynomial (Fin k) F}
    (hx : x ∈ VFullSet F k n) (hy : y ∈ VFullSet F k n) :
    ∃ M : Matrix.GeneralLinearGroup (Fin n) F, glActVec M x = y := by
  classical
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
  obtain ⟨M, hM⟩ := gl_acts_transitively_on_VFullTuples hkn hu hv
  exact ⟨M, by rw [glActVec_linFormVec, hM]⟩

/-- Polynomial action `(polyAct M f)(x) = f(M^{-1} x)` as an `F`-algebra homomorphism. -/
noncomputable def polyAct {F : Type*} [Field F] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun i : Fin n => ∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r) * MvPolynomial.X r)

/-- `polyAct M` is inverted by `polyAct M^{-1}`. -/
theorem polyAct_inv_comp {F : Type*} [Field F] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (f : MvPolynomial (Fin n) F) :
    polyAct M⁻¹ (polyAct M f) = f := by
  change (polyAct M⁻¹).comp (polyAct M) f = AlgHom.id F _ f
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, polyAct, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, inv_inv, AlgHom.id_apply]
  have h1 : ∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r) *
        ∑ t : Fin n, MvPolynomial.C (M.1 r t) * MvPolynomial.X t =
      ∑ t : Fin n, MvPolynomial.C ((M⁻¹.1 * M.1) i t) * MvPolynomial.X t := by
    calc
      ∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r) *
            ∑ t : Fin n, MvPolynomial.C (M.1 r t) * MvPolynomial.X t
        = ∑ r : Fin n, ∑ t : Fin n, MvPolynomial.C (M⁻¹.1 i r * M.1 r t) * MvPolynomial.X t := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← mul_assoc, ← map_mul]
      _ = ∑ t : Fin n, ∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r * M.1 r t) * MvPolynomial.X t :=
          Finset.sum_comm
      _ = ∑ t : Fin n, MvPolynomial.C ((M⁻¹.1 * M.1) i t) * MvPolynomial.X t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [h1]
  have hmul : M⁻¹.1 * M.1 = 1 := Units.inv_mul M
  rw [hmul, Finset.sum_eq_single i]
  · simp
  · intro t _ hne
    rw [Matrix.one_apply_ne (Ne.symm hne), map_zero, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ i) habs

/-- `polyAct M` preserves `totalDegree <= d`. -/
theorem totalDegree_polyAct_le {F : Type*} [Field F] {n d : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) {f : MvPolynomial (Fin n) F}
    (hdeg : f.totalDegree ≤ d) :
    (polyAct M f).totalDegree ≤ d := by
  have hlin : ∀ i : Fin n,
      (∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r) * MvPolynomial.X r).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun r _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  rw [polyAct, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun e he => ?_
  rw [MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h1 : ∑ i : Fin n, ((∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r) * MvPolynomial.X r) ^ e i).totalDegree ≤
      expWt e := by
    unfold expWt
    refine Finset.sum_le_sum fun i _ => ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (e i) (hlin i))
  exact h1.trans ((expWt_le_totalDegree he).trans hdeg)

/-- `polyAct M` transports vanishing to order `m` from `x` to `glActVec M x` (via Lemma 6.4). -/
theorem vanishesToOrder_polyAct {F : Type*} [Field F] {k n m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (f : MvPolynomial (Fin n) F)
    (x : Fin n → MvPolynomial (Fin k) F)
    (hv : vanishesToOrder (MvPolynomial.map MvPolynomial.C f) x m) :
    vanishesToOrder (MvPolynomial.map MvPolynomial.C (polyAct M f)) (glActVec M x) m := by
  let HM : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin k) F) :=
    fun i => ∑ r : Fin n, MvPolynomial.C (MvPolynomial.C (M⁻¹.1 i r)) * MvPolynomial.X r
  have hcomp : ∀ p : MvPolynomial (Fin n) F, MvPolynomial.map MvPolynomial.C (polyAct M p) =
      MvPolynomial.aeval (R := MvPolynomial (Fin k) F) HM (MvPolynomial.map MvPolynomial.C p) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial e c =>
      simp only [polyAct, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        MvPolynomial.map_monomial, map_mul]
      congr 1
      · exact MvPolynomial.map_C MvPolynomial.C c
      · rw [Finsupp.prod_fintype, Finsupp.prod_fintype, map_prod]
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          simp
        · intro _; simp
        · intro _; simp
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢
      rw [hp, hq]
  have heval_HM : (fun i => MvPolynomial.eval (glActVec M x) (HM i)) = x := by
    funext i
    simp only [HM, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, glActVec]
    calc
      ∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r) *
            ∑ t : Fin n, MvPolynomial.C (M.1 r t) * x t
        = ∑ t : Fin n, MvPolynomial.C ((M⁻¹.1 * M.1) i t) * x t := by
          calc
            ∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r) *
                  ∑ t : Fin n, MvPolynomial.C (M.1 r t) * x t
              = ∑ r : Fin n, ∑ t : Fin n, MvPolynomial.C (M⁻¹.1 i r * M.1 r t) * x t := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [← mul_assoc, ← map_mul]
            _ = ∑ t : Fin n, ∑ r : Fin n, MvPolynomial.C (M⁻¹.1 i r * M.1 r t) * x t :=
                Finset.sum_comm
            _ = ∑ t : Fin n, MvPolynomial.C ((M⁻¹.1 * M.1) i t) * x t := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      _ = x i := by
          have hmul : M⁻¹.1 * M.1 = 1 := Units.inv_mul M
          rw [hmul, Finset.sum_eq_single i]
          · simp
          · intro t _ hne
            rw [Matrix.one_apply_ne (Ne.symm hne), map_zero, zero_mul]
          · intro habs; exact absurd (Finset.mem_univ i) habs
  rw [hcomp f]
  refine lemma_6_4_vanishesToOrder_comp (MvPolynomial.map MvPolynomial.C f) HM (glActVec M x) ?_
  rw [heval_HM]
  exact hv

/-- Claim 6.11 (`GL_n(F)` invariance of `EVAL^m` rank, proved via Lemma 6.4):
`rank_F(EVAL^m(M . S, W_{d,n})) = rank_F(EVAL^m(S, W_{d,n}))`. -/
theorem claim_6_11_evalMat_gl_action_fRank {F : Type*} [Field F] [DecidableEq F] {k n m d : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F)
    (S : Finset (Fin n → MvPolynomial (Fin k) F)) :
    fRank F (evalMat m (S.image (glActVec M)) (monomSet n d)) =
      fRank F (evalMat m S (monomSet n d)) := by
  let W := monomSet n d
  let T : (W → F) →ₗ[F] (W → F) :=
    { toFun := fun c α => (polyAct M (polyOfCoeffs W c)).coeff α.1
      map_add' := fun c₁ c₂ => by
        ext α
        have hadd : polyOfCoeffs W (c₁ + c₂) = polyOfCoeffs W c₁ + polyOfCoeffs W c₂ := by
          unfold polyOfCoeffs
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => by simp [Pi.add_apply, map_add]
        rw [hadd, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rfl
      map_smul' := fun r c => by
        ext α
        have hsmul : polyOfCoeffs W (r • c) = r • polyOfCoeffs W c := by
          unfold polyOfCoeffs
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun β _ => by simp [Pi.smul_apply, MvPolynomial.smul_monomial]
        rw [hsmul, map_smul, MvPolynomial.coeff_smul]
        rfl }
  have hpoly_T : ∀ c : W → F, polyOfCoeffs W (T c) = polyAct M (polyOfCoeffs W c) := by
    intro c
    refine polyOfCoeffs_surj_of_support_subset ?_
    intro e he
    have hdeg : (polyOfCoeffs W c).totalDegree ≤ d := by
      rw [totalDegree_le_iff_expWt]
      intro a ha
      exact mem_monomSet.mp (support_polyOfCoeffs_subset W c ha)
    exact mem_monomSet.mpr ((expWt_le_totalDegree he).trans (totalDegree_polyAct_le M hdeg))
  let Tinv : (W → F) →ₗ[F] (W → F) :=
    { toFun := fun c α => (polyAct M⁻¹ (polyOfCoeffs W c)).coeff α.1
      map_add' := fun c₁ c₂ => by
        ext α
        have hadd : polyOfCoeffs W (c₁ + c₂) = polyOfCoeffs W c₁ + polyOfCoeffs W c₂ := by
          unfold polyOfCoeffs
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => by simp [Pi.add_apply, map_add]
        rw [hadd, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rfl
      map_smul' := fun r c => by
        ext α
        have hsmul : polyOfCoeffs W (r • c) = r • polyOfCoeffs W c := by
          unfold polyOfCoeffs
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun β _ => by simp [Pi.smul_apply, MvPolynomial.smul_monomial]
        rw [hsmul, map_smul, MvPolynomial.coeff_smul]
        rfl }
  have hpoly_Tinv : ∀ c : W → F, polyOfCoeffs W (Tinv c) = polyAct M⁻¹ (polyOfCoeffs W c) := by
    intro c
    refine polyOfCoeffs_surj_of_support_subset ?_
    intro e he
    have hdeg : (polyOfCoeffs W c).totalDegree ≤ d := by
      rw [totalDegree_le_iff_expWt]
      intro a ha
      exact mem_monomSet.mp (support_polyOfCoeffs_subset W c ha)
    exact mem_monomSet.mpr ((expWt_le_totalDegree he).trans (totalDegree_polyAct_le M⁻¹ hdeg))
  have hmaps : ∀ c ∈ LinearMap.ker (fColMap F (evalMat m S W)),
      T c ∈ LinearMap.ker (fColMap F (evalMat m (S.image (glActVec M)) W)) := by
    intro c hc
    rw [mem_ker_fColMap_evalMat_iff] at hc ⊢
    rw [hpoly_T c]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact vanishesToOrder_polyAct M (polyOfCoeffs W c) x (hc x hx)
  have hmaps_inv : ∀ c ∈ LinearMap.ker (fColMap F (evalMat m (S.image (glActVec M)) W)),
      Tinv c ∈ LinearMap.ker (fColMap F (evalMat m S W)) := by
    intro c hc
    rw [mem_ker_fColMap_evalMat_iff] at hc ⊢
    rw [hpoly_Tinv c]
    intro x hx
    have h1 := vanishesToOrder_polyAct M⁻¹ (polyOfCoeffs W c) (glActVec M x)
      (hc (glActVec M x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    simpa [← glActVec_mul] using h1
  let eKer : LinearMap.ker (fColMap F (evalMat m S W)) ≃ₗ[F]
      LinearMap.ker (fColMap F (evalMat m (S.image (glActVec M)) W)) :=
    { toFun := fun ⟨c, hc⟩ => ⟨T c, hmaps c hc⟩
      map_add' := fun _ _ => Subtype.ext (map_add T _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul T _ _)
      invFun := fun ⟨c, hc⟩ => ⟨Tinv c, hmaps_inv c hc⟩
      left_inv := fun ⟨c, _⟩ => Subtype.ext (polyOfCoeffs_injective W (by
        rw [hpoly_Tinv, hpoly_T, polyAct_inv_comp]))
      right_inv := fun ⟨c, _⟩ => Subtype.ext (polyOfCoeffs_injective W (by
        rw [hpoly_T, hpoly_Tinv]
        simpa using polyAct_inv_comp M⁻¹ (polyOfCoeffs W c))) }
  have hker_eq :
      Module.finrank F (LinearMap.ker (fColMap F (evalMat m (S.image (glActVec M)) W))) =
        Module.finrank F (LinearMap.ker (fColMap F (evalMat m S W))) :=
    eKer.symm.finrank_eq
  have h1 := fRank_add_ker_eq_card F (evalMat m (S.image (glActVec M)) W)
  have h2 := fRank_add_ker_eq_card F (evalMat m S W)
  rw [hker_eq] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

/-- Helper: under transitive action of `GL_n(F)` on `VFullSet F k n`, every point fiber
`{ M in GL_n(F) | glActVec M y = x }` satisfies `|VFullSet| * |fiber| = |GL_n(F)|`. -/
theorem card_gl_fiber_VFullSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hkn : k ≤ n) {x y : Fin n → MvPolynomial (Fin k) F}
    (hx : x ∈ VFullSet F k n) (hy : y ∈ VFullSet F k n) :
    (VFullSet F k n).card *
        (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F => glActVec M y = x)).card =
      Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
  have hsame : ∀ z ∈ VFullSet F k n,
      (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F => glActVec M y = z)).card =
        (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F => glActVec M y = x)).card := by
    intro z hz
    obtain ⟨g, hg⟩ := gl_acts_transitively_on_VFullSet hkn hz hx
    refine Finset.card_bij (fun M _ => g * M) ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      rw [glActVec_mul, hM, hg]
    · intro M₁ _ M₂ _ hEq
      exact mul_left_cancel hEq
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
      refine ⟨g⁻¹ * M, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [glActVec_mul, hM]
      have hinv := congrArg (glActVec g⁻¹) hg
      simpa [← glActVec_mul] using hinv.symm
  have hpart :
      ∑ z ∈ VFullSet F k n,
          (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F => glActVec M y = z)).card =
        Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_eq_sum_card_fiberwise fun M _ => ?_
    exact glActVec_mem_VFullSet M hy
  rw [← hpart]
  calc
    (VFullSet F k n).card *
        (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F => glActVec M y = x)).card
      = ∑ _z ∈ VFullSet F k n,
          (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F => glActVec M y = x)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ z ∈ VFullSet F k n,
          (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F => glActVec M y = z)).card :=
        Finset.sum_congr rfl fun z hz => (hsame z hz).symm

/-- Lemma 6.10 (exact natural-number form, generalized to all `k <= n`): for any `S <= VFullSet`
and `d < m * q^k`, `|S| * choose(d+n, n) <= |VFullSet| * rank_F(EVAL^m(S, W_{d,n}))`. -/
theorem lemma_6_10_evalMat_subset_fRank_nat {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n m d : ℕ} (hkn : k ≤ n) (hd : d < m * (Fintype.card F) ^ k)
    (S : Finset (Fin n → MvPolynomial (Fin k) F)) (hS : S ⊆ VFullSet F k n) :
    S.card * Nat.choose (d + n) n ≤
      (VFullSet F k n).card * fRank F (evalMat m S (monomSet n d)) := by
  let W := monomSet n d
  let Cfull := coeffMat d (evalMat m (VFullSet F k n) W)
  have hCfull_rank : Cfull.rank = Nat.choose (d + n) n := by
    rw [← fRank_eq_coeffMat_rank (evalMat m (VFullSet F k n) W)
      (totalDegree_evalMat_VSet_le (VFullSet_subset_VSet F k n))]
    exact lemma_6_9_evalMat_VFullSet_fRank hkn hd
  obtain ⟨R, hR_card, hR_li⟩ := exists_linIndep_rows_card_eq_rank Cfull
  rw [hCfull_rank] at hR_card
  -- For each `M in GL_n(F)`, let `R_M` be the rows in `R` whose point lies in `M . S`
  let RM : Matrix.GeneralLinearGroup (Fin n) F →
      Finset (monomSet k d × (VFullSet F k n × derivSet n m)) :=
    fun M => R.filter (fun r => r.2.1.1 ∈ S.image (glActVec M))
  have hRM_le : ∀ M : Matrix.GeneralLinearGroup (Fin n) F,
      (RM M).card ≤ fRank F (evalMat m S W) := by
    intro M
    have hMS_sub : S.image (glActVec M) ⊆ VFullSet F k n := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact glActVec_mem_VFullSet M (hS hx)
    have hrank_eq : fRank F (evalMat m S W) = (coeffMat d (evalMat m (S.image (glActVec M)) W)).rank := by
      rw [← claim_6_11_evalMat_gl_action_fRank M S]
      exact fRank_eq_coeffMat_rank _ (totalDegree_evalMat_VSet_le (hMS_sub.trans (VFullSet_subset_VSet F k n)))
    rw [hrank_eq, Matrix.rank_eq_finrank_span_row]
    have hli_M : LinearIndependent F (fun r : RM M => Cfull.row r.1) :=
      hR_li.comp (fun r : RM M => ⟨r.1, (Finset.mem_filter.mp r.2).1⟩)
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hfin := finrank_span_eq_card hli_M
    rw [Fintype.card_coe] at hfin
    rw [← hfin]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨⟨e, ⟨⟨x, hx_full⟩, ⟨j, hj⟩⟩⟩, hr_mem⟩, rfl⟩
    have hx_MS : x ∈ S.image (glActVec M) := (Finset.mem_filter.mp hr_mem).2
    refine Submodule.subset_span ⟨⟨e, ⟨⟨x, hx_MS⟩, ⟨j, hj⟩⟩⟩, ?_⟩
    ext col
    rfl
  -- Double count `sum_{M in GL_n(F)} (RM M).card`
  have hdouble :
      (VFullSet F k n).card * ∑ M : Matrix.GeneralLinearGroup (Fin n) F, (RM M).card =
        R.card * S.card * Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
    have hswap : ∑ M : Matrix.GeneralLinearGroup (Fin n) F, (RM M).card =
        ∑ r ∈ R, (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
          r.2.1.1 ∈ S.image (glActVec M))).card := by
      simp only [RM, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hper_r : ∀ r ∈ R,
        (VFullSet F k n).card *
            (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
              r.2.1.1 ∈ S.image (glActVec M))).card =
          S.card * Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
      intro r _
      let x := r.2.1.1
      have hx : x ∈ VFullSet F k n := r.2.1.2
      have hpw : Set.PairwiseDisjoint (S : Set (Fin n → MvPolynomial (Fin k) F))
          (fun y => Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
            glActVec M y = x)) := by
        intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun M hM₁ hM₂ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM₁ hM₂
          exact hne (glActVec_injective M (hM₁.trans hM₂.symm))
      have hdisj :
          (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
              x ∈ S.image (glActVec M))).card =
            ∑ y ∈ S, (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
              glActVec M y = x)).card := by
        rw [← Finset.card_biUnion hpw]
        congr 1
        ext M
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_biUnion]
      rw [hdisj, Finset.mul_sum]
      calc
        ∑ y ∈ S, (VFullSet F k n).card *
            (Finset.univ.filter (fun M : Matrix.GeneralLinearGroup (Fin n) F =>
              glActVec M y = x)).card
          = ∑ _y ∈ S, Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) :=
            Finset.sum_congr rfl fun y hy => card_gl_fiber_VFullSet hkn hx (hS hy)
        _ = S.card * Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
            rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hper_r, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hsum_le :
      ∑ M : Matrix.GeneralLinearGroup (Fin n) F, (RM M).card ≤
        Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) * fRank F (evalMat m S W) := by
    calc
      ∑ M : Matrix.GeneralLinearGroup (Fin n) F, (RM M).card
        ≤ ∑ _M : Matrix.GeneralLinearGroup (Fin n) F, fRank F (evalMat m S W) :=
          Finset.sum_le_sum fun M _ => hRM_le M
      _ = Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) * fRank F (evalMat m S W) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hgl_pos : 0 < Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  have hprod :
      S.card * Nat.choose (d + n) n * Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) ≤
        (VFullSet F k n).card * fRank F (evalMat m S W) *
          Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
    calc
      S.card * Nat.choose (d + n) n * Fintype.card (Matrix.GeneralLinearGroup (Fin n) F)
        = R.card * S.card * Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by
          rw [hR_card]; ring
      _ = (VFullSet F k n).card * ∑ M : Matrix.GeneralLinearGroup (Fin n) F, (RM M).card :=
          hdouble.symm
      _ ≤ (VFullSet F k n).card *
            (Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) * fRank F (evalMat m S W)) :=
          Nat.mul_le_mul_left _ hsum_le
      _ = (VFullSet F k n).card * fRank F (evalMat m S W) *
            Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) := by ring
  exact Nat.le_of_mul_le_mul_right hprod hgl_pos

/-- Lemma 6.10 (real density form): if `|S| >= delta * |VFullSet|` and `d < m * q^k`, then
`rank_F(EVAL^m(S, W_{d,n})) >= delta * choose(d + n, n)`. -/
theorem lemma_6_10_evalMat_subset_fRank_real {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n m d : ℕ} (hkn : k ≤ n) (hd : d < m * (Fintype.card F) ^ k)
    (S : Finset (Fin n → MvPolynomial (Fin k) F)) (hS : S ⊆ VFullSet F k n)
    {δ : ℝ} (hδ : δ * ((VFullSet F k n).card : ℝ) ≤ (S.card : ℝ)) :
    δ * (Nat.choose (d + n) n : ℝ) ≤ (fRank F (evalMat m S (monomSet n d)) : ℝ) := by
  have hnat := lemma_6_10_evalMat_subset_fRank_nat hkn hd S hS
  have hcast : (S.card : ℝ) * (Nat.choose (d + n) n : ℝ) ≤
      ((VFullSet F k n).card : ℝ) * (fRank F (evalMat m S (monomSet n d)) : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < ((VFullSet F k n).card : ℝ) := Nat.cast_pos.mpr (card_VFullSet_pos hkn)
  have hmul : δ * (Nat.choose (d + n) n : ℝ) * ((VFullSet F k n).card : ℝ) ≤
      (fRank F (evalMat m S (monomSet n d)) : ℝ) * ((VFullSet F k n).card : ℝ) := by
    calc
      δ * (Nat.choose (d + n) n : ℝ) * ((VFullSet F k n).card : ℝ)
        = (δ * ((VFullSet F k n).card : ℝ)) * (Nat.choose (d + n) n : ℝ) := by ring
      _ ≤ (S.card : ℝ) * (Nat.choose (d + n) n : ℝ) :=
          mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
      _ ≤ ((VFullSet F k n).card : ℝ) * (fRank F (evalMat m S (monomSet n d)) : ℝ) := hcast
      _ = (fRank F (evalMat m S (monomSet n d)) : ℝ) * ((VFullSet F k n).card : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hpos

/-- Corollary 6.12 (good monomial subset `P_S(d, r)`): for `k <= n`, `d < r * q^k`, and
`S <= VFullSet`, there exists a subset `P <= W_{d,n}` satisfying
`|S| * choose(d + n, n) <= |VFullSet| * |P|` such that no nonzero `F`-linear combination of
monomials in `P` vanishes to order `r` on every point of `S`. -/
theorem corollary_6_12_good_monom_subset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n r d : ℕ} (hkn : k ≤ n) (hd : d < r * (Fintype.card F) ^ k)
    (S : Finset (Fin n → MvPolynomial (Fin k) F)) (hS : S ⊆ VFullSet F k n) :
    ∃ P : Finset (Fin n →₀ ℕ),
      P ⊆ monomSet n d ∧
      S.card * Nat.choose (d + n) n ≤ (VFullSet F k n).card * P.card ∧
      ∀ f : MvPolynomial (Fin n) F,
        f.support ⊆ P →
        (∀ x ∈ S, vanishesToOrder (MvPolynomial.map MvPolynomial.C f) x r) →
        f = 0 := by
  let W := monomSet n d
  let C := coeffMat d (evalMat r S W)
  have hrank : C.rank = fRank F (evalMat r S W) :=
    (fRank_eq_coeffMat_rank (evalMat r S W)
      (totalDegree_evalMat_VSet_le (hS.trans (VFullSet_subset_VSet F k n)))).symm
  obtain ⟨Psub, hPsub_card, hPsub_li⟩ := exists_linIndep_cols_card_eq_rank C
  let P : Finset (Fin n →₀ ℕ) := Psub.image Subtype.val
  have hP_card : P.card = Psub.card := Finset.card_image_of_injective Psub Subtype.val_injective
  have hP_sub : P ⊆ W := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨α, _, rfl⟩
    exact α.2
  refine ⟨P, hP_sub, ?_, ?_⟩
  · rw [hP_card, hPsub_card, hrank]
    exact lemma_6_10_evalMat_subset_fRank_nat hkn hd S hS
  · intro f hf_supp hf_van
    let c : W → F := fun α => f.coeff α.1
    have hf_eq : polyOfCoeffs W c = f :=
      polyOfCoeffs_surj_of_support_subset (hf_supp.trans hP_sub)
    have hc_ker : c ∈ LinearMap.ker (fColMap F (evalMat r S W)) := by
      rw [mem_ker_fColMap_evalMat_iff, hf_eq]
      exact hf_van
    have hc_Cker : C.mulVec c = 0 := by
      ext ⟨e, ⟨⟨x, hx⟩, ⟨j, hj⟩⟩⟩
      simp only [C, coeffMat, Matrix.mulVec, dotProduct, Pi.zero_apply]
      have h0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨⟨x, hx⟩, ⟨j, hj⟩⟩
      have hc0 := congrArg (fun p : MvPolynomial (Fin k) F => p.coeff e.1) h0
      simpa [fColMap, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm] using hc0
    have hlin_zero : ∑ α : Psub, c α.1 • C.col α.1 = 0 := by
      ext row
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
      have hrow := congrFun hc_Cker row
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [← hrow]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ Psub)]
      · rw [← Finset.sum_coe_sort Psub (fun α => C row α * c α)]
        refine Finset.sum_congr rfl fun α _ => mul_comm _ _
      · intro α _ hnot
        have hnotP : α.1 ∉ P := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨β, hβ, hEq⟩
          exact hnot (Subtype.ext hEq ▸ hβ)
        have hzero : c α = 0 := by
          change f.coeff α.1 = 0
          exact MvPolynomial.notMem_support_iff.mp (fun hs => hnotP (hf_supp hs))
        rw [hzero, mul_zero]
    have hcoeff_zero := Fintype.linearIndependent_iff.mp hPsub_li (fun α : Psub => c α.1) hlin_zero
    ext e
    by_cases he : e ∈ P
    · rcases Finset.mem_image.mp he with ⟨α, hα, rfl⟩
      exact hcoeff_zero ⟨α, hα⟩
    · exact MvPolynomial.notMem_support_iff.mp (fun hs => he (hf_supp hs))

end PNP.DD24EvalMatrixRankCore
