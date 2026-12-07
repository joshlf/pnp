/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchwartzZippelAndPITCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field Kakeya Sets, Polynomial Interpolation, & Dvir's Lower Bound (`Dvir09FiniteFieldKakeyaCore`)

This module formalizes Zeev Dvir's polynomial-method resolution of the finite-field Kakeya
conjecture (*On the size of Kakeya sets in finite fields*, *J. Amer. Math. Soc.* 22(4):1093–1097,
2009, `doi:10.1090/s0894-0347-08-00607-3`), together with its generalized `r`-point Kakeya
(Besicovitch) lower bound and the reusable linear-algebra parameter-counting engine:

1. **Kakeya and `r`-Point Besicovitch Sets (`Section 1`):**
   - Defines `IsKakeyaSet K` (every nonzero direction `v : Fin n → F` admits a full affine line
     `{a + t • v | t : F} ⊆ K`) and the generalized `IsRPointKakeyaSet r K` (every nonzero
     direction admits `≥ r` collinear points in `K`).
   - Proves `IsKakeyaSet.toRPoint` (`IsKakeyaSet K → IsRPointKakeyaSet (Fintype.card F) K`) and
     nonemptiness when `0 < n` and `1 ≤ r`.

2. **Exact Monomial Counting & Parameter-Counting Interpolation (`Section 2`):**
   - Recursively constructs `boundedMonomials n d : Finset (Fin n →₀ Nat)` enumerating all
     `n`-variable monomial exponents of total degree `≤ d`.
   - Proves exact membership (`mem_boundedMonomials`), the hockey-stick identity
     (`sum_range_choose_add`), exact cardinality
     `card_boundedMonomials : (boundedMonomials n d).card = Nat.choose (n + d) n`, and the
     bounding inequalities `card_boundedMonomials_le_pow` (`C(n + d, n) ≤ (d + 1) ^ n`) and
     `factorial_mul_choose_eq_ascFactorial` (`n! * C(n + d, n) = (d + 1).ascFactorial n`).
   - Proves the general finite-dimensional kernel lemma `exists_nonzero_poly_in_ker_of_card_lt`:
     any `F`-linear map `T : MvPolynomial (Fin n) F →ₗ[F] (ι → F)` with
     `Fintype.card ι < Nat.choose (n + d) n` has a nonzero polynomial `P` of total degree `≤ d`
     in its kernel. Specializes immediately to `exists_nonzero_poly_vanishing_on`.

3. **Affine Line Restriction & Homogeneous Top-Degree Extraction (`Section 3`):**
   - Defines `lineRestrict P a v : Polynomial F` evaluating `P(a + t • v)` as a univariate
     polynomial in `t`, proving `lineRestrict_eval`, `lineRestrict_natDegree_le`, and the exact
     top-degree coefficient identity
     `lineRestrict_coeff_eq_eval_homogeneousComponent`: for any `k ≥ P.totalDegree`,
     `(lineRestrict P a v).coeff k = MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P)`.
   - Proves `homogeneousComponent_totalDegree_ne_zero` and `eval_zero_of_isHomogeneous_pos`.

4. **Dvir's 2009 Main Theorem & `r`-Point Kakeya Lower Bound (`Section 4`):**
   - Proves the hitting-set obstruction `rPointKakeya_no_nonzero_low_deg_vanishing`: no nonzero
     polynomial `P` of total degree `< r` (with `1 ≤ r ≤ Fintype.card F` and `0 < n`) can vanish
     on an `r`-point Kakeya set `K`.
   - Deduces `dvir09_r_point_kakeya_lower_bound` (`Nat.choose (n + r - 1) n ≤ K.card`),
     Dvir's original Kakeya lower bound `dvir09_kakeya_lower_bound`
     (`Nat.choose (n + Fintype.card F - 1) n ≤ K.card`), and the factorial form
     `dvir09_kakeya_factorial_bound` (`(Fintype.card F) ^ n ≤ n.factorial * K.card`, as well as
     its rational form `dvir09_kakeya_rat_bound`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Dvir09FiniteFieldKakeyaCore

open scoped BigOperators Polynomial
open PNP.SchwartzZippelPIT

/-! ## Section 1: Finite-Field Kakeya Sets and `r`-Point Besicovitch Sets -/

section KakeyaDefs

/-- A finite subset `K ⊆ F^n` is a *Kakeya set* over a field `F` if for every nonzero direction
`v : Fin n → F`, there exists a base point `a : Fin n → F` such that the entire affine line
`{a + t • v | t : F}` is contained in `K`. -/
def IsKakeyaSet {F : Type} [Field F] {n : Nat} (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 → ∃ a : Fin n → F, ∀ t : F, a + t • v ∈ K

/-- A finite subset `K ⊆ F^n` is an *`r`-point Kakeya (Besicovitch) set* if for every nonzero
direction `v : Fin n → F`, there exist a base point `a : Fin n → F` and a set `T : Finset F`
of cardinality at least `r` such that `a + t • v ∈ K` for every `t ∈ T`. -/
def IsRPointKakeyaSet {F : Type} [Field F] {n : Nat} (r : Nat)
    (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 →
    ∃ a : Fin n → F, ∃ T : Finset F, r ≤ T.card ∧ ∀ t ∈ T, a + t • v ∈ K

/-- Every full finite-field Kakeya set is a `q`-point Kakeya set where `q = Fintype.card F`. -/
theorem IsKakeyaSet.toRPoint {F : Type} [Field F] [Fintype F] {n : Nat}
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    IsRPointKakeyaSet (Fintype.card F) K := by
  intro v hv
  obtain ⟨a, ha⟩ := hK v hv
  exact ⟨a, Finset.univ, by simp, fun t _ => ha t⟩

/-- Monotonicity of `IsRPointKakeyaSet` in the point count `r`. -/
theorem IsRPointKakeyaSet.mono {F : Type} [Field F] {n r₁ r₂ : Nat}
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r₂ K) (hr : r₁ ≤ r₂) :
    IsRPointKakeyaSet r₁ K := by
  intro v hv
  obtain ⟨a, T, hTcard, hT⟩ := hK v hv
  exact ⟨a, T, Nat.le_trans hr hTcard, hT⟩

/-- Every `r`-point Kakeya set with `0 < n` and `1 ≤ r` is nonempty. -/
theorem IsRPointKakeyaSet.nonempty {F : Type} [Field F] {n r : Nat}
    {K : Finset (Fin n → F)} (hn : 0 < n) (hr : 1 ≤ r) (hK : IsRPointKakeyaSet r K) :
    K.Nonempty := by
  let v : Fin n → F := fun _ => 1
  have hv : v ≠ 0 := by
    intro h0
    have h1 : (1 : F) = 0 := congrFun h0 ⟨0, hn⟩
    exact one_ne_zero h1
  obtain ⟨a, T, hTcard, hT⟩ := hK v hv
  have hTne : T.Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hr hTcard))
  obtain ⟨t, ht⟩ := hTne
  exact ⟨a + t • v, hT t ht⟩

/-- Every finite-field Kakeya set in positive dimension `0 < n` is nonempty. -/
theorem IsKakeyaSet.nonempty {F : Type} [Field F] [Fintype F] {n : Nat}
    {K : Finset (Fin n → F)} (hn : 0 < n) (hK : IsKakeyaSet K) :
    K.Nonempty :=
  hK.toRPoint.nonempty hn Fintype.card_pos

/-- Any finite field has cardinality at least `2` (since `0 ≠ 1`). -/
theorem two_le_card_field (F : Type) [Field F] [Fintype F] : 2 ≤ Fintype.card F := by
  classical
  have hsub : ({(0 : F), (1 : F)} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({(0 : F), (1 : F)} : Finset F).card = 2 :=
    Finset.card_pair zero_ne_one
  calc 2 = ({(0 : F), (1 : F)} : Finset F).card := hcard.symm
    _ ≤ (Finset.univ : Finset F).card := Finset.card_le_card hsub
    _ = Fintype.card F := Finset.card_univ

end KakeyaDefs

/-! ## Section 2: Exact Monomial Counting & Parameter-Counting Interpolation -/

section MonomialCounting

/-- The `Finset` of all `n`-variable monomial exponent vectors `m : Fin n →₀ Nat` of total
degree `≤ d`, constructed recursively by splitting off the `0`-th coordinate. -/
noncomputable def boundedMonomials : (n d : Nat) → Finset (Fin n →₀ Nat)
  | 0, _ => {0}
  | n + 1, d =>
      (Finset.range (d + 1)).biUnion fun k =>
        (boundedMonomials n (d - k)).image (Finsupp.cons k)

/-- `Finsupp.degree m` equals the sum of all coordinates `∑ i : Fin n, m i`. -/
theorem finsupp_degree_eq_sum {n : Nat} (m : Fin n →₀ Nat) :
    m.degree = ∑ i : Fin n, m i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    simpa [Finsupp.mem_support_iff] using hi

/-- `m.sum (fun _ e => e)` equals `m.degree`. -/
theorem finsupp_sum_eq_degree {n : Nat} (m : Fin n →₀ Nat) :
    (m.sum fun _ e => e) = m.degree := rfl

/-- Exact degree formula for `Finsupp.cons k m`. -/
theorem finsupp_cons_degree {n : Nat} (k : Nat) (m : Fin n →₀ Nat) :
    (Finsupp.cons k m).degree = k + m.degree := by
  rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, Fin.sum_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ]

/-- Membership characterization for `boundedMonomials n d`: `m` belongs to `boundedMonomials n d`
if and only if `m.degree ≤ d`. -/
theorem mem_boundedMonomials :
    ∀ {n d : Nat} {m : Fin n →₀ Nat}, m ∈ boundedMonomials n d ↔ m.degree ≤ d
  | 0, d, m => by
      have hm0 : m = 0 := by
        ext i; exact Fin.elim0 i
      subst hm0
      simp [boundedMonomials]
  | n + 1, d, m => by
      simp only [boundedMonomials, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, m', hm', rfl⟩
        have hm'_deg : m'.degree ≤ d - k := (mem_boundedMonomials).mp hm'
        rw [finsupp_cons_degree]
        omega
      · intro hdeg
        refine ⟨m 0, ?_, Finsupp.tail m, ?_, Finsupp.cons_tail m⟩
        · have hcons : m.degree = m 0 + (Finsupp.tail m).degree := by
            conv_lhs => rw [← Finsupp.cons_tail m]
            exact finsupp_cons_degree (m 0) (Finsupp.tail m)
          omega
        · rw [mem_boundedMonomials]
          have hcons : m.degree = m 0 + (Finsupp.tail m).degree := by
            conv_lhs => rw [← Finsupp.cons_tail m]
            exact finsupp_cons_degree (m 0) (Finsupp.tail m)
          omega

/-- Hockey-stick binomial identity: `∑ j ∈ range (d + 1), C(n + j, n) = C(n + 1 + d, n + 1)`. -/
theorem sum_range_choose_add (n : Nat) :
    ∀ d : Nat, ∑ j ∈ Finset.range (d + 1), Nat.choose (n + j) n = Nat.choose (n + 1 + d) (n + 1)
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ, sum_range_choose_add n d]
      have h1 : n + 1 + (d + 1) = (n + d + 1) + 1 := by omega
      have h2 : n + 1 + d = n + d + 1 := by omega
      have h3 : n + (d + 1) = n + d + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (n + d + 1) n, Nat.add_comm]

/-- Reversed hockey-stick identity summing `C(n + (d - k), n)` over `k ∈ range (d + 1)`. -/
theorem sum_range_choose_sub (n d : Nat) :
    ∑ k ∈ Finset.range (d + 1), Nat.choose (n + (d - k)) n = Nat.choose (n + 1 + d) (n + 1) := by
  have hrev := Finset.sum_range_reflect (fun j => Nat.choose (n + j) n) (d + 1)
  have hterm :
      ∑ k ∈ Finset.range (d + 1), Nat.choose (n + (d + 1 - 1 - k)) n =
        ∑ k ∈ Finset.range (d + 1), Nat.choose (n + (d - k)) n := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_sub_cancel]
  rw [← hterm, hrev, sum_range_choose_add]

/-- **Exact Monomial Count (`card_boundedMonomials`):** the number of `n`-variable monomials of
total degree at most `d` equals `Nat.choose (n + d) n`. -/
theorem card_boundedMonomials :
    ∀ (n d : Nat), (boundedMonomials n d).card = Nat.choose (n + d) n
  | 0, d => by simp [boundedMonomials]
  | n + 1, d => by
      simp only [boundedMonomials]
      have hdisj :
          Set.PairwiseDisjoint (↑(Finset.range (d + 1)) : Set Nat)
            (fun k => (boundedMonomials n (d - k)).image (Finsupp.cons k)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m hm₁ hm₂
        rcases Finset.mem_image.mp hm₁ with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hm₂ with ⟨m₂, _, heq⟩
        have h0 : k₁ = k₂ := by
          have := congrArg (fun f : Fin (n + 1) →₀ Nat => f 0) heq
          simpa only [Finsupp.cons_zero] using this.symm
        exact hne h0
      rw [Finset.card_biUnion hdisj]
      calc ∑ k ∈ Finset.range (d + 1), ((boundedMonomials n (d - k)).image (Finsupp.cons k)).card
          = ∑ k ∈ Finset.range (d + 1), (boundedMonomials n (d - k)).card := by
              refine Finset.sum_congr rfl fun k _ => ?_
              exact Finset.card_image_of_injective _ (Finsupp.cons_right_injective k)
        _ = ∑ k ∈ Finset.range (d + 1), Nat.choose (n + (d - k)) n := by
              refine Finset.sum_congr rfl fun k _ => card_boundedMonomials n (d - k)
        _ = Nat.choose (n + 1 + d) (n + 1) := sum_range_choose_sub n d

/-- Every monomial of total degree `≤ d` has every coordinate `≤ d`, yielding the upper bound
`Nat.choose (n + d) n ≤ (d + 1) ^ n`. -/
theorem choose_add_le_pow (n d : Nat) : Nat.choose (n + d) n ≤ (d + 1) ^ n := by
  rw [← card_boundedMonomials n d]
  let box : Finset (Fin n → Nat) := Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)
  have hbox_card : box.card = (d + 1) ^ n := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hsub : (boundedMonomials n d).image (fun m : Fin n →₀ Nat => (m : Fin n → Nat)) ⊆ box := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hdeg : m.degree ≤ d := (mem_boundedMonomials).mp hm
    have hi : m i ≤ m.degree := by
      rw [finsupp_degree_eq_sum]
      exact Finset.single_le_sum (f := fun j : Fin n => m j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hinj : Function.Injective (fun m : Fin n →₀ Nat => (m : Fin n → Nat)) :=
    DFunLike.coe_injective
  calc (boundedMonomials n d).card
      = ((boundedMonomials n d).image (fun m : Fin n →₀ Nat => (m : Fin n → Nat))).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ box.card := Finset.card_le_card hsub
    _ = (d + 1) ^ n := hbox_card

/-- Exact factorial-binomial identity: `n! * C(n + d, n) = (d + 1).ascFactorial n`. -/
theorem factorial_mul_choose_eq_ascFactorial (n d : Nat) :
    n.factorial * Nat.choose (n + d) n = (d + 1).ascFactorial n := by
  have h1 : d.factorial * (n.factorial * Nat.choose (n + d) n) = (d + n).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n d)
    rw [Nat.add_sub_cancel_left] at hch
    calc d.factorial * (n.factorial * Nat.choose (n + d) n)
        = Nat.choose (n + d) n * n.factorial * d.factorial := by ring
      _ = (n + d).factorial := hch
      _ = (d + n).factorial := by rw [Nat.add_comm]
  have h2 : d.factorial * (d + 1).ascFactorial n = (d + n).factorial :=
    Nat.factorial_mul_ascFactorial d n
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos d) (h1.trans h2.symm)

/-- Lower bound on the ascending factorial: `a ^ n ≤ a.ascFactorial n`. -/
theorem pow_le_ascFactorial (a : Nat) : ∀ n : Nat, a ^ n ≤ a.ascFactorial n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.pow_succ, Nat.ascFactorial_succ, Nat.mul_comm (a ^ n) a]
      exact Nat.mul_le_mul (Nat.le_add_right a n) (pow_le_ascFactorial a n)

/-- Upper bound on the ascending factorial: `a.ascFactorial n ≤ (a + n) ^ n`. -/
theorem ascFactorial_le_pow_add (a : Nat) : ∀ n : Nat, a.ascFactorial n ≤ (a + n) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.ascFactorial_succ, Nat.pow_succ]
      have h1 : a + n ≤ a + (n + 1) := by omega
      have h2 : a.ascFactorial n ≤ (a + (n + 1)) ^ n :=
        Nat.le_trans (ascFactorial_le_pow_add a n) (Nat.pow_le_pow_left (by omega) n)
      calc (a + n) * a.ascFactorial n
          ≤ (a + (n + 1)) * (a + (n + 1)) ^ n := Nat.mul_le_mul h1 h2
        _ = (a + (n + 1)) ^ n * (a + (n + 1)) := Nat.mul_comm _ _

/-- Coefficient-to-polynomial linear map assembling a degree-`≤ d` polynomial from coefficients
indexed by `boundedMonomials n d`. -/
noncomputable def polyOfBoundedCoeffs (F : Type) [CommSemiring F] (n d : Nat) :
    (boundedMonomials n d → F) →ₗ[F] MvPolynomial (Fin n) F where
  toFun c := ∑ m ∈ (boundedMonomials n d).attach, MvPolynomial.monomial m.1 (c m)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul]

/-- Exact coefficient formula for `polyOfBoundedCoeffs`. -/
theorem polyOfBoundedCoeffs_coeff {F : Type} [CommSemiring F] {n d : Nat}
    (c : boundedMonomials n d → F) (m : Fin n →₀ Nat) :
    (polyOfBoundedCoeffs F n d c).coeff m =
      if hm : m ∈ boundedMonomials n d then c ⟨m, hm⟩ else 0 := by
  classical
  simp only [polyOfBoundedCoeffs, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ boundedMonomials n d
  · simp only [hm, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨m, hm⟩ : {x // x ∈ boundedMonomials n d})]
    · simp
    · intro b _ hne
      have hne' : b.1 ≠ m := fun h => hne (Subtype.ext h)
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_attach _ _) hnot
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b.1 ≠ m := fun h => hm (h ▸ b.2)
    simp [hne]

/-- `polyOfBoundedCoeffs` is injective. -/
theorem polyOfBoundedCoeffs_injective (F : Type) [CommSemiring F] (n d : Nat) :
    Function.Injective (polyOfBoundedCoeffs F n d) := by
  intro c₁ c₂ h
  funext ⟨m, hm⟩
  have hc := congrArg (fun P : MvPolynomial (Fin n) F => P.coeff m) h
  simpa only [polyOfBoundedCoeffs_coeff, hm, ↓reduceDIte] using hc

/-- Every polynomial produced by `polyOfBoundedCoeffs F n d` has total degree at most `d`. -/
theorem polyOfBoundedCoeffs_totalDegree_le {F : Type} [CommSemiring F] {n d : Nat}
    (c : boundedMonomials n d → F) :
    (polyOfBoundedCoeffs F n d c).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hnz : (polyOfBoundedCoeffs F n d c).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [polyOfBoundedCoeffs_coeff] at hnz
  by_cases hmem : m ∈ boundedMonomials n d
  · exact (mem_boundedMonomials).mp hmem
  · simp [hmem] at hnz

/-- **General Parameter-Counting Kernel Theorem (`exists_nonzero_poly_in_ker_of_card_lt`):**
If `T : MvPolynomial (Fin n) F →ₗ[F] (ι → F)` is any `F`-linear map into a finite-dimensional
target with `Fintype.card ι < Nat.choose (n + d) n`, then there exists a nonzero polynomial
`P : MvPolynomial (Fin n) F` of total degree `≤ d` satisfying `T P = 0`. -/
theorem exists_nonzero_poly_in_ker_of_card_lt {F : Type} [Field F] {n d : Nat}
    {ι : Type} [Fintype ι] (T : MvPolynomial (Fin n) F →ₗ[F] (ι → F))
    (hcard : Fintype.card ι < Nat.choose (n + d) n) :
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ P.totalDegree ≤ d ∧ T P = 0 := by
  let L : (boundedMonomials n d → F) →ₗ[F] (ι → F) := T.comp (polyOfBoundedCoeffs F n d)
  have hdom : Module.finrank F (boundedMonomials n d → F) = Nat.choose (n + d) n := by
    rw [Module.finrank_pi, Fintype.card_coe, card_boundedMonomials]
  have hcod : Module.finrank F (ι → F) = Fintype.card ι := Module.finrank_pi F
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank F (LinearMap.range L) ≤ Fintype.card ι := by
    rw [← hcod]
    exact Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank F (LinearMap.ker L) := by omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨polyOfBoundedCoeffs F n d c, ?_, polyOfBoundedCoeffs_totalDegree_le c, ?_⟩
  · intro h0
    have hc0 : c = 0 := polyOfBoundedCoeffs_injective F n d (by simpa using h0)
    exact hc_ne hc0
  · exact LinearMap.mem_ker.mp hc_mem

/-- Point-evaluation linear map `P ↦ (x ↦ P(x))` on a finite subset `K ⊆ F^n`. -/
noncomputable def evalOnFinsetLinear (F : Type) [CommSemiring F] {n : Nat}
    (K : Finset (Fin n → F)) :
    MvPolynomial (Fin n) F →ₗ[F] (K → F) where
  toFun P x := MvPolynomial.eval x.1 P
  map_add' P Q := by funext x; simp [map_add]
  map_smul' r P := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.eval_C]

/-- **Polynomial Interpolation / Vanishing Lemma (`exists_nonzero_poly_vanishing_on`):**
For any finite subset `K ⊆ F^n` with `K.card < Nat.choose (n + d) n`, there exists a nonzero
polynomial `P : MvPolynomial (Fin n) F` of total degree `≤ d` vanishing at every point of `K`. -/
theorem exists_nonzero_poly_vanishing_on {F : Type} [Field F] {n d : Nat}
    (K : Finset (Fin n → F)) (hK : K.card < Nat.choose (n + d) n) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ K, MvPolynomial.eval x P = 0 := by
  have hcard : Fintype.card K < Nat.choose (n + d) n := by
    simpa [Fintype.card_coe] using hK
  obtain ⟨P, hPne, hPdeg, hPker⟩ :=
    exists_nonzero_poly_in_ker_of_card_lt (evalOnFinsetLinear F K) hcard
  refine ⟨P, hPne, hPdeg, fun x hx => ?_⟩
  have := congrFun hPker ⟨x, hx⟩
  simpa [evalOnFinsetLinear] using this

end MonomialCounting

/-! ## Section 3: Affine Line Restriction & Homogeneous Top-Degree Extraction -/

section LineRestriction

/-- Univariate restriction `g(t) = P(a + t • v)` of a multivariate polynomial `P` along the
affine line through `a` in direction `v`. -/
noncomputable def lineRestrict {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a v : Fin n → R) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P

/-- `lineRestrict · a v` as a ring homomorphism `MvPolynomial (Fin n) R →+* Polynomial R`. -/
noncomputable def lineRestrictHom {R : Type} [CommRing R] {n : Nat}
    (a v : Fin n → R) : MvPolynomial (Fin n) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)

/-- Unfolding identity between `lineRestrictHom` and `lineRestrict`. -/
@[simp] theorem lineRestrictHom_apply {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a v : Fin n → R) :
    lineRestrictHom a v P = lineRestrict P a v := rfl

/-- Evaluating `lineRestrict P a v` at `t : R` equals evaluating `P` at `a + t • v`. -/
theorem lineRestrict_eval {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a v : Fin n → R) (t : R) :
    (lineRestrict P a v).eval t = MvPolynomial.eval (a + t • v) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
      simp [lineRestrict]
  | add p q ihp ihq =>
      change (lineRestrictHom a v (p + q)).eval t = MvPolynomial.eval (a + t • v) (p + q)
      rw [map_add, Polynomial.eval_add, map_add]
      exact congrArg₂ (· + ·) ihp ihq
  | mul_X p i ihp =>
      change (lineRestrictHom a v (p * MvPolynomial.X i)).eval t =
        MvPolynomial.eval (a + t • v) (p * MvPolynomial.X i)
      rw [map_mul, Polynomial.eval_mul, map_mul]
      have hX : (lineRestrictHom a v (MvPolynomial.X i)).eval t = (a + t • v) i := by
        simp only [lineRestrictHom, MvPolynomial.eval₂Hom_X', Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hX, MvPolynomial.eval_X]
      exact congrArg (· * (a + t • v) i) ihp

/-- Degree bound for a linear factor power `(C c + C d * X) ^ e`. -/
private theorem natDegree_linear_pow_le {R : Type} [CommRing R] (c d : R) (e : Nat) :
    ((Polynomial.C c + Polynomial.C d * Polynomial.X) ^ e).natDegree ≤ e := by
  have h1 : (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp only [Polynomial.natDegree_C, Nat.zero_le, max_eq_right]
    exact le_trans (Polynomial.natDegree_C_mul_le d Polynomial.X) Polynomial.natDegree_X_le
  calc ((Polynomial.C c + Polynomial.C d * Polynomial.X) ^ e).natDegree
      ≤ e * (Polynomial.C c + Polynomial.C d * Polynomial.X).natDegree :=
          Polynomial.natDegree_pow_le
    _ ≤ e * 1 := Nat.mul_le_mul_left e h1
    _ = e := Nat.mul_one e

/-- Top coefficient of `(C c + C d * X) ^ e` at degree `e` equals `d ^ e`. -/
private theorem coeff_linear_pow_self {R : Type} [CommRing R] (c d : R) :
    ∀ e : Nat, ((Polynomial.C c + Polynomial.C d * Polynomial.X) ^ e).coeff e = d ^ e
  | 0 => by simp
  | e + 1 => by
      rw [pow_succ, mul_add, Polynomial.coeff_add]
      have hdeg : ((Polynomial.C c + Polynomial.C d * Polynomial.X) ^ e).natDegree ≤ e :=
        natDegree_linear_pow_le c d e
      have h1 : (((Polynomial.C c + Polynomial.C d * Polynomial.X) ^ e) *
          Polynomial.C c).coeff (e + 1) = 0 := by
        rw [Polynomial.coeff_mul_C]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg), zero_mul]
      have h2 : (((Polynomial.C c + Polynomial.C d * Polynomial.X) ^ e) *
          (Polynomial.C d * Polynomial.X)).coeff (e + 1) = d ^ e * d := by
        rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          coeff_linear_pow_self c d e]
      rw [h1, h2, zero_add, pow_succ]

/-- Degree bound for a finite product of polynomials bounded by `deg i`. -/
private theorem natDegree_prod_le_sum {R ι : Type} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (deg : ι → Nat) (h : ∀ i ∈ s, (f i).natDegree ≤ deg i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, deg i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_le := h a (Finset.mem_insert_self a s)
      have hs_le := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add ha_le hs_le)

/-- Top coefficient of a finite product of polynomials whose degrees are bounded by `deg i`. -/
private theorem coeff_prod_sum_deg {R ι : Type} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (deg : ι → Nat) (h : ∀ i ∈ s, (f i).natDegree ≤ deg i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, deg i) = ∏ i ∈ s, (f i).coeff (deg i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have ha_le := h a (Finset.mem_insert_self a s)
      have hs_le : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, deg i :=
        natDegree_prod_le_sum s f deg (fun i hi => h i (Finset.mem_insert_of_mem hi))
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ha_le hs_le,
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- Monomial line restriction: `lineRestrict (monomial m c) a v` has degree `≤ m.degree` and
`m.degree`-th coefficient equal to `c * ∏ i, (v i) ^ (m i)`. -/
theorem lineRestrict_monomial_natDegree_le {R : Type} [CommRing R] {n : Nat}
    (m : Fin n →₀ Nat) (c : R) (a v : Fin n → R) :
    (lineRestrict (MvPolynomial.monomial m c) a v).natDegree ≤ m.degree := by
  have hval : lineRestrict (MvPolynomial.monomial m c) a v =
      Polynomial.C c * ∏ i : Fin n,
        (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) ^ (m i) := by
    simp only [lineRestrict, MvPolynomial.eval₂_monomial]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hval]
  have hprod :
      (∏ i : Fin n, (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) ^ (m i)).natDegree ≤
        ∑ i : Fin n, m i :=
    natDegree_prod_le_sum Finset.univ _ (fun i => m i) (fun i _ => natDegree_linear_pow_le _ _ _)
  have hdeg : ∑ i : Fin n, m i = m.degree := (finsupp_degree_eq_sum m).symm
  rw [← hdeg]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) hprod

/-- Exact `k`-th coefficient of `lineRestrict (monomial m c) a v` for `m.degree ≤ k`. -/
theorem lineRestrict_monomial_coeff {R : Type} [CommRing R] {n : Nat}
    (m : Fin n →₀ Nat) (c : R) (a v : Fin n → R) {k : Nat} (hk : m.degree ≤ k) :
    (lineRestrict (MvPolynomial.monomial m c) a v).coeff k =
      if m.degree = k then MvPolynomial.eval v (MvPolynomial.monomial m c) else 0 := by
  by_cases heq : m.degree = k
  · simp only [heq, ↓reduceIte]
    subst heq
    have hval : lineRestrict (MvPolynomial.monomial m c) a v =
        Polynomial.C c * ∏ i : Fin n,
          (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) ^ (m i) := by
      simp only [lineRestrict, MvPolynomial.eval₂_monomial]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hdeg : m.degree = ∑ i : Fin n, m i := finsupp_degree_eq_sum m
    rw [hval, Polynomial.coeff_C_mul, hdeg]
    rw [coeff_prod_sum_deg Finset.univ _ (fun i => m i) (fun i _ => natDegree_linear_pow_le _ _ _)]
    simp only [coeff_linear_pow_self, MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  · simp only [heq, ↓reduceIte]
    have hlt : (lineRestrict (MvPolynomial.monomial m c) a v).natDegree < k :=
      Nat.lt_of_le_of_lt (lineRestrict_monomial_natDegree_le m c a v)
        (Nat.lt_of_le_of_ne hk heq)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

/-- Degree bound for `lineRestrict P a v`: `(lineRestrict P a v).natDegree ≤ P.totalDegree`. -/
theorem lineRestrict_natDegree_le {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (a v : Fin n → R) :
    (lineRestrict P a v).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  change (lineRestrictHom a v (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m))).natDegree ≤
    P.totalDegree
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm_le : m.degree ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm
  exact le_trans (lineRestrict_monomial_natDegree_le m (P.coeff m) a v) hm_le

/-- **Top-Degree Homogeneous Component Extraction (`lineRestrict_coeff_eq_eval_homogeneousComponent`):**
For any polynomial `P` of total degree `≤ k`, the `t^k` coefficient of `lineRestrict P a v` equals
the evaluation at `v` of the degree-`k` homogeneous component `MvPolynomial.homogeneousComponent k P`. -/
theorem lineRestrict_coeff_eq_eval_homogeneousComponent {R : Type} [CommRing R] {n k : Nat}
    (P : MvPolynomial (Fin n) R) (hk : P.totalDegree ≤ k) (a v : Fin n → R) :
    (lineRestrict P a v).coeff k = MvPolynomial.eval v (MvPolynomial.homogeneousComponent k P) := by
  conv_lhs => rw [P.as_sum]
  change (lineRestrictHom a v (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m))).coeff k = _
  rw [map_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m.degree ≤ k := le_trans
    (by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm)
    hk
  exact lineRestrict_monomial_coeff m (P.coeff m) a v hm_le

/-- For any nonzero multivariate polynomial `P`, its top-degree homogeneous component
`MvPolynomial.homogeneousComponent P.totalDegree P` is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero {R : Type} [CommRing R] {n : Nat}
    {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) :
    MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image P.support (fun s => s.degree) hne
  have hm_deg : m.degree = P.totalDegree := by
    apply le_antisymm
    · rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm_mem
    · rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s hs => hm_max s hs
  intro h0
  have hc : (MvPolynomial.homogeneousComponent P.totalDegree P).coeff m = 0 := by
    simp [h0]
  rw [MvPolynomial.coeff_homogeneousComponent] at hc
  simp only [hm_deg, ↓reduceIte] at hc
  exact (MvPolynomial.mem_support_iff.mp hm_mem) hc

/-- Every homogeneous polynomial of positive degree `k ≥ 1` vanishes at the origin `0 : Fin n → R`. -/
theorem eval_zero_of_isHomogeneous_pos {R : Type} [CommRing R] {n k : Nat}
    {P : MvPolynomial (Fin n) R} (hP : P.IsHomogeneous k) (hk : 0 < k) :
    MvPolynomial.eval (0 : Fin n → R) P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_deg : m.degree = k := by
    rw [Finsupp.degree_apply]
    exact (hP.degree_eq_sum_deg_support hm).symm
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hm_deg
    omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
  have hmi : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  rw [MvPolynomial.eval_monomial]
  have hprod : (m.prod fun j e => ((0 : Fin n → R) j) ^ e) = 0 := by
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero hi ?_
    simp only [Pi.zero_apply]
    exact zero_pow (Nat.ne_of_gt hmi)
  rw [hprod, mul_zero]

end LineRestriction

/-! ## Section 4: Dvir's 2009 Main Theorem & `r`-Point Kakeya Lower Bound -/

section DvirTheorem

/-- **Hitting-Set Obstruction for `r`-Point Kakeya Sets (`rPointKakeya_no_nonzero_low_deg_vanishing`):**
Over any finite field `F` in dimension `n ≥ 1`, if `K ⊆ F^n` is an `r`-point Kakeya set with
`1 ≤ r ≤ Fintype.card F`, then no nonzero polynomial `P : MvPolynomial (Fin n) F` of total
degree `< r` can vanish identically on `K`. -/
theorem rPointKakeya_no_nonzero_low_deg_vanishing {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K)
    {P : MvPolynomial (Fin n) F} (hPne : P ≠ 0) (hPdeg : P.totalDegree < r)
    (hPvan : ∀ x ∈ K, MvPolynomial.eval x P = 0) : False := by
  let k := P.totalDegree
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    have hPconst : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hk_eq
    obtain ⟨x, hx⟩ := hK.nonempty hn hr1
    have hv := hPvan x hx
    rw [hPconst, MvPolynomial.eval_C] at hv
    rw [hPconst, hv, map_zero] at hPne
    exact hPne rfl
  let Pk : MvPolynomial (Fin n) F := MvPolynomial.homogeneousComponent k P
  have hPk_ne : Pk ≠ 0 := homogeneousComponent_totalDegree_ne_zero hPne
  have hPk_hom : Pk.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k P
  have hPk_deg : Pk.totalDegree ≤ k := hPk_hom.totalDegree_le
  have hPk_van : ∀ v : Fin n → F, MvPolynomial.eval v Pk = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      exact eval_zero_of_isHomogeneous_pos hPk_hom hk_pos
    · obtain ⟨a, T, hTcard, hT⟩ := hK v hv
      let g : Polynomial F := lineRestrict P a v
      have hg_deg : g.natDegree ≤ k := lineRestrict_natDegree_le P a v
      have hg_zero : g = 0 := by
        by_contra hg_ne
        have hroot_le := card_filter_poly_eval_zero_le g hg_ne T
        have hfilt : T.filter (fun t => g.eval t = 0) = T := by
          rw [Finset.filter_eq_self]
          intro t ht
          dsimp only [g]
          rw [lineRestrict_eval]
          exact hPvan (a + t • v) (hT t ht)
        rw [hfilt] at hroot_le
        omega
      have hcoeff : g.coeff k = MvPolynomial.eval v Pk :=
        lineRestrict_coeff_eq_eval_homogeneousComponent P le_rfl a v
      rw [hg_zero, Polynomial.coeff_zero] at hcoeff
      exact hcoeff.symm
  have hk_lt_q : k < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_lt_of_le hPdeg hrq
  obtain ⟨v, _, hv_ne⟩ :=
    schwartz_zippel_nonzero_point_exists hPk_ne hPk_deg hk_lt_q
  exact hv_ne (hPk_van v)

/-- **Kakeya Hitting-Set Obstruction (`kakeya_no_nonzero_low_deg_vanishing`):**
No nonzero polynomial `P : MvPolynomial (Fin n) F` of total degree `< Fintype.card F` can vanish
on a Kakeya set `K ⊆ F^n` (`0 < n`). -/
theorem kakeya_no_nonzero_low_deg_vanishing {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K)
    {P : MvPolynomial (Fin n) F} (hPne : P ≠ 0) (hPdeg : P.totalDegree < Fintype.card F)
    (hPvan : ∀ x ∈ K, MvPolynomial.eval x P = 0) : False :=
  rPointKakeya_no_nonzero_low_deg_vanishing hn Fintype.card_pos le_rfl hK.toRPoint
    hPne hPdeg hPvan

/-- **Generalized `r`-Point Kakeya Lower Bound (`dvir09_r_point_kakeya_lower_bound`):**
Every `r`-point Kakeya set `K ⊆ F^n` (`0 < n`, `1 ≤ r ≤ Fintype.card F`) satisfies
`Nat.choose (n + r - 1) n ≤ K.card`. -/
theorem dvir09_r_point_kakeya_lower_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K) :
    Nat.choose (n + r - 1) n ≤ K.card := by
  by_contra hlt
  have hKlt : K.card < Nat.choose (n + (r - 1)) n := by
    have hadd : n + (r - 1) = n + r - 1 := by omega
    rw [hadd]
    exact Nat.lt_of_not_ge hlt
  obtain ⟨P, hPne, hPdeg, hPvan⟩ := exists_nonzero_poly_vanishing_on K hKlt
  have hPdeg' : P.totalDegree < r := by omega
  exact rPointKakeya_no_nonzero_low_deg_vanishing hn hr1 hrq hK hPne hPdeg' hPvan

/-- **Dvir's 2009 Finite-Field Kakeya Lower Bound (`dvir09_kakeya_lower_bound`):**
Every Kakeya set `K ⊆ F^n` over a finite field `F` of size `q = Fintype.card F` in dimension
`n ≥ 1` satisfies `Nat.choose (n + q - 1) n ≤ K.card`. -/
theorem dvir09_kakeya_lower_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    Nat.choose (n + Fintype.card F - 1) n ≤ K.card :=
  dvir09_r_point_kakeya_lower_bound hn Fintype.card_pos le_rfl hK.toRPoint

/-- **Factorial Form of Dvir's 2009 Lower Bound (`dvir09_kakeya_factorial_bound`):**
For every finite field `F` and every dimension `n ≥ 1`, any Kakeya set `K ⊆ F^n` satisfies
`(Fintype.card F) ^ n ≤ n.factorial * K.card`. -/
theorem dvir09_kakeya_factorial_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    (Fintype.card F) ^ n ≤ n.factorial * K.card := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hchoose := dvir09_kakeya_lower_bound hn hK
  have hsub : n + (Fintype.card F - 1) = n + Fintype.card F - 1 := by omega
  have hqeq : Fintype.card F - 1 + 1 = Fintype.card F := by omega
  calc (Fintype.card F) ^ n
      ≤ (Fintype.card F).ascFactorial n := pow_le_ascFactorial (Fintype.card F) n
    _ = (Fintype.card F - 1 + 1).ascFactorial n := by rw [hqeq]
    _ = n.factorial * Nat.choose (n + (Fintype.card F - 1)) n :=
          (factorial_mul_choose_eq_ascFactorial n (Fintype.card F - 1)).symm
    _ = n.factorial * Nat.choose (n + Fintype.card F - 1) n := by rw [hsub]
    _ ≤ n.factorial * K.card := Nat.mul_le_mul_left _ hchoose

/-- **Rational Form of Dvir's 2009 Lower Bound (`dvir09_kakeya_rat_bound`):**
`((Fintype.card F : ℚ) ^ n) / (n.factorial : ℚ) ≤ (K.card : ℚ)`. -/
theorem dvir09_kakeya_rat_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : Nat} (hn : 0 < n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    ((Fintype.card F : ℚ) ^ n) / (n.factorial : ℚ) ≤ (K.card : ℚ) := by
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac_pos]
  have hnat := dvir09_kakeya_factorial_bound hn hK
  have hq : ((Fintype.card F : ℚ) ^ n) ≤ (n.factorial : ℚ) * (K.card : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- **Factorial Form for `r`-Point Kakeya Sets (`dvir09_r_point_kakeya_factorial_bound`):**
`r ^ n ≤ n.factorial * K.card` for every `r`-point Kakeya set (`0 < n`, `1 ≤ r ≤ Fintype.card F`). -/
theorem dvir09_r_point_kakeya_factorial_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K) :
    r ^ n ≤ n.factorial * K.card := by
  have hchoose := dvir09_r_point_kakeya_lower_bound hn hr1 hrq hK
  have hsub : n + (r - 1) = n + r - 1 := by omega
  have hreq : r - 1 + 1 = r := by omega
  calc r ^ n
      ≤ r.ascFactorial n := pow_le_ascFactorial r n
    _ = (r - 1 + 1).ascFactorial n := by rw [hreq]
    _ = n.factorial * Nat.choose (n + (r - 1)) n :=
          (factorial_mul_choose_eq_ascFactorial n (r - 1)).symm
    _ = n.factorial * Nat.choose (n + r - 1) n := by rw [hsub]
    _ ≤ n.factorial * K.card := Nat.mul_le_mul_left _ hchoose

end DvirTheorem

end PNP.Dvir09FiniteFieldKakeyaCore
