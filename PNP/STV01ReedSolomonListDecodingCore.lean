/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Sudan (1997) Reed–Solomon List Decoding, Johnson Bound, and Hensel Root Recovery

This module formalizes the univariate algebraic list-decoding core used in
Madhu Sudan, Luca Trevisan, and Salil Vadhan, *Pseudorandom Generators without the XOR Lemma*
(Journal of Computer and System Sciences 62(2):236–266, 2001; preliminary STOC 1999),
Section 3, building on Sudan's (1997) bivariate polynomial interpolation algorithm.

## Main results

1. **Reed–Solomon evaluation codes and distance (`Section 1`):**
   - Defines agreement sets `rsAgreeSet` and agreement counts `rsAgreeCount` for univariate
     polynomials `p : F[X]` of degree `≤ d` over a finite field `F` on any evaluation set
     `S : Finset F`.
   - Proves `rs_distinct_agree_le`: any two distinct polynomials of degree `≤ d` agree on at most
     `d` points of `S`.
2. **`(1, d)`-weighted bivariate polynomials and interpolation (`Section 2`):**
   - Represents bivariate polynomials as `Q : Polynomial F[X]` (`Polynomial (Polynomial F)`), defines the
     `(1, d)`-weighted exponent set `weightedExps d D`, and proves the exact monomial-count lower
     bound `(D + 1) * (D + 2) ≤ 2 * d * (weightedExps d D).card` (`two_mul_d_mul_card_weightedExps_ge`).
   - Proves the **Interpolation Existence Lemma** (`sudan_interpolation_exists`) via
     finite-dimensional rank-nullity on `interpEvalMap`: whenever `S.card < (weightedExps d D).card`,
     there exists a nonzero `Q : Polynomial F[X]` of `(1, d)`-weighted degree `≤ D` vanishing at
     `(α, r α)` for every `α ∈ S`.
3. **Bivariate root-divisibility and Sudan's list-size bound (`Section 3`):**
   - Proves `sudan_root_divisibility`: if `Q` has `(1, d)`-weighted degree `≤ D`, vanishes at all
     `(α, r α)` for `α ∈ S`, and `p : F[X]` has `p.natDegree ≤ d` with `D < rsAgreeCount S r p`,
     then `Q.eval p = 0` and `(Polynomial.X - Polynomial.C p) ∣ Q` in `Polynomial F[X]`.
   - Deduces **Sudan's list-size bound** (`sudan_list_size_bound` and
     `sudan_list_size_sqrt_bound`): for any agreement threshold `t` satisfying `2 * d * S.card < t ^ 2`,
     every list of degree-`≤ d` polynomials agreeing with `r` on at least `t` points of `S` has
     cardinality at most `Nat.sqrt (2 * d * S.card) / d` (hence `d * L.card ^ 2 ≤ 2 * S.card`).
4. **Johnson combinatorial list-decoding bound (`Section 4`):**
   - Proves `johnson_list_size_bound` via exact-size truncation and Cauchy–Schwarz double counting:
     for any list `L` of degree-`≤ d` polynomials agreeing with `r` on at least `t` points of `S`,
     `L.card * t ^ 2 + S.card * d ≤ L.card * (d * S.card) + S.card * t`, yielding
     `L.card * (t ^ 2 - d * S.card) ≤ S.card * (t - d)` whenever `d * S.card < t ^ 2`.
5. **Straight-line Gauss–Jordan kernel solver and Hensel root recovery (`Section 5`):**
   - Implements a branchless, loop-bounded Gauss–Jordan elimination solver `gaussJordanKernel`
     returning a provably nonzero kernel vector for any wide matrix (`R < C`) over a field `F`,
     giving an explicit constructive interpolation polynomial `sudanInterpPoly`.
   - Proves `iterDerivY_exists_simple_root` and `henselEvalZero_eq_eval_zero`: given any nonzero
     `Q` with `Q.eval g = 0`, `g.natDegree ≤ d`, and `g.eval s = a` at a point `s` where the
     minimal non-vanishing `Y`-derivative `(∂^e Q / ∂Y^e)(s, a) ≠ 0`, `d` straight-line Hensel
     steps recover `g.eval 0` uniquely with zero bivariate factorization.
-/

set_option autoImplicit false

namespace PNP.STV01ReedSolomonListDecodingCore

open Polynomial Finset

/-! ## Section 1: Reed–Solomon Evaluation Codes and Pairwise Agreement -/

section ReedSolomonDistance

variable {F : Type*} [Field F] [DecidableEq F]

/-- The subset of evaluation points `α ∈ S` where `p : F[X]` agrees with received word `r`. -/
noncomputable def rsAgreeSet (S : Finset F) (r : F → F) (p : F[X]) : Finset F :=
  S.filter fun α => p.eval α = r α

/-- Number of evaluation points `α ∈ S` where `p : F[X]` agrees with received word `r`. -/
noncomputable def rsAgreeCount (S : Finset F) (r : F → F) (p : F[X]) : ℕ :=
  (rsAgreeSet S r p).card

/-- Membership characterization for `rsAgreeSet`. -/
@[simp] theorem mem_rsAgreeSet {S : Finset F} {r : F → F} {p : F[X]} {α : F} :
    α ∈ rsAgreeSet S r p ↔ α ∈ S ∧ p.eval α = r α := by
  simp [rsAgreeSet]

/-- Any nonzero univariate polynomial `p : F[X]` has at most `p.natDegree` roots in any `Finset F`. -/
theorem card_filter_eval_eq_zero_le (S : Finset F) {p : F[X]} (hp : p ≠ 0) :
    (S.filter fun α => p.eval α = 0).card ≤ p.natDegree := by
  have hsub : (S.filter fun α => p.eval α = 0) ⊆ p.roots.toFinset := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hα.2
  calc (S.filter fun α => p.eval α = 0).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- Distinct univariate polynomials of degree `≤ d` agree on at most `d` points of `S`. -/
theorem rs_distinct_agree_le (S : Finset F) {d : ℕ} {p₁ p₂ : F[X]}
    (h₁ : p₁.natDegree ≤ d) (h₂ : p₂.natDegree ≤ d) (hne : p₁ ≠ p₂) :
    (S.filter fun α => p₁.eval α = p₂.eval α).card ≤ d := by
  have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p₁ - p₂).natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le p₁ p₂) (max_le h₁ h₂)
  have hfilt : (S.filter fun α => p₁.eval α = p₂.eval α) =
      (S.filter fun α => (p₁ - p₂).eval α = 0) := by
    ext α
    simp [Polynomial.eval_sub, sub_eq_zero]
  rw [hfilt]
  exact le_trans (card_filter_eval_eq_zero_le S hsub_ne) hdeg

/-- Pairwise intersection bound for Reed–Solomon agreement sets of distinct polynomials. -/
theorem card_inter_rsAgreeSet_le (S : Finset F) (r : F → F) {d : ℕ} {p₁ p₂ : F[X]}
    (h₁ : p₁.natDegree ≤ d) (h₂ : p₂.natDegree ≤ d) (hne : p₁ ≠ p₂) :
    (rsAgreeSet S r p₁ ∩ rsAgreeSet S r p₂).card ≤ d := by
  have hsub : rsAgreeSet S r p₁ ∩ rsAgreeSet S r p₂ ⊆
      S.filter fun α => p₁.eval α = p₂.eval α := by
    intro α hα
    simp only [Finset.mem_inter, mem_rsAgreeSet, Finset.mem_filter] at hα ⊢
    exact ⟨hα.1.1, hα.1.2.trans hα.2.2.symm⟩
  exact le_trans (Finset.card_le_card hsub) (rs_distinct_agree_le S h₁ h₂ hne)

end ReedSolomonDistance

/-! ## Section 2: `(1, d)`-Weighted Bivariate Polynomials and Sudan Interpolation -/

section WeightedBivariate

/-- The finite set of `(1, d)`-weighted bivariate exponent pairs `(i, j)` with `i + d * j ≤ D`. -/
def weightedExps (d D : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))).filter fun ij => ij.1 + d * ij.2 ≤ D

/-- Membership characterization for `weightedExps d D` when `1 ≤ d`. -/
theorem mem_weightedExps {d D i j : ℕ} (hd : 1 ≤ d) :
    (i, j) ∈ weightedExps d D ↔ i + d * j ≤ D := by
  simp only [weightedExps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨by omega, ?_⟩, h⟩
    have hj : j ≤ d * j := Nat.le_mul_of_pos_left j (by omega)
    omega

/-- Exact fiber-sum identity for `(weightedExps d D).card` over `j ∈ {0, ..., D / d}`. -/
theorem card_weightedExps_eq_sum {d D : ℕ} (hd : 1 ≤ d) :
    (weightedExps d D).card = ∑ j ∈ Finset.range (D / d + 1), (D - d * j + 1) := by
  have hpart : weightedExps d D =
      (Finset.range (D / d + 1)).biUnion fun j =>
        (Finset.range (D - d * j + 1)).map
          ⟨fun i => (i, j), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [mem_weightedExps hd, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    constructor
    · intro h
      have hj : j ≤ D / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
      exact ⟨j, by omega, i, by omega, rfl⟩
    · rintro ⟨j', hj', i', hi', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hdj : d * j' ≤ D := by
        have h1 : j' ≤ D / d := by omega
        calc d * j' ≤ d * (D / d) := Nat.mul_le_mul_left d h1
          _ ≤ D := Nat.mul_div_le D d
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.card_map, Finset.card_range]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁
    obtain ⟨_, _, h2⟩ := hx₂
    exact hne (Prod.mk.inj h2).2.symm

/-- Exact twice-sum identity for `∑_{j=0}^ℓ (D - d * j + 1)`. -/
private theorem two_mul_sum_weighted_fibers (d D ℓ : ℕ) (hℓ : d * ℓ ≤ D) :
    2 * (∑ j ∈ Finset.range (ℓ + 1), (D - d * j + 1)) = (ℓ + 1) * (2 * D + 2 - d * ℓ) := by
  induction ℓ with
  | zero =>
      simp
      ring
  | succ k ih =>
      have hk : d * k ≤ D := by
        have : d * k ≤ d * (k + 1) := Nat.mul_le_mul_left d (Nat.le_succ k)
        omega
      rw [Finset.sum_range_succ, Nat.mul_add, ih hk]
      have h1 : d * k ≤ 2 * D + 2 := by omega
      have h2 : d * (k + 1) ≤ 2 * D + 2 := by omega
      zify [hℓ, hk, h1, h2]
      ring

/-- Monomial-count lower bound: for `1 ≤ d`, `(D + 1) * (D + 2) ≤ 2 * d * (weightedExps d D).card`. -/
theorem two_mul_d_mul_card_weightedExps_ge {d D : ℕ} (hd : 1 ≤ d) :
    (D + 1) * (D + 2) ≤ 2 * d * (weightedExps d D).card := by
  rw [card_weightedExps_eq_sum hd]
  set ℓ := D / d
  have hle : d * ℓ ≤ D := Nat.mul_div_le D d
  have hgt : D < d * (ℓ + 1) := by
    have hdiv := Nat.lt_div_mul_add (a := D) (b := d) (by omega)
    have hℓ_eq : ℓ = D / d := rfl
    nlinarith
  have hsum := two_mul_sum_weighted_fibers d D ℓ hle
  have hrew : 2 * d * ∑ j ∈ Finset.range (ℓ + 1), (D - d * j + 1) =
      d * (2 * ∑ j ∈ Finset.range (ℓ + 1), (D - d * j + 1)) := by ring
  rw [hrew, hsum]
  have hf1 : D + 1 ≤ d * (ℓ + 1) := by omega
  have hf2 : D + 2 ≤ 2 * D + 2 - d * ℓ := by omega
  calc (D + 1) * (D + 2)
      ≤ (d * (ℓ + 1)) * (2 * D + 2 - d * ℓ) := Nat.mul_le_mul hf1 hf2
    _ = d * ((ℓ + 1) * (2 * D + 2 - d * ℓ)) := by ring

/-- Whenever `2 * d * n < (D + 1) * (D + 2)` (with `1 ≤ d`), the `(1, d)`-weighted monomial space
has strictly more than `n` monomials. -/
theorem card_weightedExps_gt_of_lt {d D n : ℕ} (hd : 1 ≤ d)
    (hlt : 2 * d * n < (D + 1) * (D + 2)) :
    n < (weightedExps d D).card := by
  have hge := two_mul_d_mul_card_weightedExps_ge (D := D) hd
  have hmul : 2 * d * n < 2 * d * (weightedExps d D).card := lt_of_lt_of_le hlt hge
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Setting `D = Nat.sqrt (2 * d * n)` always yields strictly more than `n` monomials. -/
theorem card_weightedExps_sqrt_gt {d n : ℕ} (hd : 1 ≤ d) :
    n < (weightedExps d (Nat.sqrt (2 * d * n))).card := by
  apply card_weightedExps_gt_of_lt hd
  have hsq : 2 * d * n < (Nat.sqrt (2 * d * n) + 1) * (Nat.sqrt (2 * d * n) + 1) :=
    Nat.lt_succ_sqrt (2 * d * n)
  have hle : (Nat.sqrt (2 * d * n) + 1) * (Nat.sqrt (2 * d * n) + 1) ≤
      (Nat.sqrt (2 * d * n) + 1) * (Nat.sqrt (2 * d * n) + 2) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact lt_of_lt_of_le hsq hle

/-- Upper bound on `(weightedExps d D).card` for sizing matrices and circuits. -/
theorem card_weightedExps_le (d D : ℕ) : (weightedExps d D).card ≤ (D + 1) * (D + 1) := by
  calc (weightedExps d D).card
      ≤ ((Finset.range (D + 1)) ×ˢ (Finset.range (D + 1))).card := Finset.card_filter_le _ _
    _ = (D + 1) * (D + 1) := by simp

variable {F : Type*} [Field F]

/-- Predicate asserting that `Q : Polynomial F[X]` has `(1, d)`-weighted degree at most `D`. -/
def HasWeightedDeg (Q : Polynomial F[X]) (d D : ℕ) : Prop :=
  ∀ j i : ℕ, (Q.coeff j).coeff i ≠ 0 → i + d * j ≤ D

/-- Evaluate a bivariate polynomial `Q : Polynomial F[X]` at `(x, y) ∈ F × F`. -/
noncomputable def bivariateEval (Q : Polynomial F[X]) (x y : F) : F :=
  (Q.map (Polynomial.evalRingHom x)).eval y

/-- `bivariateEval` is additive in `Q`. -/
@[simp] theorem bivariateEval_add (Q₁ Q₂ : Polynomial F[X]) (x y : F) :
    bivariateEval (Q₁ + Q₂) x y = bivariateEval Q₁ x y + bivariateEval Q₂ x y := by
  simp [bivariateEval, Polynomial.map_add, Polynomial.eval_add]

/-- `bivariateEval` maps `0` to `0`. -/
@[simp] theorem bivariateEval_zero (x y : F) :
    bivariateEval (0 : Polynomial F[X]) x y = 0 := by
  simp [bivariateEval]

/-- `bivariateEval` on a single bivariate monomial `c · X^i · Y^j`. -/
@[simp] theorem bivariateEval_monomial (j i : ℕ) (c x y : F) :
    bivariateEval (Polynomial.monomial j (Polynomial.monomial i c)) x y =
      c * x ^ i * y ^ j := by
  simp [bivariateEval, Polynomial.map_monomial, Polynomial.eval_monomial]

/-- `bivariateEval` distributes over finite sums. -/
theorem bivariateEval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial F[X]) (x y : F) :
    bivariateEval (∑ k ∈ s, f k) x y = ∑ k ∈ s, bivariateEval (f k) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bivariateEval_add, ih]

/-- Substituting `Y = p(X)` and then evaluating at `α` agrees with `bivariateEval Q α (p.eval α)`. -/
theorem eval_eval_eq_bivariateEval (Q : Polynomial F[X]) (p : F[X]) (α : F) :
    (Q.eval p).eval α = bivariateEval Q α (p.eval α) := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
      rw [Polynomial.eval_add, Polynomial.eval_add, bivariateEval_add, ih₁, ih₂]
  | monomial j q =>
      simp only [Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_pow,
        bivariateEval, Polynomial.map_monomial, Polynomial.coe_evalRingHom]

/-- If `Q` has `(1, d)`-weighted degree `≤ D` and `p` has degree `≤ d`, then `Q.eval p` has
univariate degree `≤ D`. -/
theorem natDegree_eval_le_of_hasWeightedDeg {Q : Polynomial F[X]} {d D : ℕ}
    (hQ : HasWeightedDeg Q d D) {p : F[X]} (hp : p.natDegree ≤ d) :
    (Q.eval p).natDegree ≤ D := by
  rw [Polynomial.eval_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hcj_ne : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hcj_deg : (Q.coeff j).natDegree + d * j ≤ D := by
    have hlead : (Q.coeff j).coeff (Q.coeff j).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hcj_ne
    exact hQ j (Q.coeff j).natDegree hlead
  have hpj_deg : (p ^ j).natDegree ≤ d * j := by
    calc (p ^ j).natDegree ≤ j * p.natDegree := Polynomial.natDegree_pow_le
      _ ≤ j * d := Nat.mul_le_mul_left j hp
      _ = d * j := Nat.mul_comm j d
  calc (Q.coeff j * p ^ j).natDegree
      ≤ (Q.coeff j).natDegree + (p ^ j).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (Q.coeff j).natDegree + d * j := Nat.add_le_add_left hpj_deg _
    _ ≤ D := hcj_deg

/-- If `Q` has `(1, d)`-weighted degree `≤ D` and `1 ≤ d`, then `Q.natDegree ≤ D / d`. -/
theorem natDegree_le_div_of_hasWeightedDeg {Q : Polynomial F[X]} {d D : ℕ}
    (hQ : HasWeightedDeg Q d D) (hd : 1 ≤ d) :
    Q.natDegree ≤ D / d := by
  by_cases h0 : Q = 0
  · subst h0; simp
  · have hlead : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
    have hlead2 : (Q.coeff Q.natDegree).coeff (Q.coeff Q.natDegree).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hlead
    have hle := hQ Q.natDegree (Q.coeff Q.natDegree).natDegree hlead2
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)

/-- Build a bivariate polynomial `Q : Polynomial F[X]` from a coefficient vector supported on
`weightedExps d D`. -/
noncomputable def polyOfWeightedCoeffs (d D : ℕ) (c : weightedExps d D → F) : Polynomial F[X] :=
  ∑ ij : weightedExps d D, Polynomial.monomial ij.val.2 (Polynomial.monomial ij.val.1 (c ij))

/-- Coefficient extraction for `polyOfWeightedCoeffs`. -/
theorem coeff_coeff_polyOfWeightedCoeffs (d D : ℕ) (c : weightedExps d D → F) (j i : ℕ) :
    ((polyOfWeightedCoeffs d D c).coeff j).coeff i =
      if h : (i, j) ∈ weightedExps d D then c ⟨(i, j), h⟩ else 0 := by
  classical
  dsimp only [polyOfWeightedCoeffs]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  by_cases h : (i, j) ∈ weightedExps d D
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨(i, j), h⟩]
    · simp
    · intro k _ hne
      by_cases hj : k.val.2 = j
      · have hi : k.val.1 ≠ i := by
          intro hi
          apply hne
          ext
          · exact hi
          · exact hj
        simp [Polynomial.coeff_monomial, hj, hi]
      · simp [Polynomial.coeff_monomial, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hj : k.val.2 = j
    · have hi : k.val.1 ≠ i := by
        intro hi
        apply h
        have : k.val = (i, j) := Prod.ext hi hj
        rw [← this]
        exact k.property
      simp [Polynomial.coeff_monomial, hj, hi]
    · simp [Polynomial.coeff_monomial, hj]

/-- `polyOfWeightedCoeffs` always has `(1, d)`-weighted degree at most `D`. -/
theorem hasWeightedDeg_polyOfWeightedCoeffs (d D : ℕ) (c : weightedExps d D → F) :
    HasWeightedDeg (polyOfWeightedCoeffs d D c) d D := by
  intro j i hne
  rw [coeff_coeff_polyOfWeightedCoeffs] at hne
  split_ifs at hne with h
  · simp only [weightedExps, Finset.mem_filter] at h
    exact h.2
  · exact absurd rfl hne

/-- `polyOfWeightedCoeffs` is nonzero whenever its coefficient vector `c` is nonzero. -/
theorem polyOfWeightedCoeffs_ne_zero {d D : ℕ} {c : weightedExps d D → F} (hc : c ≠ 0) :
    polyOfWeightedCoeffs d D c ≠ 0 := by
  intro h0
  apply hc
  funext k
  have hk := congrArg (fun Q : Polynomial F[X] => (Q.coeff k.val.2).coeff k.val.1) h0
  rw [coeff_coeff_polyOfWeightedCoeffs] at hk
  simp only [k.property, ↓reduceDIte, Polynomial.coeff_zero] at hk
  exact hk

/-- `bivariateEval` of `polyOfWeightedCoeffs` equals the weighted monomial linear combination. -/
theorem bivariateEval_polyOfWeightedCoeffs (d D : ℕ) (c : weightedExps d D → F) (x y : F) :
    bivariateEval (polyOfWeightedCoeffs d D c) x y =
      ∑ ij : weightedExps d D, c ij * x ^ ij.val.1 * y ^ ij.val.2 := by
  dsimp only [polyOfWeightedCoeffs]
  rw [bivariateEval_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  exact bivariateEval_monomial ij.val.2 ij.val.1 (c ij) x y

/-- The `F`-linear evaluation map sending `(1, d)`-weighted bivariate coefficient vectors to
their values at `(α, r α)` for `α ∈ S`. -/
noncomputable def interpEvalMap (S : Finset F) (r : F → F) (d D : ℕ) :
    (weightedExps d D → F) →ₗ[F] (S → F) where
  toFun c α := ∑ ij : weightedExps d D, c ij * α.val ^ ij.val.1 * (r α.val) ^ ij.val.2
  map_add' c₁ c₂ := by
    funext α
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => by ring
  map_smul' a c := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => by ring

/-- **Sudan (1997) Interpolation Existence Lemma (`sudan_interpolation_exists`):**
Whenever `S.card < (weightedExps d D).card`, finite-dimensional rank-nullity guarantees a
nonzero bivariate polynomial `Q : Polynomial F[X]` of `(1, d)`-weighted degree `≤ D` vanishing at
every `(α, r α)` for `α ∈ S`. -/
theorem sudan_interpolation_exists (S : Finset F) (r : F → F) {d D : ℕ}
    (hlt : S.card < (weightedExps d D).card) :
    ∃ Q : Polynomial F[X], Q ≠ 0 ∧ HasWeightedDeg Q d D ∧
      ∀ α ∈ S, bivariateEval Q α (r α) = 0 := by
  let L := interpEvalMap S r d D
  have hfin_dom : Module.finrank F (weightedExps d D → F) = (weightedExps d D).card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hfin_cod : Module.finrank F (S → F) = S.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank F (LinearMap.range L) ≤ S.card := by
    rw [← hfin_cod]
    exact Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank F (LinearMap.ker L) := by omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨polyOfWeightedCoeffs d D c, polyOfWeightedCoeffs_ne_zero hc_ne,
    hasWeightedDeg_polyOfWeightedCoeffs d D c, ?_⟩
  intro α hα
  rw [bivariateEval_polyOfWeightedCoeffs]
  have hker_eq : L c = 0 := LinearMap.mem_ker.mp hc_mem
  have hα_eq := congrFun hker_eq ⟨α, hα⟩
  simpa [L, interpEvalMap] using hα_eq

end WeightedBivariate

/-! ## Section 3: Bivariate Root-Divisibility and Sudan's List-Size Bound -/

section SudanListDecoding

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Bivariate Root-Divisibility Lemma (`sudan_root_divisibility`):**
If `Q : Polynomial F[X]` has `(1, d)`-weighted degree `≤ D` and vanishes at `(α, r α)` for all `α ∈ S`,
and `p : F[X]` has `p.natDegree ≤ d` with strictly more than `D` agreements with `r` on `S`,
then `Q.eval p = 0` and `(Y - p(X)) ∣ Q(X, Y)` in `Polynomial F[X]`. -/
theorem sudan_root_divisibility {S : Finset F} {r : F → F} {d D : ℕ} {Q : Polynomial F[X]}
    (hQdeg : HasWeightedDeg Q d D)
    (hQvan : ∀ α ∈ S, bivariateEval Q α (r α) = 0)
    {p : F[X]} (hpdeg : p.natDegree ≤ d)
    (hagree : D < rsAgreeCount S r p) :
    Q.eval p = 0 ∧ (Polynomial.X - Polynomial.C p) ∣ Q := by
  have heval0 : Q.eval p = 0 := by
    by_contra hne
    have hdeg_le : (Q.eval p).natDegree ≤ D := natDegree_eval_le_of_hasWeightedDeg hQdeg hpdeg
    have hsub : rsAgreeSet S r p ⊆ S.filter fun α => (Q.eval p).eval α = 0 := by
      intro α hα
      rw [mem_rsAgreeSet] at hα
      rw [Finset.mem_filter]
      refine ⟨hα.1, ?_⟩
      rw [eval_eval_eq_bivariateEval, hα.2]
      exact hQvan α hα.1
    have hcard_le : rsAgreeCount S r p ≤ D := by
      calc rsAgreeCount S r p
          ≤ (S.filter fun α => (Q.eval p).eval α = 0).card := Finset.card_le_card hsub
        _ ≤ (Q.eval p).natDegree := card_filter_eval_eq_zero_le S hne
        _ ≤ D := hdeg_le
    omega
  exact ⟨heval0, Polynomial.dvd_iff_isRoot.mpr heval0⟩

/-- Any finite set of distinct roots of a nonzero polynomial `Q : Polynomial F[X]` in the integral domain
`F[X]` has cardinality at most `Q.natDegree`. -/
theorem card_roots_in_poly_le {Q : Polynomial F[X]} (hQ : Q ≠ 0) (L : Finset F[X])
    (hL : ∀ p ∈ L, Q.eval p = 0) :
    L.card ≤ Q.natDegree := by
  classical
  have hsub : L ⊆ Q.roots.toFinset := by
    intro p hp
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact hL p hp
  calc L.card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q

/-- **Sudan's List-Size Bound (`sudan_list_size_bound`):**
Whenever `1 ≤ d` and `S.card < (weightedExps d D).card`, every finite set `L` of degree-`≤ d`
polynomials agreeing with `r` on strictly more than `D` points of `S` has size `≤ D / d`. -/
theorem sudan_list_size_bound (S : Finset F) (r : F → F) {d D : ℕ}
    (hd : 1 ≤ d) (hlt : S.card < (weightedExps d D).card)
    (L : Finset F[X])
    (hL : ∀ p ∈ L, p.natDegree ≤ d ∧ D < rsAgreeCount S r p) :
    L.card ≤ D / d := by
  obtain ⟨Q, hQne, hQdeg, hQvan⟩ := sudan_interpolation_exists S r hlt
  have hroots : ∀ p ∈ L, Q.eval p = 0 := fun p hp =>
    (sudan_root_divisibility hQdeg hQvan (hL p hp).1 (hL p hp).2).1
  exact le_trans (card_roots_in_poly_le hQne L hroots) (natDegree_le_div_of_hasWeightedDeg hQdeg hd)

/-- **Sudan's Square-Root List-Size Bound (`sudan_list_size_sqrt_bound`):**
For `1 ≤ d` and agreement threshold `t` with `2 * d * S.card < t ^ 2` (i.e. `t > √(2 d |S|)`),
every list `L` of degree-`≤ d` polynomials agreeing with `r` on at least `t` points of `S` has
`L.card ≤ Nat.sqrt (2 * d * S.card) / d`, and in particular `d * L.card ^ 2 ≤ 2 * S.card`. -/
theorem sudan_list_size_sqrt_bound (S : Finset F) (r : F → F) {d t : ℕ}
    (hd : 1 ≤ d) (ht : 2 * d * S.card < t ^ 2)
    (L : Finset F[X])
    (hL : ∀ p ∈ L, p.natDegree ≤ d ∧ t ≤ rsAgreeCount S r p) :
    L.card ≤ Nat.sqrt (2 * d * S.card) / d ∧ d * L.card ^ 2 ≤ 2 * S.card := by
  set D := Nat.sqrt (2 * d * S.card)
  have hD_lt_t : D < t := by
    by_contra hge
    push Not at hge
    have hsq : t ^ 2 ≤ D * D := by
      have : t * t ≤ D * D := Nat.mul_le_mul hge hge
      simpa [sq] using this
    have hDsq : D * D ≤ 2 * d * S.card := Nat.sqrt_le (2 * d * S.card)
    omega
  have hcard : L.card ≤ D / d :=
    sudan_list_size_bound S r hd (card_weightedExps_sqrt_gt hd) L fun p hp =>
      ⟨(hL p hp).1, lt_of_lt_of_le hD_lt_t (hL p hp).2⟩
  refine ⟨hcard, ?_⟩
  have hmul : d * L.card ≤ D := by
    calc d * L.card ≤ d * (D / d) := Nat.mul_le_mul_left d hcard
      _ ≤ D := Nat.mul_div_le D d
  have hsq : (d * L.card) * (d * L.card) ≤ D * D := Nat.mul_le_mul hmul hmul
  have hDsq : D * D ≤ 2 * d * S.card := Nat.sqrt_le (2 * d * S.card)
  have hbound : d * (d * L.card ^ 2) ≤ d * (2 * S.card) := by
    have h1 : d * (d * L.card ^ 2) = (d * L.card) * (d * L.card) := by ring
    have h2 : d * (2 * S.card) = 2 * d * S.card := by ring
    rw [h1, h2]
    exact le_trans hsq hDsq
  exact Nat.le_of_mul_le_mul_left hbound (by omega)

end SudanListDecoding

/-! ## Section 4: Johnson Combinatorial List-Decoding Bound via Double Counting -/

section JohnsonBound

variable {F : Type*} [Field F] [DecidableEq F]

/-- Discrete Cauchy–Schwarz inequality in `ℕ` over a `Finset`:
`(∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, (f x) ^ 2`. -/
theorem nat_sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, (f x) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (S.card : ℤ) * (∑ x ∈ S, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ S, (f x : ℤ)) ^ 2 := by
    have h1 : ∀ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (S.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ S, (f y : ℤ)) +
          ∑ y ∈ S, (f y : ℤ) ^ 2 := by
      intro x _
      have hsub : ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          ∑ y ∈ S, ((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2) :=
        Finset.sum_congr rfl fun y _ => by ring
      rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hle : (∑ x ∈ S, (f x : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (f x : ℤ) ^ 2 := by linarith
  exact_mod_cast hle

/-- Double-counting quadratic inequality for the Johnson bound: for any finite list `L` of
degree-`≤ d` polynomials agreeing with `r` on at least `t` points of `S`,
`(L.card * t) ^ 2 ≤ S.card * (L.card * (L.card - 1) * d + L.card * t)`. -/
theorem johnson_list_size_quad (S : Finset F) (r : F → F) {d t : ℕ}
    (L : Finset F[X])
    (hL : ∀ p ∈ L, p.natDegree ≤ d ∧ t ≤ rsAgreeCount S r p) :
    (L.card * t) ^ 2 ≤ S.card * (L.card * (L.card - 1) * d + L.card * t) := by
  classical
  -- Truncate each agreement set `rsAgreeSet S r p` to an exact-size `t` subset `A p`.
  have hex : ∀ p : F[X], ∃ A : Finset F,
      (p ∈ L → A ⊆ rsAgreeSet S r p ∧ A.card = t) := by
    intro p
    by_cases hp : p ∈ L
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (hL p hp).2
      exact ⟨A, fun _ => ⟨hAsub, hAcard⟩⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose A hA using hex
  let mult : F → ℕ := fun α => (L.filter fun p => α ∈ A p).card
  -- Sum of multiplicities equals `L.card * t`.
  have hsum1 : ∑ α ∈ S, mult α = L.card * t := by
    calc ∑ α ∈ S, (L.filter fun p => α ∈ A p).card
        = ∑ α ∈ S, ∑ p ∈ L, if α ∈ A p then 1 else 0 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.card_filter]
      _ = ∑ p ∈ L, ∑ α ∈ S, if α ∈ A p then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ L, (S.filter fun α => α ∈ A p).card := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ p ∈ L, (A p).card := by
          refine Finset.sum_congr rfl fun p hp => ?_
          congr 1
          ext α
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro hα
          exact (mem_rsAgreeSet.mp ((hA p hp).1 hα)).1
      _ = ∑ _p ∈ L, t := Finset.sum_congr rfl fun p hp => (hA p hp).2
      _ = L.card * t := by simp
  -- Sum of ordered pairs `mult α * (mult α - 1)` is bounded by `L.card * (L.card - 1) * d`.
  have hpair_eq : ∀ α ∈ S,
      mult α * (mult α - 1) =
        ((L.offDiag).filter fun pq => α ∈ A pq.1 ∧ α ∈ A pq.2).card := by
    intro α _
    let B := L.filter fun p => α ∈ A p
    have hcard : B.offDiag.card = B.card * B.card - B.card := Finset.offDiag_card (s := B)
    have hmul : B.card * (B.card - 1) = B.card * B.card - B.card := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [show mult α = B.card from rfl, hmul, ← hcard]
    congr 1
    ext ⟨p, q⟩
    simp only [B, Finset.mem_offDiag, Finset.mem_filter]
    tauto
  have hsum_pairs : ∑ α ∈ S, mult α * (mult α - 1) ≤ L.card * (L.card - 1) * d := by
    calc ∑ α ∈ S, mult α * (mult α - 1)
        = ∑ α ∈ S, ((L.offDiag).filter fun pq => α ∈ A pq.1 ∧ α ∈ A pq.2).card :=
          Finset.sum_congr rfl hpair_eq
      _ = ∑ α ∈ S, ∑ pq ∈ L.offDiag, if α ∈ A pq.1 ∧ α ∈ A pq.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun α _ => by rw [Finset.card_filter]
      _ = ∑ pq ∈ L.offDiag, ∑ α ∈ S, if α ∈ A pq.1 ∧ α ∈ A pq.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ pq ∈ L.offDiag, (S.filter fun α => α ∈ A pq.1 ∧ α ∈ A pq.2).card := by
          refine Finset.sum_congr rfl fun pq _ => by rw [Finset.card_filter]
      _ ≤ ∑ _pq ∈ L.offDiag, d := by
          refine Finset.sum_le_sum fun pq hpq => ?_
          rw [Finset.mem_offDiag] at hpq
          have hsub : (S.filter fun α => α ∈ A pq.1 ∧ α ∈ A pq.2) ⊆
              rsAgreeSet S r pq.1 ∩ rsAgreeSet S r pq.2 := by
            intro α hα
            rw [Finset.mem_filter] at hα
            rw [Finset.mem_inter]
            exact ⟨(hA pq.1 hpq.1).1 hα.2.1, (hA pq.2 hpq.2.1).1 hα.2.2⟩
          exact le_trans (Finset.card_le_card hsub)
            (card_inter_rsAgreeSet_le S r (hL pq.1 hpq.1).1 (hL pq.2 hpq.2.1).1 hpq.2.2)
      _ = L.offDiag.card * d := by simp
      _ = L.card * (L.card - 1) * d := by
          rw [Finset.offDiag_card]
          congr 1
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  -- Combine `∑ mult^2 = ∑ mult*(mult-1) + ∑ mult` with Cauchy–Schwarz.
  have hsq_split : ∑ α ∈ S, (mult α) ^ 2 =
      (∑ α ∈ S, mult α * (mult α - 1)) + ∑ α ∈ S, mult α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    cases hm : mult α with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  calc (L.card * t) ^ 2
      = (∑ α ∈ S, mult α) ^ 2 := by rw [hsum1]
    _ ≤ S.card * ∑ α ∈ S, (mult α) ^ 2 := nat_sq_sum_le_card_mul_sum_sq S mult
    _ = S.card * ((∑ α ∈ S, mult α * (mult α - 1)) + L.card * t) := by rw [hsq_split, hsum1]
    _ ≤ S.card * (L.card * (L.card - 1) * d + L.card * t) :=
        Nat.mul_le_mul_left S.card (Nat.add_le_add_right hsum_pairs _)

/-- **Johnson Combinatorial List-Decoding Bound (`johnson_list_size_bound`):**
Whenever `d * S.card < t ^ 2`, any finite set `L` of degree-`≤ d` polynomials agreeing with `r`
on at least `t` points of `S` satisfies `L.card * (t ^ 2 - d * S.card) ≤ S.card * (t - d)`. -/
theorem johnson_list_size_bound (S : Finset F) (r : F → F) {d t : ℕ}
    (ht : d * S.card < t ^ 2) (L : Finset F[X])
    (hL : ∀ p ∈ L, p.natDegree ≤ d ∧ t ≤ rsAgreeCount S r p) :
    L.card * (t ^ 2 - d * S.card) ≤ S.card * (t - d) := by
  by_cases hL0 : L.card = 0
  · rw [hL0]; simp
  · have hpos : 0 < L.card := Nat.pos_of_ne_zero hL0
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hpos
    have ht_le_S : t ≤ S.card := le_trans (hL p₀ hp₀).2 (Finset.card_filter_le _ _)
    have hd_lt_t : d < t := by
      have h1 : d * S.card < t * S.card := by
        calc d * S.card < t ^ 2 := ht
          _ = t * t := by ring
          _ ≤ t * S.card := Nat.mul_le_mul_left t ht_le_S
      exact Nat.lt_of_mul_lt_mul_right h1
    have hquad := johnson_list_size_quad S r L hL
    have hcancel : L.card * (L.card * t ^ 2) ≤ L.card * (S.card * ((L.card - 1) * d + t)) := by
      have h1 : L.card * (L.card * t ^ 2) = (L.card * t) ^ 2 := by ring
      have h2 : L.card * (S.card * ((L.card - 1) * d + t)) =
          S.card * (L.card * (L.card - 1) * d + L.card * t) := by ring
      rw [h1, h2]
      exact hquad
    have hlin : L.card * t ^ 2 ≤ S.card * ((L.card - 1) * d + t) :=
      Nat.le_of_mul_le_mul_left hcancel hpos
    have hd_le_t : d ≤ t := le_of_lt hd_lt_t
    have hds_le : d * S.card ≤ t ^ 2 := le_of_lt ht
    have h1L : 1 ≤ L.card := hpos
    zify [hd_le_t, hds_le, h1L] at hlin ⊢
    nlinarith

end JohnsonBound

/-! ## Section 5: Straight-Line Gauss–Jordan Kernel Solver and Hensel Root Recovery -/

section ConstructiveGaussJordan

variable {F : Type*} [Field F] [DecidableEq F]

/-- Find the least index `i : Fin n` satisfying a decidable predicate `P`, if one exists. -/
def findFirstFin {n : ℕ} (P : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? P

/-- If `findFirstFin P = some i`, then `P i = true`. -/
theorem findFirstFin_eq_some {n : ℕ} {P : Fin n → Bool} {i : Fin n}
    (h : findFirstFin P = some i) : P i = true :=
  List.find?_some h

/-- If `findFirstFin P = none`, then `P i = false` for every `i : Fin n`. -/
theorem findFirstFin_eq_none {n : ℕ} {P : Fin n → Bool}
    (h : findFirstFin P = none) (i : Fin n) : P i = false := by
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  have hnot := List.find?_eq_none.mp h i hmem
  cases hPi : P i
  · rfl
  · exact absurd hPi hnot

/-- Splitting `findFirstFin` at index `0` on `Fin (n + 1)`. -/
theorem findFirstFin_succ {n : ℕ} (P : Fin (n + 1) → Bool) :
    findFirstFin P =
      if P 0 then some 0 else (findFirstFin (fun i : Fin n => P i.succ)).map Fin.succ := by
  unfold findFirstFin
  rw [List.finRange_succ, List.find?_cons]
  cases h0 : P 0
  · simp [List.find?_map]
  · simp

/-- State of branchless column-by-column Gauss–Jordan elimination on an `R × C` matrix, storing
the current row-reduced matrix `mat` and each row's assigned pivot column `pivOfRow`. -/
structure GJState (R C : ℕ) (F : Type*) where
  mat : Fin R → Fin C → F
  pivOfRow : Fin R → Option (Fin C)

/-- One column elimination step of Gauss–Jordan elimination at column `c₀`. -/
def gjStep {R C : ℕ} (st : GJState R C F) (c₀ : Fin C) : GJState R C F :=
  match findFirstFin (fun r : Fin R => (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
  | none => st
  | some r₀ =>
      let invP := (st.mat r₀ c₀)⁻¹
      let normRow : Fin C → F := fun c => invP * st.mat r₀ c
      { mat := fun r c => if r = r₀ then normRow c else st.mat r c - st.mat r c₀ * normRow c
        pivOfRow := fun r => if r = r₀ then some c₀ else st.pivOfRow r }

/-- Loop-bounded Gauss–Jordan elimination over the first `k` columns (`k ≤ C`). -/
def gjRun {R C : ℕ} (A : Fin R → Fin C → F) : (k : ℕ) → k ≤ C → GJState R C F
  | 0, _ => ⟨A, fun _ => none⟩
  | k + 1, hk => gjStep (gjRun A k (Nat.le_of_succ_le hk)) ⟨k, hk⟩

/-- Loop invariant for `gjRun A k hk`. -/
private structure GJInv {R C : ℕ} (A : Fin R → Fin C → F) (k : ℕ) (st : GJState R C F) : Prop where
  ker_iff : ∀ v : Fin C → F,
    (∀ r : Fin R, ∑ c : Fin C, st.mat r c * v c = 0) ↔
    (∀ r : Fin R, ∑ c : Fin C, A r c * v c = 0)
  piv_lt : ∀ r c, st.pivOfRow r = some c → c.val < k
  piv_one : ∀ r c, st.pivOfRow r = some c → st.mat r c = 1
  piv_zero : ∀ r r' c, st.pivOfRow r = some c → r' ≠ r → st.mat r' c = 0
  piv_inj : ∀ r₁ r₂ c, st.pivOfRow r₁ = some c → st.pivOfRow r₂ = some c → r₁ = r₂
  unused_zero : ∀ r c, st.pivOfRow r = none → c.val < k → st.mat r c = 0

private theorem gjStep_preserves {R C : ℕ} {A : Fin R → Fin C → F} {k : ℕ} {hk : k < C}
    {st : GJState R C F} (hinv : GJInv A k st) :
    GJInv A (k + 1) (gjStep st ⟨k, hk⟩) := by
  dsimp only [gjStep]
  set c₀ : Fin C := ⟨k, hk⟩
  cases hfind : findFirstFin (fun r : Fin R => (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
  | none =>
      refine ⟨hinv.ker_iff, fun r c h => Nat.lt_succ_of_lt (hinv.piv_lt r c h),
        hinv.piv_one, hinv.piv_zero, hinv.piv_inj, ?_⟩
      intro r c hr hc
      by_cases hlt : c.val < k
      · exact hinv.unused_zero r c hr hlt
      · have hceq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
        subst hceq
        have hf := findFirstFin_eq_none hfind r
        simp [hr] at hf
        exact hf
  | some r₀ =>
      have hpiv_cond := findFirstFin_eq_some hfind
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hpiv_cond
      obtain ⟨hr₀_none, hr₀_ne⟩ := hpiv_cond
      have hinvP_ne : (st.mat r₀ c₀)⁻¹ ≠ 0 := inv_ne_zero hr₀_ne
      have hnorm_c₀ : (st.mat r₀ c₀)⁻¹ * st.mat r₀ c₀ = 1 := inv_mul_cancel₀ hr₀_ne
      have hnorm_lt : ∀ c : Fin C, c.val < k → (st.mat r₀ c₀)⁻¹ * st.mat r₀ c = 0 := by
        intro c hc
        simp [hinv.unused_zero r₀ c hr₀_none hc]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- Kernel preservation
        intro v
        rw [← hinv.ker_iff v]
        constructor
        · intro hnew r
          have hr₀_sum : ∑ c : Fin C, ((st.mat r₀ c₀)⁻¹ * st.mat r₀ c) * v c = 0 := by
            simpa using hnew r₀
          have hr₀_orig : ∑ c : Fin C, st.mat r₀ c * v c = 0 := by
            have hscale : (st.mat r₀ c₀)⁻¹ * ∑ c : Fin C, st.mat r₀ c * v c = 0 := by
              rw [Finset.mul_sum]
              simpa [mul_assoc] using hr₀_sum
            exact (mul_eq_zero.mp hscale).resolve_left hinvP_ne
          by_cases hrr₀ : r = r₀
          · subst hrr₀; exact hr₀_orig
          · have hr_new := hnew r
            simp only [hrr₀, ↓reduceIte] at hr_new
            have hsplit : ∑ c : Fin C,
                  (st.mat r c - st.mat r c₀ * ((st.mat r₀ c₀)⁻¹ * st.mat r₀ c)) * v c =
                (∑ c : Fin C, st.mat r c * v c) -
                  st.mat r c₀ * ∑ c : Fin C, ((st.mat r₀ c₀)⁻¹ * st.mat r₀ c) * v c := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hsplit, hr₀_sum, mul_zero, sub_zero] at hr_new
            exact hr_new
        · intro hold r
          have hr₀_sum : ∑ c : Fin C, ((st.mat r₀ c₀)⁻¹ * st.mat r₀ c) * v c = 0 := by
            have : ∑ c : Fin C, ((st.mat r₀ c₀)⁻¹ * st.mat r₀ c) * v c =
                (st.mat r₀ c₀)⁻¹ * ∑ c : Fin C, st.mat r₀ c * v c := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [this, hold r₀, mul_zero]
          by_cases hrr₀ : r = r₀
          · subst hrr₀; simpa using hr₀_sum
          · simp only [hrr₀, ↓reduceIte]
            have hsplit : ∑ c : Fin C,
                  (st.mat r c - st.mat r c₀ * ((st.mat r₀ c₀)⁻¹ * st.mat r₀ c)) * v c =
                (∑ c : Fin C, st.mat r c * v c) -
                  st.mat r c₀ * ∑ c : Fin C, ((st.mat r₀ c₀)⁻¹ * st.mat r₀ c) * v c := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hsplit, hold r, hr₀_sum, mul_zero, sub_zero]
      · -- piv_lt
        intro r c h
        by_cases hrr₀ : r = r₀
        · subst hrr₀; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact Nat.lt_succ_self k
        · simp only [hrr₀, ↓reduceIte] at h; exact Nat.lt_succ_of_lt (hinv.piv_lt r c h)
      · -- piv_one
        intro r c h
        by_cases hrr₀ : r = r₀
        · subst hrr₀; simp only [↓reduceIte, Option.some.injEq] at h; subst h; simpa using hnorm_c₀
        · simp only [hrr₀, ↓reduceIte] at h ⊢
          rw [hnorm_lt c (hinv.piv_lt r c h), mul_zero, sub_zero]
          exact hinv.piv_one r c h
      · -- piv_zero
        intro r r' c h hne
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [hne, ↓reduceIte]
          rw [hnorm_c₀, mul_one, sub_self]
        · simp only [hrr₀, ↓reduceIte] at h
          have hc_lt : c.val < k := hinv.piv_lt r c h
          by_cases hr'r₀ : r' = r₀
          · subst hr'r₀; simp only [↓reduceIte]; exact hnorm_lt c hc_lt
          · simp only [hr'r₀, ↓reduceIte]
            rw [hnorm_lt c hc_lt, mul_zero, sub_zero]
            exact hinv.piv_zero r r' c h hne
      · -- piv_inj
        intro r₁ r₂ c h₁ h₂
        by_cases h1 : r₁ = r₀ <;> by_cases h2 : r₂ = r₀
        · exact h1.trans h2.symm
        · subst h1
          simp only [↓reduceIte, Option.some.injEq] at h₁
          simp only [h2, ↓reduceIte] at h₂
          have := hinv.piv_lt r₂ c h₂
          rw [← h₁] at this
          exact absurd this (Nat.lt_irrefl k)
        · subst h2
          simp only [↓reduceIte, Option.some.injEq] at h₂
          simp only [h1, ↓reduceIte] at h₁
          have := hinv.piv_lt r₁ c h₁
          rw [← h₂] at this
          exact absurd this (Nat.lt_irrefl k)
        · simp only [h1, h2, ↓reduceIte] at h₁ h₂
          exact hinv.piv_inj r₁ r₂ c h₁ h₂
      · -- unused_zero
        intro r c hr hc
        by_cases hrr₀ : r = r₀
        · subst hrr₀; simp at hr
        · simp only [hrr₀, ↓reduceIte] at hr ⊢
          by_cases hlt : c.val < k
          · rw [hinv.unused_zero r c hr hlt, hnorm_lt c hlt, mul_zero, sub_zero]
          · have hceq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
            subst hceq
            rw [hnorm_c₀, mul_one, sub_self]

private theorem gjRun_inv {R C : ℕ} (A : Fin R → Fin C → F) (k : ℕ) (hk : k ≤ C) :
    GJInv A k (gjRun A k hk) := by
  induction k with
  | zero =>
      exact ⟨fun _ => Iff.rfl, fun _ _ h => by simp [gjRun] at h,
        fun _ _ h => by simp [gjRun] at h, fun _ _ _ h => by simp [gjRun] at h,
        fun _ _ _ h => by simp [gjRun] at h, fun _ _ _ hc => absurd hc (Nat.not_lt_zero _)⟩
  | succ k ih =>
      exact gjStep_preserves (ih (Nat.le_of_succ_le hk))

/-- Constructive, loop-bounded Gauss–Jordan kernel solver: for any `R × C` matrix `A` with
`R < C` over a field `F`, returns a nonzero vector `v : Fin C → F` satisfying `A * v = 0`. -/
def gaussJordanKernel {R C : ℕ} (A : Fin R → Fin C → F) (_hRC : R < C) : Fin C → F :=
  let st := gjRun A C (le_refl C)
  let isFree : Fin C → Bool := fun c =>
    (findFirstFin fun r : Fin R => decide (st.pivOfRow r = some c)).isNone
  match findFirstFin isFree with
  | none => fun _ => 0
  | some cFree => fun c =>
      if c = cFree then 1
      else
        match findFirstFin fun r : Fin R => decide (st.pivOfRow r = some c) with
        | some r => -st.mat r cFree
        | none => 0

/-- Helper: when `R < C`, `gjRun A C` always leaves at least one free column. -/
private theorem exists_free_col {α : Type*} {R C : ℕ} (st : GJState R C α) (hRC : R < C) :
    ∃ cFree : Fin C,
      findFirstFin (fun c : Fin C =>
        (findFirstFin fun r : Fin R => decide (st.pivOfRow r = some c)).isNone) = some cFree := by
  set isFree : Fin C → Bool := fun c =>
    (findFirstFin fun r : Fin R => decide (st.pivOfRow r = some c)).isNone
  cases hf : findFirstFin isFree with
  | some cFree => exact ⟨cFree, rfl⟩
  | none =>
      exfalso
      -- Every column `c : Fin C` has some row `r : Fin R` with `st.pivOfRow r = some c`.
      have hsurj : ∀ c : Fin C, ∃ r : Fin R, st.pivOfRow r = some c := by
        intro c
        have hfalse := findFirstFin_eq_none hf c
        dsimp only [isFree] at hfalse
        cases hr : findFirstFin (fun r : Fin R => decide (st.pivOfRow r = some c)) with
        | none => simp [hr] at hfalse
        | some r =>
            have hp := findFirstFin_eq_some hr
            exact ⟨r, of_decide_eq_true hp⟩
      choose f hf_eq using hsurj
      have hinj : Function.Injective f := by
        intro c₁ c₂ h
        have h1 := hf_eq c₁
        have h2 := hf_eq c₂
        rw [h] at h1
        exact Option.some.inj (h1.symm.trans h2)
      have hle : C ≤ R := by
        simpa using Fintype.card_le_of_injective f hinj
      omega

/-- `gaussJordanKernel A hRC` is always nonzero. -/
theorem gaussJordanKernel_ne_zero {R C : ℕ} (A : Fin R → Fin C → F) (hRC : R < C) :
    gaussJordanKernel A hRC ≠ 0 := by
  set st := gjRun A C (le_refl C)
  obtain ⟨cFree, hcFree⟩ := exists_free_col st hRC
  intro h0
  have hc := congrFun h0 cFree
  dsimp only [gaussJordanKernel] at hc
  rw [hcFree] at hc
  simp at hc

/-- `gaussJordanKernel A hRC` lies in the right kernel of `A`: `∀ r, ∑ c, A r c * v c = 0`. -/
theorem gaussJordanKernel_mulVec_eq_zero {R C : ℕ} (A : Fin R → Fin C → F) (hRC : R < C) :
    ∀ r : Fin R, ∑ c : Fin C, A r c * gaussJordanKernel A hRC c = 0 := by
  set st := gjRun A C (le_refl C)
  have hinv := gjRun_inv A C (le_refl C)
  obtain ⟨cFree, hcFree⟩ := exists_free_col st hRC
  have hcFree_prop : ∀ r : Fin R, st.pivOfRow r ≠ some cFree := by
    have htrue := findFirstFin_eq_some hcFree
    rw [Option.isNone_iff_eq_none] at htrue
    intro r hr
    have hfalse := findFirstFin_eq_none htrue r
    simp [hr] at hfalse
  rw [← hinv.ker_iff (gaussJordanKernel A hRC)]
  intro r
  cases hpr : st.pivOfRow r with
  | none =>
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hinv.unused_zero r c hpr c.isLt, zero_mul]
  | some cPiv =>
      have hne : cPiv ≠ cFree := fun h => hcFree_prop r (hpr.trans (congrArg some h))
      have hterm : ∀ c : Fin C, st.mat r c * gaussJordanKernel A hRC c =
          if c = cFree then st.mat r cFree
          else if c = cPiv then -st.mat r cFree
          else 0 := by
        intro c
        dsimp only [gaussJordanKernel]
        rw [hcFree]
        by_cases hcf : c = cFree
        · subst hcf; simp
        · simp only [hcf, ↓reduceIte]
          by_cases hcp : c = cPiv
          · subst c
            simp only [↓reduceIte]
            cases hfindr : findFirstFin (fun r' : Fin R => decide (st.pivOfRow r' = some cPiv)) with
            | none =>
                have hf := findFirstFin_eq_none hfindr r
                simp [hpr] at hf
            | some r' =>
                have hr' : st.pivOfRow r' = some cPiv := of_decide_eq_true (findFirstFin_eq_some hfindr)
                have hreq : r' = r := hinv.piv_inj r' r cPiv hr' hpr
                subst r'
                rw [hinv.piv_one r cPiv hpr, one_mul]
          · simp only [hcp, ↓reduceIte]
            cases hfindr : findFirstFin (fun r' : Fin R => decide (st.pivOfRow r' = some c)) with
            | none => simp
            | some r' =>
                have hr' : st.pivOfRow r' = some c := of_decide_eq_true (findFirstFin_eq_some hfindr)
                have hrne : r ≠ r' := fun h => hcp (Option.some.inj (hpr.symm.trans (h ▸ hr'))).symm
                rw [hinv.piv_zero r' r c hr' hrne, zero_mul]
      calc ∑ c : Fin C, st.mat r c * gaussJordanKernel A hRC c
          = ∑ c : Fin C, (if c = cFree then st.mat r cFree
              else if c = cPiv then -st.mat r cFree else 0) :=
            Finset.sum_congr rfl fun c _ => hterm c
        _ = st.mat r cFree + (-st.mat r cFree) := by
            rw [Finset.sum_eq_add cFree cPiv hne.symm
              (fun c _ ⟨h1, h2⟩ => by simp [h1, h2])
              (fun h => absurd (Finset.mem_univ cFree) h)
              (fun h => absurd (Finset.mem_univ cPiv) h)]
            simp [hne]
        _ = 0 := add_neg_cancel _

end ConstructiveGaussJordan

/-! ## Section 6: Iterated `Y`-Derivatives and Straight-Line Hensel Root Recovery -/

section HenselRecovery

variable {F : Type*} [Field F]

/-- The `k`-th formal `Y`-derivative of `Q : Polynomial F[X]`. -/
noncomputable def iterDerivY (k : ℕ) (Q : Polynomial F[X]) : Polynomial F[X] :=
  Polynomial.derivative^[k] Q

/-- `iterDerivY 0 Q = Q`. -/
@[simp] theorem iterDerivY_zero (Q : Polynomial F[X]) : iterDerivY 0 Q = Q := rfl

/-- `iterDerivY (k + 1) Q = (iterDerivY k Q).derivative`. -/
@[simp] theorem iterDerivY_succ (k : ℕ) (Q : Polynomial F[X]) :
    iterDerivY (k + 1) Q = (iterDerivY k Q).derivative :=
  Function.iterate_succ_apply' Polynomial.derivative k Q

/-- Taking the `Y`-derivative preserves `(1, d)`-weighted degree `≤ D`. -/
theorem hasWeightedDeg_derivative {Q : Polynomial F[X]} {d D : ℕ} (hQ : HasWeightedDeg Q d D) :
    HasWeightedDeg Q.derivative d D := by
  intro j i hne
  rw [Polynomial.coeff_derivative] at hne
  have hcj_ne : (Q.coeff (j + 1)).coeff i ≠ 0 := by
    intro h0
    apply hne
    rw [show ((j : F[X]) + 1) = Polynomial.C ((j : F) + 1) by simp,
      Polynomial.coeff_mul_C, h0, zero_mul]
  have hle := hQ (j + 1) i hcj_ne
  have : d * j ≤ d * (j + 1) := Nat.mul_le_mul_left d (Nat.le_succ j)
  omega

/-- Iterated `Y`-derivatives preserve `(1, d)`-weighted degree `≤ D`. -/
theorem hasWeightedDeg_iterDerivY {Q : Polynomial F[X]} {d D : ℕ} (hQ : HasWeightedDeg Q d D) (k : ℕ) :
    HasWeightedDeg (iterDerivY k Q) d D := by
  induction k with
  | zero => exact hQ
  | succ k ih => rw [iterDerivY_succ]; exact hasWeightedDeg_derivative ih

/-- Coefficient formula for the `k`-th formal derivative of a polynomial over any `CommSemiring`. -/
private theorem coeff_iter_deriv {R : Type*} [CommSemiring R] (Q : R[X]) (k j : ℕ) :
    (Polynomial.derivative^[k] Q).coeff j =
      ((Nat.descFactorial (j + k) k : ℕ) : R) * Q.coeff (j + k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (j + 1)]
      have hdesc : Nat.descFactorial (j + (k + 1)) (k + 1) =
          Nat.descFactorial (j + 1 + k) k * (j + 1) := by
        have h1 : j + (k + 1) = j + 1 + k := by omega
        rw [h1, Nat.descFactorial_succ]
        have h2 : j + 1 + k - k = j + 1 := by omega
        rw [h2, Nat.mul_comm]
      rw [show j + 1 + k = j + (k + 1) by omega] at hdesc ⊢
      rw [hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Evaluating `iterDerivY Q.natDegree Q` yields the constant `(Q.natDegree)! * Q.leadingCoeff`. -/
theorem iterDerivY_natDegree_eval (Q : Polynomial F[X]) (g : F[X]) :
    (iterDerivY Q.natDegree Q).eval g =
      ((Q.natDegree.factorial : ℕ) : F[X]) * Q.leadingCoeff := by
  have hconst : iterDerivY Q.natDegree Q = Polynomial.C ((iterDerivY Q.natDegree Q).coeff 0) := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
        simp only [Polynomial.coeff_C_succ, iterDerivY, coeff_iter_deriv]
        have hgt : Q.natDegree < j + 1 + Q.natDegree := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  rw [hconst, Polynomial.eval_C]
  dsimp only [iterDerivY]
  rw [coeff_iter_deriv, zero_add, Nat.descFactorial_self, Polynomial.leadingCoeff]

/-- **Minimal Simple-Root Derivative Lemma (`iterDerivY_exists_simple_root`):**
If `Q : Polynomial F[X]` is nonzero with `Q.eval g = 0` and `(k : F) ≠ 0` for all `1 ≤ k ≤ Q.natDegree`,
then there exists `e` (`1 ≤ e ≤ Q.natDegree`) such that `(iterDerivY k Q).eval g = 0` for all
`k < e` and `(iterDerivY e Q).eval g ≠ 0`. -/
theorem iterDerivY_exists_simple_root {Q : Polynomial F[X]} (hQ : Q ≠ 0) {g : F[X]}
    (hroot : Q.eval g = 0)
    (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree → (k : F) ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ Q.natDegree ∧
      (∀ k < e, (iterDerivY k Q).eval g = 0) ∧
      (iterDerivY e Q).eval g ≠ 0 := by
  classical
  have hfac_ne_F : ((Q.natDegree.factorial : ℕ) : F) ≠ 0 := by
    have haux : ∀ m : ℕ, m ≤ Q.natDegree → ((m.factorial : ℕ) : F) ≠ 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.factorial_succ, Nat.cast_mul]
          exact mul_ne_zero (hchar (m + 1) (Nat.succ_pos m) hm) (ih (Nat.le_of_succ_le hm))
    exact haux Q.natDegree (le_refl _)
  have hfac_ne : ((Q.natDegree.factorial : ℕ) : F[X]) ≠ 0 := by
    intro h0
    apply hfac_ne_F
    have := congrArg (fun p : F[X] => p.coeff 0) h0
    simpa using this
  have htop_ne : (iterDerivY Q.natDegree Q).eval g ≠ 0 := by
    rw [iterDerivY_natDegree_eval]
    exact mul_ne_zero hfac_ne (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  have hex : ∃ m : ℕ, (iterDerivY m Q).eval g ≠ 0 := ⟨Q.natDegree, htop_ne⟩
  let e := Nat.find hex
  have he_ne : (iterDerivY e Q).eval g ≠ 0 := Nat.find_spec hex
  have he_min : ∀ k < e, (iterDerivY k Q).eval g = 0 := fun k hk => by
    by_contra hne; exact Nat.find_min hex hk hne
  have he_le : e ≤ Q.natDegree := Nat.find_min' hex htop_ne
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, iterDerivY_zero] at he_ne
    exact he_ne hroot
  exact ⟨e, he_pos, he_le, he_min, he_ne⟩

/-- First-order Taylor remainder over any commutative ring:
`w ^ 2 ∣ P.eval (u + w) - P.eval u - P.derivative.eval u * w`. -/
private theorem sq_dvd_eval_add_sub_deriv {R : Type*} [CommRing R] (P : R[X]) (u w : R) :
    w ^ 2 ∣ P.eval (u + w) - P.eval u - P.derivative.eval u * w := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
      simp only [Polynomial.eval_add, Polynomial.derivative_add]
      have hrew : (P₁.eval (u + w) + P₂.eval (u + w)) - (P₁.eval u + P₂.eval u) -
          (P₁.derivative.eval u + P₂.derivative.eval u) * w =
          (P₁.eval (u + w) - P₁.eval u - P₁.derivative.eval u * w) +
          (P₂.eval (u + w) - P₂.eval u - P₂.derivative.eval u * w) := by ring
      rw [hrew]
      exact dvd_add ih₁ ih₂
  | monomial n a =>
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      have hpow : w ^ 2 ∣ (u + w) ^ n - u ^ n - (n : R) * u ^ (n - 1) * w := by
        induction n with
        | zero => simp
        | succ k ihk =>
            obtain ⟨q, hq⟩ := ihk
            cases k with
            | zero => refine ⟨0, ?_⟩; simp
            | succ m =>
                refine ⟨(u + w) * q + ((m + 1 : ℕ) : R) * u ^ m, ?_⟩
                simp only [Nat.add_sub_cancel] at hq ⊢
                have h1 : (u + w) ^ (m + 1) =
                    u ^ (m + 1) + ((m + 1 : ℕ) : R) * u ^ m * w + w ^ 2 * q := by
                  rw [← hq]; ring
                calc (u + w) ^ (m + 2) - u ^ (m + 2) - ((m + 2 : ℕ) : R) * u ^ (m + 1) * w
                    = (u + w) * (u + w) ^ (m + 1) - u ^ (m + 2) -
                        ((m + 2 : ℕ) : R) * u ^ (m + 1) * w := by ring
                  _ = (u + w) * (u ^ (m + 1) + ((m + 1 : ℕ) : R) * u ^ m * w + w ^ 2 * q) -
                        u ^ (m + 2) - ((m + 2 : ℕ) : R) * u ^ (m + 1) * w := by rw [h1]
                  _ = w ^ 2 * ((u + w) * q + ((m + 1 : ℕ) : R) * u ^ m) := by push_cast; ring
      obtain ⟨q, hq⟩ := hpow
      cases n with
      | zero => exact ⟨0, by simp⟩
      | succ k =>
          refine ⟨a * q, ?_⟩
          simp only [Nat.add_sub_cancel] at hq ⊢
          calc a * (u + w) ^ (k + 1) - a * u ^ (k + 1) - a * ((k + 1 : ℕ) : R) * u ^ k * w
              = a * ((u + w) ^ (k + 1) - u ^ (k + 1) - ((k + 1 : ℕ) : R) * u ^ k * w) := by ring
            _ = a * (w ^ 2 * q) := by rw [hq]
            _ = w ^ 2 * (a * q) := by ring

/-- Ring homomorphism shifting `X ↦ s + X` in `F[X]`. -/
noncomputable def shiftHom (s : F) : F[X] →+* F[X] :=
  (Polynomial.aeval (Polynomial.C s + Polynomial.X : F[X])).toRingHom

/-- `shiftHom s p` evaluates at `t` to `p.eval (s + t)`. -/
@[simp] theorem eval_shiftHom (s : F) (p : F[X]) (t : F) :
    (shiftHom s p).eval t = p.eval (s + t) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, Polynomial.eval_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n a =>
      simp only [shiftHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_monomial, Polynomial.algebraMap_eq]

/-- `shiftHom s` does not increase `natDegree`. -/
theorem natDegree_shiftHom_le (s : F) (p : F[X]) : (shiftHom s p).natDegree ≤ p.natDegree := by
  dsimp only [shiftHom]
  change (Polynomial.aeval (Polynomial.C s + Polynomial.X : F[X]) p).natDegree ≤ p.natDegree
  rw [Polynomial.aeval_eq_sum_range]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hlin : (Polynomial.C s + Polynomial.X : F[X]).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_X_le
  have hsmul : (p.coeff i • (Polynomial.C s + Polynomial.X : F[X]) ^ i).natDegree ≤
      ((Polynomial.C s + Polynomial.X : F[X]) ^ i).natDegree :=
    Polynomial.natDegree_smul_le _ _
  calc (p.coeff i • (Polynomial.C s + Polynomial.X : F[X]) ^ i).natDegree
      ≤ ((Polynomial.C s + Polynomial.X : F[X]) ^ i).natDegree := hsmul
    _ ≤ i * (Polynomial.C s + Polynomial.X : F[X]).natDegree := Polynomial.natDegree_pow_le
    _ ≤ i * 1 := Nat.mul_le_mul_left i hlin
    _ ≤ p.natDegree := by omega

/-- Shift `X ↦ s + X` inside a bivariate polynomial `M : Polynomial F[X]`. -/
noncomputable def shiftBivariate (s : F) (M : Polynomial F[X]) : Polynomial F[X] :=
  M.map (shiftHom s)

/-- Evaluating `shiftBivariate s M` at `shiftHom s g` equals `shiftHom s (M.eval g)`. -/
theorem eval_shiftBivariate (s : F) (M : Polynomial F[X]) (g : F[X]) :
    (shiftBivariate s M).eval (shiftHom s g) = shiftHom s (M.eval g) := by
  dsimp only [shiftBivariate]
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

/-- `shiftBivariate s` commutes with `Y`-derivative. -/
theorem derivative_shiftBivariate (s : F) (M : Polynomial F[X]) :
    (shiftBivariate s M).derivative = shiftBivariate s M.derivative := by
  dsimp only [shiftBivariate]
  exact Polynomial.derivative_map M (shiftHom s)

/-- `bivariateEval (shiftBivariate s M) 0 a = bivariateEval M s a`. -/
theorem bivariateEval_shiftBivariate_zero (s a : F) (M : Polynomial F[X]) :
    bivariateEval (shiftBivariate s M) 0 a = bivariateEval M s a := by
  dsimp only [bivariateEval, shiftBivariate]
  rw [Polynomial.map_map]
  have hcomp : (Polynomial.evalRingHom (0 : F)).comp (shiftHom s) = Polynomial.evalRingHom s := by
    apply Polynomial.ringHom_ext
    · intro c; simp [RingHom.comp_apply, Polynomial.coe_evalRingHom]
    · simp [RingHom.comp_apply, Polynomial.coe_evalRingHom]
  rw [hcomp]

/-- Straight-line Hensel lifter: starting from `h_0 = C a`, computes the truncated shifted
root polynomial `h_k` of degree `≤ k` in `k` algebraic steps using `invD = (∂M/∂Y(s, a))⁻¹`. -/
noncomputable def henselPoly (P : Polynomial F[X]) (a invD : F) : ℕ → F[X]
  | 0 => Polynomial.C a
  | k + 1 =>
      let prev := henselPoly P a invD k
      let ck := -(invD * (P.eval prev).coeff (k + 1))
      prev + Polynomial.monomial (k + 1) ck

/-- Every coefficient of `henselPoly P a invD k` matches `h` up to index `k` whenever `P.eval h = 0`,
`h.coeff 0 = a`, and `invD * bivariateEval P.derivative 0 a = 1`. -/
theorem henselPoly_eq_truncate {P : Polynomial F[X]} {h : F[X]} {a invD : F}
    (hroot : P.eval h = 0) (ha : h.coeff 0 = a)
    (hinvD : invD * bivariateEval P.derivative 0 a = 1) (k : ℕ) :
    ∀ j ≤ k, (henselPoly P a invD k).coeff j = h.coeff j := by
  induction k with
  | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simp [henselPoly, ha]
  | succ k ih =>
      set prev := henselPoly P a invD k
      have hprev_deg : ∀ m, ∀ j > m, (henselPoly P a invD m).coeff j = 0 := by
        intro m
        induction m with
        | zero =>
            intro j hj
            simp [henselPoly, Polynomial.coeff_C, Nat.ne_of_gt hj]
        | succ m ihm =>
            intro j hj
            simp only [henselPoly, Polynomial.coeff_add, Polynomial.coeff_monomial]
            rw [ihm j (by omega), ite_eq_right_iff.mpr (fun h => by omega), add_zero]
      -- Write `w = h - prev`; all coefficients of `w` below `k + 1` vanish, so `X^(k+1) ∣ w`.
      set w := h - prev
      have hw_low : ∀ j < k + 1, w.coeff j = 0 := by
        intro j hj
        simp only [w, Polynomial.coeff_sub, ih j (Nat.lt_succ_iff.mp hj), sub_self]
      have hXdvd_w : (Polynomial.X : F[X]) ^ (k + 1) ∣ w := by
        rw [Polynomial.X_pow_dvd_iff]
        exact hw_low
      obtain ⟨r, hr⟩ := hXdvd_w
      have hr0 : r.coeff 0 = h.coeff (k + 1) := by
        have h1 : w.coeff (k + 1) = r.coeff 0 := by
          rw [hr]
          simpa using Polynomial.coeff_X_pow_mul r (k + 1) 0
        have h2 : w.coeff (k + 1) = h.coeff (k + 1) := by
          simp [w, prev, Polynomial.coeff_sub, hprev_deg k (k + 1) (Nat.lt_succ_self k)]
        exact h1.symm.trans h2
      -- Apply first-order Taylor remainder: `w^2 ∣ P.eval h - P.eval prev - P.derivative.eval prev * w`.
      obtain ⟨q, hq⟩ := sq_dvd_eval_add_sub_deriv P prev w
      have hadd : prev + w = h := add_sub_cancel prev h
      rw [hadd, hroot, zero_sub] at hq
      -- `X^(2*(k+1)) ∣ w^2`, and `k + 1 < 2 * (k + 1)`, so `[X^(k+1)](w^2 * q) = 0`.
      have hq_coeff : (w ^ 2 * q).coeff (k + 1) = 0 := by
        have hdvd : (Polynomial.X : F[X]) ^ (2 * (k + 1)) ∣ w ^ 2 * q := by
          rw [hr, mul_pow, ← pow_mul, mul_comm (k + 1) 2]
          exact ⟨r ^ 2 * q, by ring⟩
        exact (Polynomial.X_pow_dvd_iff.mp hdvd) (k + 1) (by omega)
      -- Extract `[X^(k+1)]` from `-P.eval prev - P.derivative.eval prev * w = w^2 * q`.
      have hcoeff_eq : -(P.eval prev).coeff (k + 1) -
          (P.derivative.eval prev * w).coeff (k + 1) = 0 := by
        have := congrArg (fun p : F[X] => p.coeff (k + 1)) hq
        simpa [Polynomial.coeff_sub, Polynomial.coeff_neg, hq_coeff] using this
      -- Compute `(P.derivative.eval prev * w).coeff (k + 1) = bivariateEval P.derivative 0 a * h.coeff (k + 1)`.
      have hprod_coeff : (P.derivative.eval prev * w).coeff (k + 1) =
          bivariateEval P.derivative 0 a * h.coeff (k + 1) := by
        rw [hr, ← mul_assoc, mul_comm (P.derivative.eval prev) (Polynomial.X ^ (k + 1)), mul_assoc]
        have hstep : (Polynomial.X ^ (k + 1) * (P.derivative.eval prev * r)).coeff (k + 1) =
            (P.derivative.eval prev * r).coeff 0 := by
          simpa using Polynomial.coeff_X_pow_mul (P.derivative.eval prev * r) (k + 1) 0
        rw [hstep, Polynomial.mul_coeff_zero]
        have hprev0 : prev.eval 0 = a := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, ih 0 (Nat.zero_le k), ha]
        have hev0 : (P.derivative.eval prev).coeff 0 = bivariateEval P.derivative 0 a := by
          rw [Polynomial.coeff_zero_eq_eval_zero, eval_eval_eq_bivariateEval, hprev0]
        rw [hev0, hr0]
      have hck_eq : -(invD * (P.eval prev).coeff (k + 1)) = h.coeff (k + 1) := by
        rw [hprod_coeff] at hcoeff_eq
        have h1 : (P.eval prev).coeff (k + 1) = -(bivariateEval P.derivative 0 a * h.coeff (k + 1)) := by
          have h2 : -(P.eval prev).coeff (k + 1) = bivariateEval P.derivative 0 a * h.coeff (k + 1) :=
            sub_eq_zero.mp hcoeff_eq
          calc (P.eval prev).coeff (k + 1) = -(-(P.eval prev).coeff (k + 1)) := (neg_neg _).symm
            _ = -(bivariateEval P.derivative 0 a * h.coeff (k + 1)) := by rw [h2]
        rw [h1]
        calc -(invD * -(bivariateEval P.derivative 0 a * h.coeff (k + 1)))
            = (invD * bivariateEval P.derivative 0 a) * h.coeff (k + 1) := by ring
          _ = 1 * h.coeff (k + 1) := by rw [hinvD]
          _ = h.coeff (k + 1) := one_mul _
      intro j hj
      simp only [henselPoly, Polynomial.coeff_add, Polynomial.coeff_monomial]
      by_cases hjk : j = k + 1
      · subst hjk
        rw [hprev_deg k (k + 1) (Nat.lt_succ_self k), zero_add, ite_eq_left_iff.mpr (fun h => absurd rfl h), hck_eq]
      · have hjle : j ≤ k := by omega
        rw [ih j hjle, ite_eq_right_iff.mpr (fun h => absurd h.symm hjk), add_zero]

/-- Explicit straight-line Hensel evaluator recovering `g.eval 0` from `M`, `s`, and `a = g.eval s`. -/
noncomputable def henselEvalZero (M : Polynomial F[X]) (s a : F) (d : ℕ) : F :=
  let P := shiftBivariate s M
  let invD := (bivariateEval M.derivative s a)⁻¹
  (henselPoly P a invD d).eval (-s)

/-- **Hensel Straight-Line Root Recovery Theorem (`henselEvalZero_eq_eval_zero`):**
If `M.eval g = 0`, `g.natDegree ≤ d`, and `bivariateEval M.derivative s (g.eval s) ≠ 0`, then
`henselEvalZero M s (g.eval s) d = g.eval 0`. -/
theorem henselEvalZero_eq_eval_zero {M : Polynomial F[X]} {g : F[X]} {s : F} {d : ℕ}
    (hroot : M.eval g = 0) (hdeg : g.natDegree ≤ d)
    (hderiv : bivariateEval M.derivative s (g.eval s) ≠ 0) :
    henselEvalZero M s (g.eval s) d = g.eval 0 := by
  dsimp only [henselEvalZero]
  set P := shiftBivariate s M
  set h := shiftHom s g
  set a := g.eval s
  set invD := (bivariateEval M.derivative s a)⁻¹
  have hProot : P.eval h = 0 := by
    dsimp only [P, h]
    rw [eval_shiftBivariate, hroot, map_zero]
  have ha : h.coeff 0 = a := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [h, a]
  have hPderiv : bivariateEval P.derivative 0 a = bivariateEval M.derivative s a := by
    dsimp only [P]
    rw [derivative_shiftBivariate, bivariateEval_shiftBivariate_zero]
  have hinvD : invD * bivariateEval P.derivative 0 a = 1 := by
    rw [hPderiv]
    exact inv_mul_cancel₀ hderiv
  have hdeg_h : h.natDegree ≤ d := le_trans (natDegree_shiftHom_le s g) hdeg
  have hpoly_eq : henselPoly P a invD d = h := by
    ext j
    by_cases hj : j ≤ d
    · exact henselPoly_eq_truncate hProot ha hinvD d j hj
    · have hj_gt : d < j := by omega
      have h_zero : h.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_h hj_gt)
      have h_hensel_zero : ∀ k, k < j → (henselPoly P a invD k).coeff j = 0 := by
        intro k
        induction k with
        | zero => intro hkj; simp [henselPoly, Polynomial.coeff_C, Nat.ne_of_gt hkj]
        | succ m ihm =>
            intro hkj
            simp only [henselPoly, Polynomial.coeff_add, Polynomial.coeff_monomial]
            rw [ihm (by omega), ite_eq_right_iff.mpr (fun h => by omega), add_zero]
      rw [h_hensel_zero d hj_gt, h_zero]
  rw [hpoly_eq]
  simp [h]

end HenselRecovery

/-! ## Section 7: Straight-Line `FGate` Programs for Gauss–Jordan and Hensel Root Recovery -/

section StraightLineFieldPrograms

/-- Straight-line field-arithmetic gate over `ZMod p`. -/
inductive FGate (p : ℕ) where
  | const (c : ZMod p)
  | unary (f : ZMod p → ZMod p) (a : ℕ)
  | binary (f : ZMod p → ZMod p → ZMod p) (a b : ℕ)
  | iteZero (cond a b : ℕ)

/-- Evaluate one `FGate p` against the current wire-value table `vals : List (ZMod p)`. -/
def evalFGate {p : ℕ} (vals : List (ZMod p)) : FGate p → ZMod p
  | .const c => c
  | .unary f a => f (vals.getD a 0)
  | .binary f a b => f (vals.getD a 0) (vals.getD b 0)
  | .iteZero cond a b => if vals.getD cond 0 = 0 then vals.getD a 0 else vals.getD b 0

/-- Sequentially evaluate a list of `FGate p`s, appending each gate's output to `vals`. -/
def evalFGates {p : ℕ} : List (FGate p) → List (ZMod p) → List (ZMod p)
  | [], vals => vals
  | g :: gs, vals => evalFGates gs (vals ++ [evalFGate vals g])

/-- Length of `evalFGates fgs vals`. -/
theorem evalFGates_length {p : ℕ} (fgs : List (FGate p)) (vals : List (ZMod p)) :
    (evalFGates fgs vals).length = vals.length + fgs.length := by
  induction fgs generalizing vals with
  | nil => simp [evalFGates]
  | cons g gs ih => simp [evalFGates, ih]; omega

/-- `evalFGates` distributes over list append. -/
theorem evalFGates_append {p : ℕ} (fgs₁ fgs₂ : List (FGate p)) (vals : List (ZMod p)) :
    evalFGates (fgs₁ ++ fgs₂) vals = evalFGates fgs₂ (evalFGates fgs₁ vals) := by
  induction fgs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalFGates, ih]

private theorem getD_eq_getElem_of_lt {α : Type*} (xs : List α) (i : ℕ) (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD, hi]

/-- Prefix values of `vals` are preserved by `evalFGates`. -/
theorem evalFGates_getD_lt {p : ℕ} (fgs : List (FGate p)) (vals : List (ZMod p))
    {i : ℕ} (hi : i < vals.length) :
    (evalFGates fgs vals).getD i 0 = vals.getD i 0 := by
  induction fgs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      dsimp only [evalFGates]
      rw [ih (vals ++ [evalFGate vals g]) (by simp; omega)]
      rw [getD_eq_getElem_of_lt _ _ _ (by simp; omega), List.getElem_append_left hi,
        getD_eq_getElem_of_lt _ _ _ hi]

/-- Validity of one `FGate p` relative to wire count `bound`. -/
def FGate.valid {p : ℕ} (bound : ℕ) : FGate p → Prop
  | .const _ => True
  | .unary _ a => a < bound
  | .binary _ a b => a < bound ∧ b < bound
  | .iteZero c a b => c < bound ∧ a < bound ∧ b < bound

/-- Topological well-formedness of a straight-line field program over `inCount` input wires. -/
def FGatesWF {p : ℕ} (inCount : ℕ) (fgs : List (FGate p)) : Prop :=
  ∀ (i : ℕ) (hi : i < fgs.length), (fgs[i]'hi).valid (inCount + i)

/-- Remap wire indices in a single `FGate p` along `σ : ℕ → ℕ`. -/
def remapFGate {p : ℕ} (σ : ℕ → ℕ) : FGate p → FGate p
  | .const c => .const c
  | .unary f a => .unary f (σ a)
  | .binary f a b => .binary f (σ a) (σ b)
  | .iteZero c a b => .iteZero (σ c) (σ a) (σ b)

/-- A family of field functions `F : (Fin K → ZMod p) → ι → ZMod p` is computable by a
straight-line `FGate p` program of size `≤ S` over `K` input wires. -/
def FVecComputable {p K : ℕ} {ι : Type*} (S : ℕ)
    (F : (Fin K → ZMod p) → ι → ZMod p) : Prop :=
  ∃ (fgs : List (FGate p)) (outs : ι → ℕ),
    fgs.length ≤ S ∧ FGatesWF K fgs ∧ (∀ a, outs a < K + fgs.length) ∧
    ∀ (v : Fin K → ZMod p) (a : ι),
      (evalFGates fgs ((List.finRange K).map v)).getD (outs a) 0 = F v a

private theorem getD_append_singleton_eq {α : Type*} (xs : List α) (x d : α) {k : ℕ}
    (hk : xs.length = k) : (xs ++ [x]).getD k d = x := by
  subst hk
  rw [getD_eq_getElem_of_lt _ _ _ (by simp), List.getElem_append_right (le_refl _)]
  simp

/-- Monotonicity of `FVecComputable` in the gate bound. -/
theorem fvc_mono {p K S₁ S₂ : ℕ} {ι : Type*} {F : (Fin K → ZMod p) → ι → ZMod p}
    (hle : S₁ ≤ S₂) (h : FVecComputable S₁ F) : FVecComputable S₂ F := by
  obtain ⟨fgs, outs, hlen, hwf, houts, hev⟩ := h
  exact ⟨fgs, outs, le_trans hlen hle, hwf, houts, hev⟩

/-- Extensionality for `FVecComputable`. -/
theorem fvc_congr {p K S : ℕ} {ι : Type*} {F G : (Fin K → ZMod p) → ι → ZMod p}
    (heq : ∀ v a, F v a = G v a) (h : FVecComputable S F) : FVecComputable S G := by
  obtain ⟨fgs, outs, hlen, hwf, houts, hev⟩ := h
  exact ⟨fgs, outs, hlen, hwf, houts, fun v a => (hev v a).trans (heq v a)⟩

/-- Input projection is `0`-gate computable. -/
theorem fvc_input (p K : ℕ) :
    FVecComputable (p := p) 0 (fun (v : Fin K → ZMod p) (i : Fin K) => v i) := by
  refine ⟨[], fun i => i.val, le_refl 0, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun i => by simp, fun v i => ?_⟩
  rw [evalFGates, getD_eq_getElem_of_lt _ _ _ (by simp)]
  simp

/-- Reindexing outputs costs `0` gates. -/
theorem fvc_reindex {p K S : ℕ} {ι ι' : Type*} {F : (Fin K → ZMod p) → ι → ZMod p}
    (g : ι' → ι) (h : FVecComputable S F) :
    FVecComputable S (fun v a => F v (g a)) := by
  obtain ⟨fgs, outs, hlen, hwf, houts, hev⟩ := h
  exact ⟨fgs, fun a => outs (g a), hlen, hwf, fun a => houts (g a), fun v a => hev v (g a)⟩

/-- A single constant output costs `1` gate. -/
theorem fvc_const (p K : ℕ) (c : ZMod p) :
    FVecComputable (p := p) 1 (fun (_ : Fin K → ZMod p) (_ : Unit) => c) := by
  refine ⟨[.const c], fun _ => K, le_refl 1, ?_, fun _ => by simp, fun v _ => ?_⟩
  · intro i hi; have hi0 : i = 0 := by simp at hi; omega
    subst hi0; trivial
  · simp only [evalFGates, evalFGate]
    exact getD_append_singleton_eq _ _ _ (by simp)

/-- Single unary gate on wire `0` of `Fin 1`. -/
theorem fvc_unary1 {p : ℕ} (f : ZMod p → ZMod p) :
    FVecComputable (p := p) 1 (fun (v : Fin 1 → ZMod p) (_ : Unit) => f (v 0)) := by
  refine ⟨[.unary f 0], fun _ => 1, le_refl 1, ?_, fun _ => by simp, fun v _ => ?_⟩
  · intro i hi; have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [FGate.valid]
  · simp only [evalFGates, evalFGate]
    have h0 : ((List.finRange 1).map v).getD 0 0 = v 0 := by
      rw [getD_eq_getElem_of_lt _ _ _ (by simp)]; simp
    rw [h0]
    exact getD_append_singleton_eq _ _ _ (by simp)

/-- Single binary gate on wires `0, 1` of `Fin 2`. -/
theorem fvc_binary1 {p : ℕ} (f : ZMod p → ZMod p → ZMod p) :
    FVecComputable (p := p) 1 (fun (v : Fin 2 → ZMod p) (_ : Unit) => f (v 0) (v 1)) := by
  refine ⟨[.binary f 0 1], fun _ => 2, le_refl 1, ?_, fun _ => by simp, fun v _ => ?_⟩
  · intro i hi; have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [FGate.valid]
  · simp only [evalFGates, evalFGate]
    have h0 : ((List.finRange 2).map v).getD 0 0 = v 0 := by
      rw [getD_eq_getElem_of_lt _ _ _ (by simp)]; simp
    have h1 : ((List.finRange 2).map v).getD 1 0 = v 1 := by
      rw [getD_eq_getElem_of_lt _ _ _ (by simp)]; simp
    rw [h0, h1]
    exact getD_append_singleton_eq _ _ _ (by simp)

/-- Single `iteZero` gate on wires `0, 1, 2` of `Fin 3`. -/
theorem fvc_iteZero1 (p : ℕ) :
    FVecComputable (p := p) 1
      (fun (v : Fin 3 → ZMod p) (_ : Unit) => if v 0 = 0 then v 1 else v 2) := by
  refine ⟨[.iteZero 0 1 2], fun _ => 3, le_refl 1, ?_, fun _ => by simp, fun v _ => ?_⟩
  · intro i hi; have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [FGate.valid]
  · simp only [evalFGates, evalFGate]
    have h0 : ((List.finRange 3).map v).getD 0 0 = v 0 := by
      rw [getD_eq_getElem_of_lt _ _ _ (by simp)]; simp
    have h1 : ((List.finRange 3).map v).getD 1 0 = v 1 := by
      rw [getD_eq_getElem_of_lt _ _ _ (by simp)]; simp
    have h2 : ((List.finRange 3).map v).getD 2 0 = v 2 := by
      rw [getD_eq_getElem_of_lt _ _ _ (by simp)]; simp
    rw [h0, h1, h2]
    exact getD_append_singleton_eq _ _ _ (by simp)

/-- Helper: wire-remapping evaluation invariant for `evalFGates`. -/
private theorem evalFGates_remap_inv {p M L₁ : ℕ} (outs₁ : Fin M → ℕ)
    (houts₁ : ∀ i, outs₁ i < L₁) :
    let σ : ℕ → ℕ := fun idx => if h : idx < M then outs₁ ⟨idx, h⟩ else L₁ + (idx - M)
    ∀ (g₂ : List (FGate p)) (k : ℕ) (v₁ v₂ : List (ZMod p)),
      v₁.length = L₁ + k → v₂.length = M + k →
      (∀ j < M + k, v₁.getD (σ j) 0 = v₂.getD j 0) →
      FGatesWF (M + k) g₂ →
      ∀ j < M + k + g₂.length,
        (evalFGates (g₂.map (remapFGate σ)) v₁).getD (σ j) 0 = (evalFGates g₂ v₂).getD j 0 := by
  intro σ g₂
  induction g₂ with
  | nil =>
      intro k v₁ v₂ _ _ hmatch _ j hj
      simp only [List.map_nil, evalFGates]
      exact hmatch j (by simpa using hj)
  | cons g gs ih =>
      intro k v₁ v₂ hv₁ hv₂ hmatch hwf j hj
      have hg_v : g.valid (M + k) := by simpa using hwf 0 (Nat.zero_lt_succ _)
      have hge : evalFGate v₁ (remapFGate σ g) = evalFGate v₂ g := by
        cases g with
        | const c => rfl
        | unary f a => exact congrArg f (hmatch a hg_v)
        | binary f a b => exact congrArg₂ f (hmatch a hg_v.1) (hmatch b hg_v.2)
        | iteZero c a b =>
            simp only [remapFGate, evalFGate, hmatch c hg_v.1, hmatch a hg_v.2.1,
              hmatch b hg_v.2.2]
      have hσ_lt : ∀ u < M + k, σ u < L₁ + k := by
        intro u hu; dsimp only [σ]
        by_cases h : u < M
        · simp only [h, ↓reduceDIte]; have := houts₁ ⟨u, h⟩; omega
        · simp only [h, ↓reduceDIte]; omega
      have hmatch' : ∀ u < M + (k + 1),
          (v₁ ++ [evalFGate v₁ (remapFGate σ g)]).getD (σ u) 0 =
            (v₂ ++ [evalFGate v₂ g]).getD u 0 := by
        intro u hu
        by_cases hlt : u < M + k
        · have hσu : σ u < v₁.length := hv₁.symm ▸ hσ_lt u hlt
          have hu₂ : u < v₂.length := hv₂.symm ▸ hlt
          rw [getD_eq_getElem_of_lt _ _ _ (by simp; omega), List.getElem_append_left hσu,
            getD_eq_getElem_of_lt _ _ _ (by simp; omega), List.getElem_append_left hu₂,
            ← getD_eq_getElem_of_lt _ _ _ hσu, ← getD_eq_getElem_of_lt _ _ _ hu₂, hmatch u hlt]
        · have hueq : u = M + k := by omega
          subst hueq
          have hσeq : σ (M + k) = v₁.length := by
            dsimp only [σ]
            have hnot : ¬ M + k < M := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, hv₁]
          rw [hσeq, getD_append_singleton_eq _ _ _ rfl, getD_append_singleton_eq _ _ _ hv₂, hge]
      have hwf' : FGatesWF (M + (k + 1)) gs := by
        intro i hi
        have h := hwf (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ] at h
        have heq : M + k + (i + 1) = M + (k + 1) + i := by omega
        rw [← heq]; exact h
      simp only [List.map_cons, evalFGates]
      exact ih (k + 1) (v₁ ++ [evalFGate v₁ (remapFGate σ g)]) (v₂ ++ [evalFGate v₂ g])
        (by simp [hv₁]; omega) (by simp [hv₂]; omega) hmatch' hwf' j (by simp at hj ⊢; omega)

/-- Helper: wire-remapping well-formedness preservation. -/
private theorem fgatesWF_append_remap {p K M : ℕ} {fgs₁ fgs₂ : List (FGate p)}
    (hwf₁ : FGatesWF K fgs₁) (hwf₂ : FGatesWF M fgs₂)
    (outs₁ : Fin M → ℕ) (houts₁ : ∀ i, outs₁ i < K + fgs₁.length) :
    let σ : ℕ → ℕ := fun idx => if h : idx < M then outs₁ ⟨idx, h⟩ else K + fgs₁.length + (idx - M)
    FGatesWF K (fgs₁ ++ fgs₂.map (remapFGate σ)) := by
  intro σ i hi
  by_cases hlt : i < fgs₁.length
  · rw [List.getElem_append_left hlt]; exact hwf₁ i hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hj : i - fgs₁.length < fgs₂.length := by
      simp only [List.length_append, List.length_map] at hi; omega
    rw [List.getElem_map]
    have hv := hwf₂ (i - fgs₁.length) hj
    have hσ_lt : ∀ u < M + (i - fgs₁.length), σ u < K + i := by
      intro u hu; dsimp only [σ]
      by_cases h : u < M
      · simp only [h, ↓reduceDIte]; have := houts₁ ⟨u, h⟩; omega
      · simp only [h, ↓reduceDIte]; omega
    cases hgate : fgs₂[i - fgs₁.length]'hj with
    | const c => trivial
    | unary f a => rw [hgate] at hv; exact hσ_lt a hv
    | binary f a b => rw [hgate] at hv; exact ⟨hσ_lt a hv.1, hσ_lt b hv.2⟩
    | iteZero c a b => rw [hgate] at hv; exact ⟨hσ_lt c hv.1, hσ_lt a hv.2.1, hσ_lt b hv.2.2⟩

/-- **Sequential composition (`fvc_compose`):** composing an `S₁`-gate program outputting `Fin M`
with an `S₂`-gate program taking `Fin M` costs at most `S₁ + S₂` gates. -/
theorem fvc_compose {p K M S₁ S₂ : ℕ} {ι : Type*}
    {F₁ : (Fin K → ZMod p) → Fin M → ZMod p}
    {F₂ : (Fin M → ZMod p) → ι → ZMod p}
    (h₁ : FVecComputable S₁ F₁) (h₂ : FVecComputable S₂ F₂) :
    FVecComputable (S₁ + S₂) (fun v a => F₂ (F₁ v) a) := by
  obtain ⟨fgs₁, outs₁, hl₁, hwf₁, ho₁, hev₁⟩ := h₁
  obtain ⟨fgs₂, outs₂, hl₂, hwf₂, ho₂, hev₂⟩ := h₂
  let σ : ℕ → ℕ := fun idx => if h : idx < M then outs₁ ⟨idx, h⟩ else K + fgs₁.length + (idx - M)
  refine ⟨fgs₁ ++ fgs₂.map (remapFGate σ), fun a => σ (outs₂ a), ?_,
    fgatesWF_append_remap hwf₁ hwf₂ outs₁ ho₁, ?_, fun v a => ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro a; dsimp only [σ]
    have ha := ho₂ a
    by_cases h : outs₂ a < M
    · simp only [h, ↓reduceDIte, List.length_append, List.length_map]; have := ho₁ ⟨_, h⟩; omega
    · simp only [h, ↓reduceDIte, List.length_append, List.length_map]; omega
  · rw [evalFGates_append]
    have hinv := evalFGates_remap_inv outs₁ ho₁ fgs₂ 0
      (evalFGates fgs₁ ((List.finRange K).map v)) ((List.finRange M).map (F₁ v))
      (by rw [evalFGates_length]; simp) (by simp)
      (fun j hj => by
        have hlt : j < M := by omega
        dsimp only [σ]; simp only [hlt, ↓reduceDIte]
        rw [hev₁ v ⟨j, hlt⟩, getD_eq_getElem_of_lt _ _ _ (by simp; exact hlt)]; simp)
      (by simpa using hwf₂) (outs₂ a) (by simpa using ho₂ a)
    exact hinv.trans (hev₂ (F₁ v) a)

/-- **Parallel pairing (`fvc_pair`):** running `F₁` (`S₁` gates) and `F₂` (`S₂` gates) on the same
`K` inputs and exposing both output families via `Sum` costs `S₁ + S₂` gates. -/
theorem fvc_pair {p K S₁ S₂ : ℕ} {ι₁ ι₂ : Type*}
    {F₁ : (Fin K → ZMod p) → ι₁ → ZMod p}
    {F₂ : (Fin K → ZMod p) → ι₂ → ZMod p}
    (h₁ : FVecComputable S₁ F₁) (h₂ : FVecComputable S₂ F₂) :
    FVecComputable (S₁ + S₂) (fun v => Sum.elim (F₁ v) (F₂ v)) := by
  obtain ⟨fgs₁, outs₁, hl₁, hwf₁, ho₁, hev₁⟩ := h₁
  obtain ⟨fgs₂, outs₂, hl₂, hwf₂, ho₂, hev₂⟩ := h₂
  let idOut : Fin K → ℕ := fun i => i.val
  have hidOut : ∀ i : Fin K, idOut i < K + fgs₁.length := fun i => by dsimp only [idOut]; omega
  let σ : ℕ → ℕ := fun idx => if h : idx < K then idOut ⟨idx, h⟩ else K + fgs₁.length + (idx - K)
  refine ⟨fgs₁ ++ fgs₂.map (remapFGate σ), Sum.elim outs₁ (fun a => σ (outs₂ a)), ?_,
    fgatesWF_append_remap hwf₁ hwf₂ idOut hidOut, ?_, fun v a => ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro a; cases a with
    | inl a₁ => simp only [Sum.elim_inl, List.length_append, List.length_map]; have := ho₁ a₁; omega
    | inr a₂ =>
        simp only [Sum.elim_inr, List.length_append, List.length_map]
        dsimp only [σ]
        have ha := ho₂ a₂
        by_cases h : outs₂ a₂ < K
        · simp only [h, ↓reduceDIte, idOut]; omega
        · simp only [h, ↓reduceDIte]; omega
  · cases a with
    | inl a₁ =>
        simp only [Sum.elim_inl]
        rw [evalFGates_append, evalFGates_getD_lt _ _ (by rw [evalFGates_length]; simp; exact ho₁ a₁)]
        exact hev₁ v a₁
    | inr a₂ =>
        simp only [Sum.elim_inr]
        rw [evalFGates_append]
        have hinv := evalFGates_remap_inv idOut hidOut fgs₂ 0
          (evalFGates fgs₁ ((List.finRange K).map v)) ((List.finRange K).map v)
          (by rw [evalFGates_length]; simp) (by simp)
          (fun j hj => by
            have hlt : j < K := by omega
            dsimp only [σ, idOut]; simp only [hlt, ↓reduceDIte]
            rw [evalFGates_getD_lt _ _ (by simp; exact hlt)])
          (by simpa using hwf₂) (outs₂ a₂) (by simpa using ho₂ a₂)
        exact hinv.trans (hev₂ v a₂)

/-- **Parallel finite product (`fvc_fin`):** running `N` computations each of size `≤ S` on the
same `K` inputs costs at most `N * S` gates. -/
theorem fvc_fin {p K N S : ℕ} {ι : Type*}
    (F : Fin N → (Fin K → ZMod p) → ι → ZMod p)
    (hF : ∀ i : Fin N, FVecComputable S (F i)) :
    FVecComputable (N * S) (fun v (q : Fin N × ι) => F q.1 v q.2) := by
  induction N with
  | zero =>
      refine ⟨[], fun q => Fin.elim0 q.1, Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun q => Fin.elim0 q.1, fun _ q => Fin.elim0 q.1⟩
  | succ N ih =>
      have hprev := ih (fun i => F i.castSucc) (fun i => hF i.castSucc)
      have hlast := hF (Fin.last N)
      have hpair := fvc_pair hprev hlast
      have hsz : N * S + S = (N + 1) * S := by ring
      rw [hsz] at hpair
      refine fvc_congr (fun v q => ?_) (fvc_reindex (fun q : Fin (N + 1) × ι =>
        if h : q.1.val < N then Sum.inl (⟨q.1.val, h⟩, q.2) else Sum.inr q.2) hpair)
      by_cases h : q.1.val < N
      · simp only [h, ↓reduceDIte, Sum.elim_inl]
        have hEq : (⟨q.1.val, h⟩ : Fin N).castSucc = q.1 := Fin.ext rfl
        rw [hEq]
      · simp only [h, ↓reduceDIte, Sum.elim_inr]
        have hEq : Fin.last N = q.1 := Fin.ext (by simp; omega)
        rw [hEq]

/-- Apply a unary gate to a scalar `FVecComputable` function. -/
theorem fvc_unary_of {p K S : ℕ} {F : (Fin K → ZMod p) → Unit → ZMod p}
    (f : ZMod p → ZMod p) (h : FVecComputable S F) :
    FVecComputable (S + 1) (fun v (_ : Unit) => f (F v ())) :=
  fvc_compose (fvc_reindex (fun _ : Fin 1 => ()) h) (fvc_unary1 f)

/-- Apply a binary gate to two scalar `FVecComputable` functions. -/
theorem fvc_binary_of {p K S₁ S₂ : ℕ}
    {F₁ : (Fin K → ZMod p) → Unit → ZMod p} {F₂ : (Fin K → ZMod p) → Unit → ZMod p}
    (f : ZMod p → ZMod p → ZMod p) (h₁ : FVecComputable S₁ F₁) (h₂ : FVecComputable S₂ F₂) :
    FVecComputable (S₁ + S₂ + 1) (fun v (_ : Unit) => f (F₁ v ()) (F₂ v ())) :=
  fvc_congr (fun _ _ => by simp)
    (fvc_compose (fvc_reindex (fun i : Fin 2 => if i.val = 0 then Sum.inl () else Sum.inr ())
      (fvc_pair h₁ h₂)) (fvc_binary1 f))

/-- Apply an `iteZero` gate to three scalar `FVecComputable` functions. -/
theorem fvc_iteZero_of {p K S₁ S₂ S₃ : ℕ}
    {C A B : (Fin K → ZMod p) → Unit → ZMod p}
    (hC : FVecComputable S₁ C) (hA : FVecComputable S₂ A) (hB : FVecComputable S₃ B) :
    FVecComputable (S₁ + S₂ + S₃ + 1)
      (fun v (_ : Unit) => if C v () = 0 then A v () else B v ()) :=
  fvc_mono (by omega) (fvc_congr (fun _ _ => by simp)
    (fvc_compose (fvc_reindex (fun i : Fin 3 =>
      if i.val = 0 then Sum.inl () else if i.val = 1 then Sum.inr (Sum.inl ()) else Sum.inr (Sum.inr ()))
      (fvc_pair hC (fvc_pair hA hB))) (fvc_iteZero1 p)))

/-- **Sum combinator (`fvc_sum`):** summing `N` input wires costs `N + 1` gates. -/
theorem fvc_sum (p N : ℕ) :
    FVecComputable (p := p) (N + 1) (fun (v : Fin N → ZMod p) (_ : Unit) => ∑ i : Fin N, v i) := by
  induction N with
  | zero => exact fvc_congr (fun _ _ => by simp) (fvc_const p 0 0)
  | succ N ih =>
      have hprev : FVecComputable (N + 1)
          (fun (v : Fin (N + 1) → ZMod p) (_ : Unit) => ∑ i : Fin N, v i.castSucc) :=
        fvc_mono (by omega) (fvc_compose (fvc_reindex Fin.castSucc (fvc_input p (N + 1))) ih)
      have hlast : FVecComputable 0 (fun (v : Fin (N + 1) → ZMod p) (_ : Unit) => v (Fin.last N)) :=
        fvc_reindex (fun _ => Fin.last N) (fvc_input p (N + 1))
      exact fvc_mono (by omega) (fvc_congr (fun _ _ => by simp [Fin.sum_univ_castSucc])
        (fvc_binary_of (· + ·) hprev hlast))

/-- Sum a `Fin N`-indexed family of `FVecComputable` outputs. -/
theorem fvc_sum_of {p K N S : ℕ} {F : (Fin K → ZMod p) → Fin N → ZMod p}
    (hF : FVecComputable S F) :
    FVecComputable (S + N + 1) (fun v (_ : Unit) => ∑ i : Fin N, F v i) :=
  fvc_mono (by omega) (fvc_compose hF (fvc_sum p N))

/-- **Linear combination combinator (`fvc_linComb`):** `∑ i, c i * v i` costs `2 * N + 1` gates. -/
theorem fvc_linComb {p N : ℕ} (c : Fin N → ZMod p) :
    FVecComputable (p := p) (2 * N + 1)
      (fun (v : Fin N → ZMod p) (_ : Unit) => ∑ i : Fin N, c i * v i) := by
  have hmul : FVecComputable (N * 1)
      (fun (v : Fin N → ZMod p) (q : Fin N × Unit) => c q.1 * v q.1) :=
    fvc_fin (fun i v _ => c i * v i) fun i =>
      fvc_mono (by omega) (fvc_unary_of (c i * ·) (fvc_reindex (fun _ : Unit => i) (fvc_input p N)))
  exact fvc_mono (by omega) (fvc_sum_of (fvc_reindex (fun i : Fin N => (i, ())) hmul))

/-- Linear combination of a `Fin N`-indexed `FVecComputable` family. -/
theorem fvc_linComb_of {p K N S : ℕ} (c : Fin N → ZMod p)
    {F : (Fin K → ZMod p) → Fin N → ZMod p} (hF : FVecComputable S F) :
    FVecComputable (S + 2 * N + 1) (fun v (_ : Unit) => ∑ i : Fin N, c i * F v i) :=
  fvc_mono (by omega) (fvc_compose hF (fvc_linComb c))

/-- **Branchless first-nonzero selector (`fvc_findFirst`):** given `conds, vals : Fin N → ZMod p`
packed as `Fin (N + N)`, returns `vals i` at the least `i` with `conds i ≠ 0`, else `0`, in `N + 1` gates. -/
theorem fvc_findFirst (p N : ℕ) :
    FVecComputable (p := p) (N + 1)
      (fun (v : Fin (N + N) → ZMod p) (_ : Unit) =>
        match findFirstFin (fun i : Fin N => decide (v ⟨i.val, by omega⟩ ≠ 0)) with
        | some i => v ⟨N + i.val, by omega⟩
        | none => 0) := by
  induction N with
  | zero =>
      refine fvc_congr (fun v _ => ?_) (fvc_const p 0 0)
      cases hf : findFirstFin (fun i : Fin 0 => decide (v ⟨i.val, by omega⟩ ≠ 0)) with
      | none => rfl
      | some i => exact Fin.elim0 i
  | succ N ih =>
      let tailMap : Fin (N + N) → Fin (N + 1 + (N + 1)) := fun j =>
        if h : j.val < N then ⟨j.val + 1, by omega⟩ else ⟨N + 1 + (j.val - N) + 1, by omega⟩
      have htail : FVecComputable (N + 1)
          (fun (v : Fin (N + 1 + (N + 1)) → ZMod p) (_ : Unit) =>
            match findFirstFin (fun i : Fin N => decide (v ⟨i.val + 1, by omega⟩ ≠ 0)) with
            | some i => v ⟨N + 1 + (i.val + 1), by omega⟩
            | none => 0) := by
        refine fvc_mono (by omega) (fvc_congr (fun v _ => ?_)
          (fvc_compose (fvc_reindex tailMap (fvc_input p (N + 1 + (N + 1)))) ih))
        have hpr : (fun i : Fin N => decide (v (tailMap ⟨i.val, by omega⟩) ≠ 0)) =
            (fun i : Fin N => decide (v ⟨i.val + 1, by omega⟩ ≠ 0)) := by
          funext i; dsimp only [tailMap]; simp only [i.isLt, ↓reduceDIte]
        rw [hpr]
        cases findFirstFin (fun i : Fin N => decide (v ⟨i.val + 1, by omega⟩ ≠ 0)) with
        | none => rfl
        | some i =>
            dsimp only [tailMap]
            have hn : ¬ N + i.val < N := by omega
            simp only [hn, ↓reduceDIte, Nat.add_sub_cancel_left]
            rfl
      have hc0 : FVecComputable 0
          (fun (v : Fin (N + 1 + (N + 1)) → ZMod p) (_ : Unit) => v ⟨0, by omega⟩) :=
        fvc_reindex (fun _ => ⟨0, by omega⟩) (fvc_input p (N + 1 + (N + 1)))
      have hv0 : FVecComputable 0
          (fun (v : Fin (N + 1 + (N + 1)) → ZMod p) (_ : Unit) => v ⟨N + 1, by omega⟩) :=
        fvc_reindex (fun _ => ⟨N + 1, by omega⟩) (fvc_input p (N + 1 + (N + 1)))
      refine fvc_mono (by omega) (fvc_congr (fun v _ => ?_) (fvc_iteZero_of hc0 htail hv0))
      rw [findFirstFin_succ]
      by_cases h0 : v ⟨0, by omega⟩ = 0
      · simp only [Fin.val_zero, h0, ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, Fin.val_succ]
        cases findFirstFin (fun i : Fin N => decide (v ⟨i.val + 1, by omega⟩ ≠ 0)) with
        | none => rfl
        | some i => rfl
      · simp only [Fin.val_zero, h0, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, add_zero]

/-- High-level selector combinator: given `C, V : (Fin K → ZMod p) → Fin N → ZMod p`, returns
`V v i` at the least `i` with `C v i ≠ 0` (else `0`) in `S₁ + S₂ + N + 1` gates. -/
theorem fvc_selectFirst {p K N S₁ S₂ : ℕ}
    {C V : (Fin K → ZMod p) → Fin N → ZMod p}
    (hC : FVecComputable S₁ C) (hV : FVecComputable S₂ V) :
    FVecComputable (S₁ + S₂ + N + 1)
      (fun v (_ : Unit) =>
        match findFirstFin (fun i : Fin N => decide (C v i ≠ 0)) with
        | some i => V v i
        | none => 0) := by
  have hpack := fvc_reindex (fun j : Fin (N + N) =>
    if h : j.val < N then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - N, by omega⟩) (fvc_pair hC hV)
  refine fvc_mono (by omega) (fvc_congr (fun v _ => ?_) (fvc_compose hpack (fvc_findFirst p N)))
  have hpr : (fun i : Fin N => decide (Sum.elim (C v) (V v)
        (if h : i.val < N then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - N, by omega⟩) ≠ 0)) =
      (fun i : Fin N => decide (C v i ≠ 0)) := by
    funext i; simp only [i.isLt, ↓reduceDIte, Sum.elim_inl]
  rw [hpr]
  cases findFirstFin (fun i : Fin N => decide (C v i ≠ 0)) with
  | none => rfl
  | some i =>
      have hn : ¬ N + i.val < N := by omega
      simp [hn]

/-- Pack a `GJState R C (ZMod p)` as a flat field vector `Fin (R * C + R * C) → ZMod p`. -/
def packGJState {p R C : ℕ} (st : GJState R C (ZMod p)) : Fin (R * C + R * C) → ZMod p :=
  fun idx =>
    if h : idx.val < R * C then
      let rc := finProdFinEquiv.symm ⟨idx.val, h⟩
      st.mat rc.1 rc.2
    else
      let rc := finProdFinEquiv.symm ⟨idx.val - R * C, by omega⟩
      if st.pivOfRow rc.1 = some rc.2 then 1 else 0

private theorem packGJState_mat {p R C : ℕ} (st : GJState R C (ZMod p)) (r : Fin R) (c : Fin C) :
    packGJState st ⟨(finProdFinEquiv (r, c)).val, by have := (finProdFinEquiv (r, c)).isLt; omega⟩ =
      st.mat r c := by
  dsimp only [packGJState]
  have hlt : (finProdFinEquiv (r, c)).val < R * C := (finProdFinEquiv (r, c)).isLt
  simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

private theorem packGJState_piv {p R C : ℕ} (st : GJState R C (ZMod p)) (r : Fin R) (c : Fin C) :
    packGJState st ⟨R * C + (finProdFinEquiv (r, c)).val,
      by have := (finProdFinEquiv (r, c)).isLt; omega⟩ =
      if st.pivOfRow r = some c then 1 else 0 := by
  dsimp only [packGJState]
  have hnot : ¬ R * C + (finProdFinEquiv (r, c)).val < R * C := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]

/-- Explicit `FGate` upper bound for one `gjStep` on an `R × C` matrix. -/
def gjStepFGateBound (R C : ℕ) : ℕ :=
  R * (C + 4) + (R + 4) + (R + 4) + C * (R + 4) + R * (R + 4) + 12 * R * C + 20

/-- One step `gjStep` of Gauss–Jordan elimination is computable by `≤ gjStepFGateBound R C` `FGate`s. -/
theorem fvc_gjStep {p R C : ℕ} [Fact p.Prime] (c₀ : Fin C) :
    ∃ (fgs : List (FGate p)) (outs : Fin (R * C + R * C) → ℕ),
      fgs.length ≤ gjStepFGateBound R C ∧
      FGatesWF (R * C + R * C) fgs ∧
      (∀ i, outs i < (R * C + R * C) + fgs.length) ∧
      ∀ (st : GJState R C (ZMod p)) (i : Fin (R * C + R * C)),
        (evalFGates fgs ((List.finRange (R * C + R * C)).map (packGJState st))).getD (outs i) 0 =
          packGJState (gjStep st c₀) i := by
  let M := R * C + R * C
  let idxMat : Fin R → Fin C → Fin M := fun r c =>
    ⟨(finProdFinEquiv (r, c)).val, by have := (finProdFinEquiv (r, c)).isLt; omega⟩
  let idxPiv : Fin R → Fin C → Fin M := fun r c =>
    ⟨R * C + (finProdFinEquiv (r, c)).val, by have := (finProdFinEquiv (r, c)).isLt; omega⟩
  let cand : (Fin M → ZMod p) → Fin R → ZMod p := fun v r =>
    if (∑ c : Fin C, v (idxPiv r c)) = 0 then v (idxMat r c₀) else 0
  let findRow : (Fin M → ZMod p) → Option (Fin R) := fun v =>
    findFirstFin fun r : Fin R => decide (cand v r ≠ 0)
  let hasPiv : (Fin M → ZMod p) → ZMod p := fun v =>
    match findRow v with | some _ => 1 | none => 0
  let normRow : (Fin M → ZMod p) → Fin C → ZMod p := fun v c =>
    (match findRow v with | some r₀ => v (idxMat r₀ c₀) | none => 0)⁻¹ *
      (match findRow v with | some r₀ => v (idxMat r₀ c) | none => 0)
  let isPivRow : (Fin M → ZMod p) → Fin R → ZMod p := fun v r =>
    match findRow v with | some r₀ => if r₀ = r then 1 else 0 | none => 0
  let stepFn : (Fin M → ZMod p) → Fin M → ZMod p := fun v i =>
    if h : i.val < R * C then
      let rc := finProdFinEquiv.symm ⟨i.val, h⟩
      if hasPiv v = 0 then v (idxMat rc.1 rc.2)
      else if isPivRow v rc.1 = 0 then v (idxMat rc.1 rc.2) - v (idxMat rc.1 c₀) * normRow v rc.2
      else normRow v rc.2
    else
      let rc := finProdFinEquiv.symm ⟨i.val - R * C, by omega⟩
      if hasPiv v = 0 then v (idxPiv rc.1 rc.2)
      else if isPivRow v rc.1 = 0 then v (idxPiv rc.1 rc.2)
      else if rc.2 = c₀ then 1 else 0
  -- Correctness of `stepFn` on `packGJState st`.
  have hstep_eq : ∀ st : GJState R C (ZMod p), ∀ i : Fin M,
      stepFn (packGJState st) i = packGJState (gjStep st c₀) i := by
    intro st i
    have hcand_iff : ∀ r : Fin R, cand (packGJState st) r ≠ 0 ↔
        ((st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) = true := by
      intro r; dsimp only [cand, idxPiv, idxMat]
      have hsum : (∑ c : Fin C, packGJState st ⟨R * C + (finProdFinEquiv (r, c)).val,
            by have := (finProdFinEquiv (r, c)).isLt; omega⟩) =
          if st.pivOfRow r = none then 0 else 1 := by
        simp_rw [packGJState_piv]; cases st.pivOfRow r <;> simp
      rw [hsum, packGJState_mat]
      cases st.pivOfRow r <;> simp
    have hfind_eq : findRow (packGJState st) =
        findFirstFin (fun r : Fin R => (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) := by
      dsimp only [findRow]; congr 1; funext r
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, hcand_iff r]
    dsimp only [stepFn, gjStep]
    by_cases h : i.val < R * C
    · simp only [h, ↓reduceDIte]
      set rc := finProdFinEquiv.symm ⟨i.val, h⟩
      have hpm : ∀ r c, packGJState st (idxMat r c) = st.mat r c := fun r c => packGJState_mat st r c
      have hrhs : packGJState (match findFirstFin (fun r : Fin R =>
            (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
          | none => st
          | some r₀ =>
              let invP := (st.mat r₀ c₀)⁻¹
              let normRow : Fin C → ZMod p := fun c => invP * st.mat r₀ c
              { mat := fun r c => if r = r₀ then normRow c else st.mat r c - st.mat r c₀ * normRow c
                pivOfRow := fun r => if r = r₀ then some c₀ else st.pivOfRow r }) i =
          (match findFirstFin (fun r : Fin R =>
            (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
          | none => st
          | some r₀ =>
              let invP := (st.mat r₀ c₀)⁻¹
              let normRow : Fin C → ZMod p := fun c => invP * st.mat r₀ c
              { mat := fun r c => if r = r₀ then normRow c else st.mat r c - st.mat r c₀ * normRow c
                pivOfRow := fun r => if r = r₀ then some c₀ else st.pivOfRow r }).mat rc.1 rc.2 := by
        dsimp only [packGJState]; simp only [h, ↓reduceDIte, rc]
      rw [hrhs]
      cases hf : findFirstFin (fun r : Fin R => (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
      | none =>
          simp only [hasPiv, hfind_eq, hf, ↓reduceIte, hpm]
      | some r₀ =>
          have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
          simp only [hasPiv, normRow, isPivRow, hfind_eq, hf, h10, ↓reduceIte, hpm]
          by_cases hrr₀ : rc.1 = r₀
          · simp only [hrr₀, ↓reduceIte, h10]
          · have hne : r₀ ≠ rc.1 := Ne.symm hrr₀
            simp only [hne, ↓reduceIte, hrr₀]
    · simp only [h, ↓reduceDIte]
      have hi_lt : i.val - R * C < R * C := by have := i.isLt; dsimp only [M] at this; omega
      set rc := finProdFinEquiv.symm ⟨i.val - R * C, hi_lt⟩
      have hpp : ∀ r c, packGJState st (idxPiv r c) = if st.pivOfRow r = some c then 1 else 0 :=
        fun r c => packGJState_piv st r c
      have hrhs : packGJState (match findFirstFin (fun r : Fin R =>
            (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
          | none => st
          | some r₀ =>
              let invP := (st.mat r₀ c₀)⁻¹
              let normRow : Fin C → ZMod p := fun c => invP * st.mat r₀ c
              { mat := fun r c => if r = r₀ then normRow c else st.mat r c - st.mat r c₀ * normRow c
                pivOfRow := fun r => if r = r₀ then some c₀ else st.pivOfRow r }) i =
          if (match findFirstFin (fun r : Fin R =>
            (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
          | none => st
          | some r₀ =>
              let invP := (st.mat r₀ c₀)⁻¹
              let normRow : Fin C → ZMod p := fun c => invP * st.mat r₀ c
              { mat := fun r c => if r = r₀ then normRow c else st.mat r c - st.mat r c₀ * normRow c
                pivOfRow := fun r => if r = r₀ then some c₀ else st.pivOfRow r }).pivOfRow rc.1 =
              some rc.2 then 1 else 0 := by
        dsimp only [packGJState]; simp only [h, ↓reduceDIte, rc]
      rw [hrhs]
      cases hf : findFirstFin (fun r : Fin R => (st.pivOfRow r).isNone && decide (st.mat r c₀ ≠ 0)) with
      | none =>
          simp only [hasPiv, hfind_eq, hf, ↓reduceIte, hpp]
      | some r₀ =>
          have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
          simp only [hasPiv, isPivRow, hfind_eq, hf, h10, ↓reduceIte, hpp]
          by_cases hrr₀ : rc.1 = r₀
          · simp only [hrr₀, ↓reduceIte, h10, Option.some.injEq]
            by_cases hcc : rc.2 = c₀
            · simp only [hcc, ↓reduceIte]
            · have hne : c₀ ≠ rc.2 := Ne.symm hcc
              simp only [hcc, hne, ↓reduceIte]
          · have hne : r₀ ≠ rc.1 := Ne.symm hrr₀
            simp only [hne, ↓reduceIte, hrr₀]
  -- Stage 1: compute `(v, cand)` as `Fin (M + R)`.
  have hcand : FVecComputable (R * (C + 4)) cand := by
    refine fvc_reindex (fun r => (r, ())) (fvc_fin (fun r v _ => cand v r) fun r => ?_)
    have hsum := fvc_sum_of (fvc_reindex (idxPiv r) (fvc_input p M))
    have hmat := fvc_reindex (fun _ : Unit => idxMat r c₀) (fvc_input p M)
    exact fvc_mono (by omega) (fvc_iteZero_of hsum hmat (fvc_const p M 0))
  let MR := M + R
  let pack1 : (Fin M → ZMod p) → Fin MR → ZMod p := fun v j =>
    if h : j.val < M then v ⟨j.val, h⟩ else cand v ⟨j.val - M, by omega⟩
  have hpack1 : FVecComputable (R * (C + 4)) pack1 := by
    refine fvc_mono (by omega) (fvc_congr (fun v j => ?_)
      (fvc_reindex (fun j : Fin MR => if h : j.val < M then Sum.inl ⟨j.val, h⟩
        else Sum.inr ⟨j.val - M, by omega⟩) (fvc_pair (fvc_input p M) hcand)))
    dsimp only [pack1]
    by_cases h : j.val < M <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
  -- Stage 2: from `w : Fin MR → ZMod p`, compute `(hasPiv, normRow, isPivRow)`.
  let wC : (Fin MR → ZMod p) → Fin R → ZMod p := fun w r => w ⟨M + r.val, by omega⟩
  have hwC : FVecComputable 0 wC := fvc_reindex (fun r : Fin R => ⟨M + r.val, by omega⟩) (fvc_input p MR)
  let wM : (Fin MR → ZMod p) → Fin R → Fin C → ZMod p := fun w r c =>
    w ⟨(idxMat r c).val, by have := (idxMat r c).isLt; omega⟩
  have hwM : ∀ c : Fin C, FVecComputable 0 (fun w (r : Fin R) => wM w r c) := fun c =>
    fvc_reindex (fun r : Fin R => ⟨(idxMat r c).val, by have := (idxMat r c).isLt; omega⟩) (fvc_input p MR)
  have hhasPiv' := fvc_selectFirst hwC (fvc_reindex (fun _ : Fin R => ()) (fvc_const p MR 1))
  have hinvPiv' := fvc_unary_of (·⁻¹) (fvc_selectFirst hwC (hwM c₀))
  have hnormRow' : FVecComputable ((R + 3) + C * (R + 2))
      (fun (w : Fin MR → ZMod p) (c : Fin C) =>
        (match findFirstFin (fun i : Fin R => decide (wC w i ≠ 0)) with
          | some i => wM w i c₀ | none => 0)⁻¹ *
        (match findFirstFin (fun i : Fin R => decide (wC w i ≠ 0)) with
          | some i => wM w i c | none => 0)) := by
    have hpivRow : FVecComputable (C * (R + 1))
        (fun w (c : Fin C) => match findFirstFin (fun i : Fin R => decide (wC w i ≠ 0)) with
          | some i => wM w i c | none => 0) :=
      fvc_reindex (fun c => (c, ())) (fvc_fin (fun c w _ =>
        match findFirstFin (fun i : Fin R => decide (wC w i ≠ 0)) with
        | some i => wM w i c | none => 0) fun c => fvc_mono (by omega) (fvc_selectFirst hwC (hwM c)))
    have hp := fvc_pair hinvPiv' hpivRow
    have hmul : FVecComputable (C * 1)
        (fun (u : Fin (1 + C) → ZMod p) (c : Fin C) => u ⟨0, by omega⟩ * u ⟨c.val + 1, by omega⟩) :=
      fvc_reindex (fun c => (c, ())) (fvc_fin (fun c u _ => u ⟨0, by omega⟩ * u ⟨c.val + 1, by omega⟩)
        fun c => by
          have hb := fvc_binary_of (· * ·)
            (fvc_reindex (fun _ => ⟨0, by omega⟩) (fvc_input p (1 + C)))
            (fvc_reindex (fun _ => ⟨c.val + 1, by omega⟩) (fvc_input p (1 + C)))
          exact fvc_mono (by omega) hb)
    have hcomp := fvc_compose (fvc_reindex (fun j : Fin (1 + C) =>
      if h0 : j.val = 0 then Sum.inl () else Sum.inr ⟨j.val - 1, by omega⟩) hp) hmul
    refine fvc_mono (by have : C * (R + 1) + C * 1 = C * (R + 2) := (by ring); omega)
      (fvc_congr (fun w c => by simp) hcomp)
  have hisPivRow' : FVecComputable (R * (R + 3))
      (fun (w : Fin MR → ZMod p) (r : Fin R) =>
        match findFirstFin (fun i : Fin R => decide (wC w i ≠ 0)) with
        | some i => if i = r then (1 : ZMod p) else 0 | none => 0) := by
    refine fvc_reindex (fun r => (r, ())) (fvc_fin (fun r w _ =>
      match findFirstFin (fun i : Fin R => decide (wC w i ≠ 0)) with
      | some i => if i = r then (1 : ZMod p) else 0 | none => 0) fun r => ?_)
    have h01 := fvc_pair (fvc_const p MR 0) (fvc_const p MR 1)
    have hV : FVecComputable 2 (fun (_ : Fin MR → ZMod p) (i : Fin R) => if i = r then (1 : ZMod p) else 0) :=
      fvc_congr (fun _ i => by split_ifs <;> simp)
        (fvc_reindex (fun i : Fin R => if i = r then Sum.inr () else Sum.inl ()) h01)
    exact fvc_mono (by omega) (fvc_selectFirst hwC hV)
  -- Pack `(v, hasPiv, normRow, isPivRow)` as `Fin N2` and compute `stepFn`.
  let N2 := M + 1 + C + R
  let pack2 : (Fin M → ZMod p) → Fin N2 → ZMod p := fun v j =>
    if h1 : j.val < M then v ⟨j.val, h1⟩
    else if h2 : j.val = M then hasPiv v
    else if h3 : j.val < M + 1 + C then normRow v ⟨j.val - (M + 1), by omega⟩
    else isPivRow v ⟨j.val - (M + 1 + C), by have := j.isLt; dsimp only [N2] at this; omega⟩
  have hpack2 : FVecComputable (R * (C + 4) + (R + 4) + (R + 4) + C * (R + 4) + R * (R + 4)) pack2 := by
    have hall := fvc_compose hpack1
      (fvc_pair (fvc_pair (fvc_input p MR) hhasPiv') (fvc_pair hnormRow' hisPivRow'))
    have hsz : R * (C + 4) + (0 + (0 + 1 + R + 1) + (R + 3 + C * (R + 2) + R * (R + 3))) ≤
        R * (C + 4) + (R + 4) + (R + 4) + C * (R + 4) + R * (R + 4) := by
      have h1 : C * (R + 2) ≤ C * (R + 4) := Nat.mul_le_mul_left C (by omega)
      have h2 : R * (R + 3) ≤ R * (R + 4) := Nat.mul_le_mul_left R (by omega)
      omega
    refine fvc_mono hsz (fvc_congr (fun v j => ?_) (fvc_reindex (fun j : Fin N2 =>
      if h1 : j.val < M then Sum.inl (Sum.inl ⟨j.val, by omega⟩)
      else if h2 : j.val = M then Sum.inl (Sum.inr ())
      else if h3 : j.val < M + 1 + C then Sum.inr (Sum.inl ⟨j.val - (M + 1), by omega⟩)
      else Sum.inr (Sum.inr ⟨j.val - (M + 1 + C), by have := j.isLt; dsimp only [N2] at this; omega⟩)) hall))
    have hwC_eq : ∀ r : Fin R, wC (pack1 v) r = cand v r := fun r => by
      dsimp only [wC, pack1]; have hn : ¬ M + r.val < M := by omega
      simp only [hn, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    have hwM_eq : ∀ r c, wM (pack1 v) r c = v (idxMat r c) := fun r c => by
      dsimp only [wM, pack1]; have hl := (idxMat r c).isLt
      simp only [hl, ↓reduceDIte, Fin.eta]
    have hff : findFirstFin (fun i : Fin R => decide (wC (pack1 v) i ≠ 0)) = findRow v := by
      dsimp only [findRow]; congr 1; funext i; rw [hwC_eq i]
    dsimp only [pack2]
    by_cases h1 : j.val < M
    · simp only [h1, ↓reduceDIte, Sum.elim_inl, pack1]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val = M
      · simp only [h2, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr, hasPiv, hff]
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : j.val < M + 1 + C
        · simp only [h3, ↓reduceDIte, Sum.elim_inr, Sum.elim_inl, normRow, hff, hwM_eq]
        · simp only [h3, ↓reduceDIte, Sum.elim_inr, isPivRow, hff]
  have hfinal : FVecComputable (M * 6)
      (fun (u : Fin N2 → ZMod p) (i : Fin M) =>
        if h : i.val < R * C then
          let rc := finProdFinEquiv.symm ⟨i.val, h⟩
          if u ⟨M, by omega⟩ = 0 then u ⟨(idxMat rc.1 rc.2).val, by have := (idxMat rc.1 rc.2).isLt; omega⟩
          else if u ⟨M + 1 + C + rc.1.val, by omega⟩ = 0 then
            u ⟨(idxMat rc.1 rc.2).val, by have := (idxMat rc.1 rc.2).isLt; omega⟩ -
              u ⟨(idxMat rc.1 c₀).val, by have := (idxMat rc.1 c₀).isLt; omega⟩ *
              u ⟨M + 1 + rc.2.val, by omega⟩
          else u ⟨M + 1 + rc.2.val, by omega⟩
        else
          let rc := finProdFinEquiv.symm ⟨i.val - R * C, by omega⟩
          if u ⟨M, by omega⟩ = 0 then u ⟨(idxPiv rc.1 rc.2).val, by have := (idxPiv rc.1 rc.2).isLt; omega⟩
          else if u ⟨M + 1 + C + rc.1.val, by omega⟩ = 0 then
            u ⟨(idxPiv rc.1 rc.2).val, by have := (idxPiv rc.1 rc.2).isLt; omega⟩
          else if rc.2 = c₀ then 1 else 0) := by
    refine fvc_reindex (fun i => (i, ())) (fvc_fin (fun i u _ =>
      if h : i.val < R * C then
        let rc := finProdFinEquiv.symm ⟨i.val, h⟩
        if u ⟨M, by omega⟩ = 0 then u ⟨(idxMat rc.1 rc.2).val, by have := (idxMat rc.1 rc.2).isLt; omega⟩
        else if u ⟨M + 1 + C + rc.1.val, by omega⟩ = 0 then
          u ⟨(idxMat rc.1 rc.2).val, by have := (idxMat rc.1 rc.2).isLt; omega⟩ -
            u ⟨(idxMat rc.1 c₀).val, by have := (idxMat rc.1 c₀).isLt; omega⟩ *
            u ⟨M + 1 + rc.2.val, by omega⟩
        else u ⟨M + 1 + rc.2.val, by omega⟩
      else
        let rc := finProdFinEquiv.symm ⟨i.val - R * C, by omega⟩
        if u ⟨M, by omega⟩ = 0 then u ⟨(idxPiv rc.1 rc.2).val, by have := (idxPiv rc.1 rc.2).isLt; omega⟩
        else if u ⟨M + 1 + C + rc.1.val, by omega⟩ = 0 then
          u ⟨(idxPiv rc.1 rc.2).val, by have := (idxPiv rc.1 rc.2).isLt; omega⟩
        else if rc.2 = c₀ then 1 else 0) fun i => ?_)
    have proj : ∀ j : Fin N2, FVecComputable 0 (fun (u : Fin N2 → ZMod p) (_ : Unit) => u j) :=
      fun j => fvc_reindex (fun _ => j) (fvc_input p N2)
    by_cases h : i.val < R * C
    · simp only [h, ↓reduceDIte]
      set rc := finProdFinEquiv.symm ⟨i.val, h⟩
      exact fvc_mono (by omega)
        (fvc_iteZero_of (proj ⟨M, by omega⟩)
          (proj ⟨(idxMat rc.1 rc.2).val, by have := (idxMat rc.1 rc.2).isLt; omega⟩)
          (fvc_iteZero_of (proj ⟨M + 1 + C + rc.1.val, by omega⟩)
            (fvc_binary_of (· - ·)
              (proj ⟨(idxMat rc.1 rc.2).val, by have := (idxMat rc.1 rc.2).isLt; omega⟩)
              (fvc_binary_of (· * ·)
                (proj ⟨(idxMat rc.1 c₀).val, by have := (idxMat rc.1 c₀).isLt; omega⟩)
                (proj ⟨M + 1 + rc.2.val, by omega⟩)))
            (proj ⟨M + 1 + rc.2.val, by omega⟩)))
    · simp only [h, ↓reduceDIte]
      have hi_lt : i.val - R * C < R * C := by have := i.isLt; dsimp only [M] at this; omega
      set rc := finProdFinEquiv.symm ⟨i.val - R * C, hi_lt⟩
      exact fvc_mono (by omega)
        (fvc_iteZero_of (proj ⟨M, by omega⟩)
          (proj ⟨(idxPiv rc.1 rc.2).val, by have := (idxPiv rc.1 rc.2).isLt; omega⟩)
          (fvc_iteZero_of (proj ⟨M + 1 + C + rc.1.val, by omega⟩)
            (proj ⟨(idxPiv rc.1 rc.2).val, by have := (idxPiv rc.1 rc.2).isLt; omega⟩)
            (fvc_const p N2 (if rc.2 = c₀ then 1 else 0))))
  have hcomp := fvc_compose hpack2 hfinal
  have hstep_fvc : FVecComputable (gjStepFGateBound R C) stepFn := by
    refine fvc_mono (by dsimp only [gjStepFGateBound, M]; ring_nf; omega)
      (fvc_congr (fun v i => ?_) hcomp)
    dsimp only [stepFn, pack2]
    have hM : ¬ M < M := Nat.lt_irrefl M
    have h1m : ∀ r c, (idxMat r c).val < M := fun r c => (idxMat r c).isLt
    have h1p : ∀ r c, (idxPiv r c).val < M := fun r c => (idxPiv r c).isLt
    have h3 : ∀ c : Fin C, ¬ M + 1 + c.val < M := fun _ => by omega
    have h4 : ∀ c : Fin C, M + 1 + c.val ≠ M := fun _ => by omega
    have h5 : ∀ c : Fin C, M + 1 + c.val < M + 1 + C := fun c => by omega
    have h6 : ∀ r : Fin R, ¬ M + 1 + C + r.val < M := fun _ => by omega
    have h7 : ∀ r : Fin R, M + 1 + C + r.val ≠ M := fun _ => by omega
    have h8 : ∀ r : Fin R, ¬ M + 1 + C + r.val < M + 1 + C := fun _ => by omega
    by_cases h : i.val < R * C
    · simp only [h, ↓reduceDIte, hM, h1m, h3, h4, h5, h6, h7, h8, Nat.add_sub_cancel_left, Fin.eta]
    · simp only [h, ↓reduceDIte, hM, h1p, h6, h7, h8, Nat.add_sub_cancel_left, Fin.eta]
  obtain ⟨fgs, outs, hlen, hwf, houts, hev⟩ := hstep_fvc
  exact ⟨fgs, outs, hlen, hwf, houts, fun st i => (hev (packGJState st) i).trans (hstep_eq st i)⟩

/-- Explicit `FGate` upper bound for `gaussJordanKernel` on an `R × C` matrix. -/
def gaussJordanFGateBound (R C : ℕ) : ℕ :=
  C * gjStepFGateBound R C + C * (R + 4) + R * (C + 4) + C * (C + R + 8) + 20

/-- **Straight-line `FGate` compilation of `gaussJordanKernel` (`fvc_gaussJordanKernel`):**
computes `gaussJordanKernel` from flattened `R × C` entries in `≤ gaussJordanFGateBound R C` `FGate`s. -/
theorem fvc_gaussJordanKernel {p R C : ℕ} [Fact p.Prime] (hRC : R < C) :
    FVecComputable (p := p) (gaussJordanFGateBound R C)
      (fun (A : Fin (R * C) → ZMod p) (c : Fin C) =>
        gaussJordanKernel (fun r c' => A (finProdFinEquiv (r, c'))) hRC c) := by
  let M := R * C + R * C
  have hrun : ∀ (k : ℕ) (hk : k ≤ C),
      FVecComputable (1 + k * gjStepFGateBound R C)
        (fun (A : Fin (R * C) → ZMod p) (i : Fin M) =>
          packGJState (gjRun (fun r c => A (finProdFinEquiv (r, c))) k hk) i) := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine fvc_mono (by omega) (fvc_congr (fun A i => ?_)
          (fvc_reindex (fun i : Fin M => if h : i.val < R * C then Sum.inl ⟨i.val, h⟩ else Sum.inr ())
            (fvc_pair (fvc_input p (R * C)) (fvc_const p (R * C) 0))))
        dsimp only [packGJState, gjRun]
        by_cases h : i.val < R * C
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
    | succ k ih =>
        intro hk
        obtain ⟨fgsP, outsP, hlP, hwfP, hoP, hevP⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨fgsS, outsS, hlS, hwfS, hoS, hevS⟩ := fvc_gjStep (p := p) (R := R) ⟨k, hk⟩
        let σ : ℕ → ℕ := fun idx =>
          if h : idx < M then outsP ⟨idx, h⟩ else R * C + fgsP.length + (idx - M)
        refine ⟨fgsP ++ fgsS.map (remapFGate σ), fun i => σ (outsS i), ?_,
          fgatesWF_append_remap hwfP hwfS outsP hoP, ?_, fun A i => ?_⟩
        · simp only [List.length_append, List.length_map]
          have : (k + 1) * gjStepFGateBound R C = k * gjStepFGateBound R C + gjStepFGateBound R C := by ring
          omega
        · intro i; dsimp only [σ]
          have hi := hoS i
          by_cases h : outsS i < M
          · simp only [h, ↓reduceDIte, List.length_append, List.length_map]; have := hoP ⟨_, h⟩; omega
          · simp only [h, ↓reduceDIte, List.length_append, List.length_map]; omega
        · rw [evalFGates_append]
          set st := gjRun (fun r c => A (finProdFinEquiv (r, c))) k (Nat.le_of_succ_le hk)
          have hinv := evalFGates_remap_inv outsP hoP fgsS 0
            (evalFGates fgsP ((List.finRange (R * C)).map A))
            ((List.finRange M).map (packGJState st))
            (by rw [evalFGates_length]; simp) (by simp)
            (fun j hj => by
              have hlt : j < M := by omega
              dsimp only [σ]; simp only [hlt, ↓reduceDIte]
              rw [hevP A ⟨j, hlt⟩, getD_eq_getElem_of_lt _ _ _ (by simp; exact hlt)]
              simp only [List.getElem_map, List.getElem_finRange]; rfl)
            (by simpa using hwfS) (outsS i) (by simpa using hoS i)
          exact hinv.trans (hevS st i)
  let idxMat : Fin R → Fin C → Fin M := fun r c =>
    ⟨(finProdFinEquiv (r, c)).val, by have := (finProdFinEquiv (r, c)).isLt; omega⟩
  let idxPiv : Fin R → Fin C → Fin M := fun r c =>
    ⟨R * C + (finProdFinEquiv (r, c)).val, by have := (finProdFinEquiv (r, c)).isLt; omega⟩
  let isFreeInd : (Fin M → ZMod p) → Fin C → ZMod p := fun u c =>
    if (match findFirstFin (fun r : Fin R => decide (u (idxPiv r c) ≠ 0)) with
        | some _ => (1 : ZMod p) | none => 0) = 0 then 1 else 0
  let findFree : (Fin M → ZMod p) → Option (Fin C) := fun u =>
    findFirstFin fun c : Fin C => decide (isFreeInd u c ≠ 0)
  let freeVal : (Fin M → ZMod p) → Fin R → ZMod p := fun u r =>
    match findFree u with | some cF => u (idxMat r cF) | none => 0
  let extractFn : (Fin M → ZMod p) → Fin C → ZMod p := fun u c =>
    if (match findFree u with | some cF => if cF = c then (1 : ZMod p) else 0 | none => 0) = 0 then
      -(match findFirstFin (fun r : Fin R => decide (u (idxPiv r c) ≠ 0)) with
        | some r => freeVal u r | none => 0)
    else 1
  have hextract_eq : ∀ (A : Fin (R * C) → ZMod p) (c : Fin C),
      extractFn (packGJState (gjRun (fun r c' => A (finProdFinEquiv (r, c'))) C (le_refl C))) c =
        gaussJordanKernel (fun r c' => A (finProdFinEquiv (r, c'))) hRC c := by
    intro A c
    set st := gjRun (fun r c' => A (finProdFinEquiv (r, c'))) C (le_refl C)
    have hrow_pred : ∀ c' : Fin C,
        (fun r : Fin R => decide (packGJState st (idxPiv r c') ≠ 0)) =
        (fun r : Fin R => decide (st.pivOfRow r = some c')) := by
      intro c'; funext r; dsimp only [idxPiv]; rw [packGJState_piv]
      by_cases h : st.pivOfRow r = some c' <;> simp [h]
    have hff : findFree (packGJState st) =
        findFirstFin (fun c' : Fin C =>
          (findFirstFin fun r : Fin R => decide (st.pivOfRow r = some c')).isNone) := by
      dsimp only [findFree]; congr 1; funext c'
      simp only [isFreeInd, hrow_pred c']
      cases findFirstFin (fun r : Fin R => decide (st.pivOfRow r = some c')) <;> simp
    dsimp only [extractFn, gaussJordanKernel]
    rw [hff, hrow_pred c]
    cases hfc : findFirstFin (fun c' : Fin C =>
        (findFirstFin fun r : Fin R => decide (st.pivOfRow r = some c')).isNone) with
    | none =>
        simp only [↓reduceIte, freeVal, hff, hfc]
        cases findFirstFin (fun r : Fin R => decide (st.pivOfRow r = some c)) <;> simp
    | some cFree =>
        by_cases hcc : c = cFree
        · subst hcc; simp
        · have hne : cFree ≠ c := Ne.symm hcc
          simp only [hne, ↓reduceIte, hcc, freeVal, hff, hfc]
          cases findFirstFin (fun r : Fin R => decide (st.pivOfRow r = some c)) with
          | none => simp
          | some r => dsimp only [idxMat]; rw [packGJState_mat]
  have hisFree : FVecComputable (C * (R + 4)) isFreeInd := by
    refine fvc_reindex (fun c => (c, ())) (fvc_fin (fun c u _ => isFreeInd u c) fun c => ?_)
    have hsel := fvc_selectFirst (fvc_reindex (fun r => idxPiv r c) (fvc_input p M))
      (fvc_reindex (fun _ : Fin R => ()) (fvc_const p M 1))
    exact fvc_mono (by omega) (fvc_unary_of (fun x => if x = 0 then 1 else 0) hsel)
  let MC := M + C
  have hpackMC : FVecComputable (C * (R + 4))
      (fun (u : Fin M → ZMod p) (j : Fin MC) =>
        if h : j.val < M then u ⟨j.val, h⟩ else isFreeInd u ⟨j.val - M, by omega⟩) := by
    refine fvc_mono (by omega) (fvc_congr (fun u j => ?_)
      (fvc_reindex (fun j : Fin MC => if h : j.val < M then Sum.inl ⟨j.val, h⟩
        else Sum.inr ⟨j.val - M, by omega⟩) (fvc_pair (fvc_input p M) hisFree)))
    by_cases h : j.val < M <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
  have hwF : FVecComputable 0 (fun (w : Fin MC → ZMod p) (c : Fin C) => w ⟨M + c.val, by omega⟩) :=
    fvc_reindex (fun c : Fin C => ⟨M + c.val, by omega⟩) (fvc_input p MC)
  have hfreeVal' : FVecComputable (R * (C + 4))
      (fun (w : Fin MC → ZMod p) (r : Fin R) =>
        match findFirstFin (fun c : Fin C => decide (w ⟨M + c.val, by omega⟩ ≠ 0)) with
        | some cF => w ⟨(idxMat r cF).val, by have := (idxMat r cF).isLt; omega⟩
        | none => 0) :=
    fvc_reindex (fun r => (r, ())) (fvc_fin (fun r w _ =>
      match findFirstFin (fun c : Fin C => decide (w ⟨M + c.val, by omega⟩ ≠ 0)) with
      | some cF => w ⟨(idxMat r cF).val, by have := (idxMat r cF).isLt; omega⟩
      | none => 0) fun r => by
        have hs := fvc_selectFirst hwF
          (fvc_reindex (fun c : Fin C => ⟨(idxMat r c).val, by have := (idxMat r c).isLt; dsimp only [MC]; omega⟩)
            (fvc_input p MC))
        exact fvc_mono (by omega) hs)
  let MCR := MC + R
  have hpackMCR : FVecComputable (R * (C + 4))
      (fun (w : Fin MC → ZMod p) (j : Fin MCR) =>
        if h : j.val < MC then w ⟨j.val, h⟩
        else match findFirstFin (fun c : Fin C => decide (w ⟨M + c.val, by omega⟩ ≠ 0)) with
          | some cF => w ⟨(idxMat ⟨j.val - MC, by omega⟩ cF).val,
              by have := (idxMat ⟨j.val - MC, by omega⟩ cF).isLt; omega⟩
          | none => 0) := by
    refine fvc_mono (by omega) (fvc_congr (fun w j => ?_)
      (fvc_reindex (fun j : Fin MCR => if h : j.val < MC then Sum.inl ⟨j.val, h⟩
        else Sum.inr ⟨j.val - MC, by omega⟩) (fvc_pair (fvc_input p MC) hfreeVal')))
    by_cases h : j.val < MC <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
  have hextract_stage : FVecComputable (C * (C + R + 8))
      (fun (z : Fin MCR → ZMod p) (c : Fin C) =>
        if (match findFirstFin (fun c' : Fin C => decide (z ⟨M + c'.val, by omega⟩ ≠ 0)) with
            | some cF => if cF = c then (1 : ZMod p) else 0 | none => 0) = 0 then
          -(match findFirstFin (fun r : Fin R =>
              decide (z ⟨(idxPiv r c).val, by have := (idxPiv r c).isLt; omega⟩ ≠ 0)) with
            | some r => z ⟨MC + r.val, by omega⟩ | none => 0)
        else 1) := by
    refine fvc_reindex (fun c => (c, ())) (fvc_fin (fun c (z : Fin MCR → ZMod p) _ =>
      if (match findFirstFin (fun c' : Fin C => decide (z ⟨M + c'.val, by omega⟩ ≠ 0)) with
          | some cF => if cF = c then (1 : ZMod p) else 0 | none => 0) = 0 then
        -(match findFirstFin (fun r : Fin R =>
            decide (z ⟨(idxPiv r c).val, by have := (idxPiv r c).isLt; omega⟩ ≠ 0)) with
          | some r => z ⟨MC + r.val, by omega⟩ | none => 0)
      else 1) fun c => ?_)
    have h01 := fvc_pair (fvc_const p MCR 0) (fvc_const p MCR 1)
    have hV : FVecComputable 2 (fun (_ : Fin MCR → ZMod p) (c' : Fin C) => if c' = c then (1 : ZMod p) else 0) :=
      fvc_congr (fun _ c' => by split_ifs <;> simp)
        (fvc_reindex (fun c' : Fin C => if c' = c then Sum.inr () else Sum.inl ()) h01)
    have h1 := fvc_selectFirst (fvc_reindex (fun c' : Fin C => ⟨M + c'.val, by omega⟩) (fvc_input p MCR)) hV
    have h2 := fvc_unary_of (- ·) (fvc_selectFirst
      (fvc_reindex (fun r : Fin R => ⟨(idxPiv r c).val, by have := (idxPiv r c).isLt; omega⟩) (fvc_input p MCR))
      (fvc_reindex (fun r : Fin R => ⟨MC + r.val, by omega⟩) (fvc_input p MCR)))
    exact fvc_mono (by omega) (fvc_iteZero_of h1 h2 (fvc_const p MCR 1))
  have hextract_fvc : FVecComputable (C * (R + 4) + R * (C + 4) + C * (C + R + 8)) extractFn := by
    refine fvc_mono (by omega) (fvc_congr (fun u c => ?_)
      (fvc_compose (fvc_compose hpackMC hpackMCR) hextract_stage))
    have h1 : ∀ c' : Fin C, M + c'.val < MC := fun c' => by omega
    have h4 : ∀ c' : Fin C, ¬ M + c'.val < M := fun c' => by omega
    have hl1 : ∀ r : Fin R, (idxPiv r c).val < M := fun r => (idxPiv r c).isLt
    have hl2 : ∀ r : Fin R, (idxPiv r c).val < MC := fun r => by have := hl1 r; omega
    dsimp only [extractFn, findFree, freeVal]
    simp only [h1, h4, hl1, hl2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    congr 1; congr 1
    cases findFirstFin (fun r : Fin R => decide (u (idxPiv r c) ≠ 0)) with
    | none => rfl
    | some r =>
        have hnr : ¬ MC + r.val < MC := by omega
        simp only [hnr, ↓reduceDIte]
        cases findFirstFin (fun c' : Fin C => decide (isFreeInd u c' ≠ 0)) with
        | none => rfl
        | some cF => have hm := (idxMat r cF).isLt; simp only [hm, ↓reduceDIte]
  have hfull := fvc_compose (hrun C (le_refl C)) hextract_fvc
  exact fvc_mono (by dsimp only [gaussJordanFGateBound]; omega) (fvc_congr hextract_eq hfull)

/-- Explicit `FGate` upper bound for `henselEvalZero` on a `Y`-degree `≤ L` bivariate polynomial
lifting a univariate root of degree `≤ d`. -/
def henselFGateBound (L d : ℕ) : ℕ :=
  (d + 1) + d * ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10) + 2 * (d + 1) + 5

/-- Reconstruct a bivariate polynomial `P` of `Y`-degree `≤ L` and `X`-degree `≤ d` from its
flattened coefficient array `v : Fin ((L + 1) * (d + 1)) → ZMod p`. -/
noncomputable def polyOfGridCoeffs {p : ℕ} [Fact p.Prime] (L d : ℕ)
    (v : Fin ((L + 1) * (d + 1)) → ZMod p) : Polynomial (Polynomial (ZMod p)) :=
  ∑ j : Fin (L + 1), Polynomial.monomial j.val
    (∑ t : Fin (d + 1), Polynomial.monomial t.val (v (finProdFinEquiv (j, t))))

private theorem coeff_polyOfGridCoeffs {p L d : ℕ} [Fact p.Prime]
    (v : Fin ((L + 1) * (d + 1)) → ZMod p) (j t : ℕ) :
    ((polyOfGridCoeffs L d v).coeff j).coeff t =
      if h : j < L + 1 ∧ t < d + 1 then v (finProdFinEquiv (⟨j, h.1⟩, ⟨t, h.2⟩)) else 0 := by
  dsimp only [polyOfGridCoeffs]
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < L + 1
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Polynomial.finsetSum_coeff]
      by_cases ht : t < d + 1
      · rw [Finset.sum_eq_single ⟨t, ht⟩]
        · simp only [↓reduceIte, hj, ht, and_self, ↓reduceDIte]
        · intro t' _ hne
          have hv : t'.val ≠ t := fun h => hne (Fin.ext h)
          exact ite_eq_right_iff.mpr fun h => absurd h hv
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ht, and_false, ↓reduceDIte]
        refine Finset.sum_eq_zero fun t' _ => ?_
        have hv : t'.val ≠ t := by omega
        exact ite_eq_right_iff.mpr fun h => absurd h hv
    · intro j' _ hne
      have hv : j'.val ≠ j := fun h => hne (Fin.ext h)
      rw [Polynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun h => absurd h hv
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, false_and, ↓reduceDIte]
    have h0 : (∑ x : Fin (L + 1), (Polynomial.monomial x.val
        (∑ t : Fin (d + 1), Polynomial.monomial t.val (v (finProdFinEquiv (x, t))))).coeff j) = 0 := by
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hv : j'.val ≠ j := by omega
      rw [Polynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun h => absurd h hv
    rw [h0, Polynomial.coeff_zero]

/-- Helper: truncated polynomial multiplication coefficient formula for `t ≤ d`. -/
private theorem coeff_mul_trunc {F : Type*} [CommSemiring F] (P Q : F[X]) {d t : ℕ} (ht : t ≤ d) :
    (P * Q).coeff t =
      ∑ u : Fin (d + 1), if u.val ≤ t then P.coeff u.val * Q.coeff (t - u.val) else 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
  rw [← Finset.sum_filter]
  have heq : (Finset.univ : Finset (Fin (d + 1))).filter (fun u => u.val ≤ t) =
      (Finset.range (t + 1)).attach.map
        ⟨fun u => ⟨u.1, by have := Finset.mem_range.mp u.2; omega⟩,
         fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hu; exact ⟨u.val, by omega, Fin.ext rfl⟩
    · rintro ⟨a, ha, hEq⟩
      have hv : a = u.val := congrArg Fin.val hEq
      omega
  rw [heq, Finset.sum_map]
  exact (Finset.sum_attach (Finset.range (t + 1)) (fun a => P.coeff a * Q.coeff (t - a))).symm

/-- Helper: `henselPoly P a invD k` depends only on `P`'s coefficients `(j, t)` with `j ≤ L` and
`t ≤ d`, whenever `k ≤ d` and `∀ j > L, P.coeff j = 0`. -/
theorem henselPoly_eq_of_grid {p L d : ℕ} [Fact p.Prime] (P : Polynomial (Polynomial (ZMod p)))
    (hL : ∀ j > L, P.coeff j = 0) (a invD : ZMod p) (k : ℕ) (hk : k ≤ d) :
    let v : Fin ((L + 1) * (d + 1)) → ZMod p := fun idx =>
      let jt := finProdFinEquiv.symm idx; (P.coeff jt.1.val).coeff jt.2.val
    henselPoly P a invD k = henselPoly (polyOfGridCoeffs L d v) a invD k := by
  intro v
  have hQ_coeff : ∀ j t, t ≤ d → ((polyOfGridCoeffs L d v).coeff j).coeff t = (P.coeff j).coeff t := by
    intro j t ht
    rw [coeff_polyOfGridCoeffs]
    by_cases hj : j < L + 1
    · have ht' : t < d + 1 := by omega
      simp only [hj, ht', and_self, ↓reduceDIte, v, Equiv.symm_apply_apply]
    · simp only [hj, false_and, ↓reduceDIte]
      rw [hL j (by omega), Polynomial.coeff_zero]
  have heval_coeff : ∀ (h : Polynomial (ZMod p)) (t : ℕ), t ≤ d →
      (P.eval h).coeff t = ((polyOfGridCoeffs L d v).eval h).coeff t := by
    intro h t ht
    have hP_eq : P.eval h = ∑ j : Fin (L + 1), P.coeff j.val * h ^ j.val := by
      rw [Polynomial.eval_eq_sum_range' (n := L + 1) (by
        by_cases h0 : P = 0
        · simp [h0]
        · have hnd : P.natDegree ≤ L := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hL
          omega)]
      exact (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * h ^ j) (L + 1)).symm
    have hQ_eq : (polyOfGridCoeffs L d v).eval h =
        ∑ j : Fin (L + 1), (polyOfGridCoeffs L d v).coeff j.val * h ^ j.val := by
      rw [Polynomial.eval_eq_sum_range' (n := L + 1) (by
        by_cases h0 : polyOfGridCoeffs L d v = 0
        · simp [h0]
        · have hnd : (polyOfGridCoeffs L d v).natDegree ≤ L := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
            ext u; rw [coeff_polyOfGridCoeffs]; have hn : ¬ j < L + 1 := by omega
            simp only [hn, false_and, ↓reduceDIte, Polynomial.coeff_zero]
          omega)]
      exact (Fin.sum_univ_eq_sum_range (fun j => (polyOfGridCoeffs L d v).coeff j * h ^ j) (L + 1)).symm
    rw [hP_eq, hQ_eq, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul_trunc _ _ ht, coeff_mul_trunc _ _ ht]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u.val ≤ t
    · simp only [hu, ↓reduceIte, hQ_coeff j.val u.val (by omega)]
    · simp only [hu, ↓reduceIte]
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [henselPoly, ih (Nat.le_of_succ_le hk), heval_coeff _ (k + 1) hk]

/-- **Straight-line `FGate` compilation of `henselEvalZero` (`fvc_henselEvalZero`):**
given the `(L + 1) * (d + 1)` grid coefficients of `P` and `invD`, computes
`(henselPoly (polyOfGridCoeffs L d grid) a invD d).eval (-s)` in `≤ henselFGateBound L d` `FGate`s. -/
theorem fvc_henselEvalZero {p L d : ℕ} [Fact p.Prime] (s a : ZMod p) :
    let K := (L + 1) * (d + 1) + 1
    FVecComputable (p := p) (henselFGateBound L d)
      (fun (v : Fin K → ZMod p) (_ : Unit) =>
        let grid : Fin ((L + 1) * (d + 1)) → ZMod p := fun i => v ⟨i.val, by omega⟩
        let invD : ZMod p := v ⟨(L + 1) * (d + 1), by omega⟩
        (henselPoly (polyOfGridCoeffs L d grid) a invD d).eval (-s)) := by
  intro K
  let gridOf : (Fin K → ZMod p) → Fin ((L + 1) * (d + 1)) → ZMod p := fun v i => v ⟨i.val, by omega⟩
  let invDOf : (Fin K → ZMod p) → ZMod p := fun v => v ⟨(L + 1) * (d + 1), by omega⟩
  -- Truncated polynomial convolution step: given `(A, B) : Fin (d+1) × Fin (d+1)`, outputs `A * B` coeffs `0..d`.
  have hconv : FVecComputable ((d + 1) * (2 * d + 5))
      (fun (ab : Fin ((d + 1) + (d + 1)) → ZMod p) (t : Fin (d + 1)) =>
        ∑ u : Fin (d + 1), if u.val ≤ t.val then
          ab ⟨u.val, by omega⟩ * ab ⟨(d + 1) + (t.val - u.val), by omega⟩ else 0) := by
    refine fvc_reindex (fun t => (t, ())) (fvc_fin (fun t ab _ =>
      ∑ u : Fin (d + 1), if u.val ≤ t.val then
        ab ⟨u.val, by omega⟩ * ab ⟨(d + 1) + (t.val - u.val), by omega⟩ else 0) fun t => ?_)
    have hterms : FVecComputable ((d + 1) * 1)
        (fun (ab : Fin ((d + 1) + (d + 1)) → ZMod p) (u : Fin (d + 1)) =>
          if u.val ≤ t.val then ab ⟨u.val, by omega⟩ * ab ⟨(d + 1) + (t.val - u.val), by omega⟩ else 0) := by
      refine fvc_reindex (fun u => (u, ())) (fvc_fin (fun u ab _ =>
        if u.val ≤ t.val then ab ⟨u.val, by omega⟩ * ab ⟨(d + 1) + (t.val - u.val), by omega⟩ else 0)
        fun u => ?_)
      by_cases hu : u.val ≤ t.val
      · simp only [hu, ↓reduceIte]
        have hb := fvc_binary_of (· * ·)
          (fvc_reindex (fun _ => ⟨u.val, by omega⟩) (fvc_input p ((d + 1) + (d + 1))))
          (fvc_reindex (fun _ => ⟨(d + 1) + (t.val - u.val), by omega⟩)
            (fvc_input p ((d + 1) + (d + 1))))
        exact fvc_mono (by omega) hb
      · simp only [hu, ↓reduceIte]; exact fvc_const p ((d + 1) + (d + 1)) 0
    exact fvc_mono (by omega) (fvc_sum_of hterms)
  -- By induction on `step ≤ d`, compute the `d + 1` coefficients of `henselPoly ... step`.
  have hstep_fvc : ∀ (step : ℕ), step ≤ d →
      FVecComputable ((d + 1) + step * ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10))
        (fun (v : Fin K → ZMod p) (t : Fin (d + 1)) =>
          (henselPoly (polyOfGridCoeffs L d (gridOf v)) a (invDOf v) step).coeff t.val) := by
    intro step
    induction step with
    | zero =>
        intro _
        have h0 : FVecComputable ((d + 1) * 1)
            (fun (v : Fin K → ZMod p) (t : Fin (d + 1)) =>
              (henselPoly (polyOfGridCoeffs L d (gridOf v)) a (invDOf v) 0).coeff t.val) := by
          refine fvc_reindex (fun t => (t, ())) (fvc_fin (fun t v _ =>
            (henselPoly (polyOfGridCoeffs L d (gridOf v)) a (invDOf v) 0).coeff t.val) fun t => ?_)
          refine fvc_congr (fun v _ => ?_) (fvc_const p K (if t.val = 0 then a else 0))
          simp [henselPoly, Polynomial.coeff_C]
        exact fvc_mono (by omega) h0
    | succ step ih =>
        intro hstep
        have hprev := ih (Nat.le_of_succ_le hstep)
        let KD := K + (d + 1)
        let polyOfPrev : (Fin KD → ZMod p) → Polynomial (ZMod p) := fun w =>
          ∑ t : Fin (d + 1), Polynomial.monomial t.val (w ⟨K + t.val, by omega⟩)
        have hpolyOfPrev_coeff : ∀ (w : Fin KD → ZMod p) (t : ℕ),
            (polyOfPrev w).coeff t = if h : t < d + 1 then w ⟨K + t, by omega⟩ else 0 := by
          intro w t; dsimp only [polyOfPrev]; rw [Polynomial.finsetSum_coeff]
          by_cases ht : t < d + 1
          · rw [Finset.sum_eq_single ⟨t, ht⟩]
            · simp only [Polynomial.coeff_monomial, ↓reduceIte, ht, ↓reduceDIte]
            · intro t' _ hne; have hv : t'.val ≠ t := fun h => hne (Fin.ext h)
              rw [Polynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun h => absurd h hv
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [ht, ↓reduceDIte]
            refine Finset.sum_eq_zero fun t' _ => ?_
            have hv : t'.val ≠ t := by omega
            rw [Polynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun h => absurd h hv
        have hpow_all : ∀ j : ℕ,
            FVecComputable ((j + 1) * ((d + 1) * (2 * d + 5)))
              (fun (w : Fin KD → ZMod p) (q : Fin (j + 1) × Fin (d + 1)) =>
                ((polyOfPrev w) ^ q.1.val).coeff q.2.val) := by
          intro j
          induction j with
          | zero =>
              have hc : FVecComputable ((d + 1) * 1)
                  (fun (w : Fin KD → ZMod p) (q : Fin 1 × Fin (d + 1)) =>
                    ((polyOfPrev w) ^ q.1.val).coeff q.2.val) := by
                have hc' : FVecComputable ((d + 1) * 1)
                    (fun (w : Fin KD → ZMod p) (q : Fin (d + 1) × Unit) =>
                      ((polyOfPrev w) ^ (0 : ℕ)).coeff q.1.val) :=
                  fvc_fin (fun t w _ => ((polyOfPrev w) ^ (0 : ℕ)).coeff t.val) fun t =>
                    fvc_congr (fun _ _ => by simp [Polynomial.coeff_one])
                      (fvc_const p KD (if t.val = 0 then 1 else 0))
                refine fvc_congr (fun w q => ?_)
                  (fvc_reindex (fun q : Fin 1 × Fin (d + 1) => (q.2, ())) hc')
                have h0 : q.1.val = 0 := by omega
                rw [h0]
              have hle : (d + 1) * 1 ≤ (0 + 1) * ((d + 1) * (2 * d + 5)) := by
                have := Nat.mul_le_mul_left (d + 1) (by omega : 1 ≤ 2 * d + 5); omega
              exact fvc_mono hle hc
          | succ j ihj =>
              let Np := (j + 1) * (d + 1) + (d + 1)
              have hnext : FVecComputable ((d + 1) * (2 * d + 5))
                  (fun (u : Fin Np → ZMod p) (t : Fin (d + 1)) =>
                    ∑ i : Fin (d + 1), if i.val ≤ t.val then
                      u ⟨j * (d + 1) + i.val, by have := i.isLt; dsimp only [Np]; nlinarith⟩ *
                        u ⟨(j + 1) * (d + 1) + (t.val - i.val), by dsimp only [Np]; omega⟩
                    else 0) := by
                refine fvc_mono (by omega) (fvc_congr (fun u t => ?_)
                  (fvc_compose (fvc_reindex (fun idx : Fin ((d + 1) + (d + 1)) =>
                    if h : idx.val < d + 1 then ⟨j * (d + 1) + idx.val, by dsimp only [Np]; nlinarith⟩
                    else ⟨(j + 1) * (d + 1) + (idx.val - (d + 1)), by dsimp only [Np]; omega⟩)
                    (fvc_input p Np)) hconv))
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i.val ≤ t.val
                · simp only [hi, ↓reduceIte, i.isLt, ↓reduceDIte]
                  have hn : ¬ d + 1 + (t.val - i.val) < d + 1 := by omega
                  simp only [hn, ↓reduceDIte, Nat.add_sub_cancel_left]
                · simp only [hi, ↓reduceIte]
              have hpair := fvc_pair ihj
                (fvc_reindex (fun t : Fin (d + 1) => ⟨K + t.val, by omega⟩) (fvc_input p KD))
              have hpackP : FVecComputable ((j + 1) * ((d + 1) * (2 * d + 5)))
                  (fun (w : Fin KD → ZMod p) (idx : Fin Np) =>
                    if h : idx.val < (j + 1) * (d + 1) then
                      let jt : Fin (j + 1) × Fin (d + 1) := finProdFinEquiv.symm ⟨idx.val, h⟩
                      ((polyOfPrev w) ^ jt.1.val).coeff jt.2.val
                    else w ⟨K + (idx.val - (j + 1) * (d + 1)), by dsimp only [Np, KD]; omega⟩) := by
                refine fvc_mono (by omega) (fvc_congr (fun w idx => ?_)
                  (fvc_reindex (fun idx : Fin Np =>
                    if h : idx.val < (j + 1) * (d + 1) then
                      Sum.inl (finProdFinEquiv.symm ⟨idx.val, h⟩)
                    else Sum.inr ⟨idx.val - (j + 1) * (d + 1), by dsimp only [Np]; omega⟩) hpair))
                by_cases h : idx.val < (j + 1) * (d + 1) <;>
                  simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
              have hboth := fvc_compose hpackP (fvc_pair (fvc_input p Np) hnext)
              have hsz : (j + 1) * ((d + 1) * (2 * d + 5)) + (0 + (d + 1) * (2 * d + 5)) =
                  (j + 1 + 1) * ((d + 1) * (2 * d + 5)) := by ring
              rw [hsz] at hboth
              refine fvc_congr (fun w q => ?_) (fvc_reindex (fun q : Fin (j + 2) × Fin (d + 1) =>
                if h : q.1.val < j + 1 then
                  Sum.inl ⟨(finProdFinEquiv (⟨q.1.val, h⟩, q.2)).val,
                    by have := (finProdFinEquiv (⟨q.1.val, h⟩, q.2)).isLt; dsimp only [Np]; omega⟩
                else Sum.inr q.2) hboth)
              by_cases h : q.1.val < j + 1
              · simp only [h, ↓reduceDIte, Sum.elim_inl]
                have hlt : (finProdFinEquiv ((⟨q.1.val, h⟩ : Fin (j + 1)), q.2)).val < (j + 1) * (d + 1) :=
                  (finProdFinEquiv ((⟨q.1.val, h⟩ : Fin (j + 1)), q.2)).isLt
                simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
              · simp only [h, ↓reduceDIte, Sum.elim_inr]
                have hqeq : q.1.val = j + 1 := by omega
                rw [hqeq, pow_succ, coeff_mul_trunc _ _ (Nat.le_of_lt_succ q.2.isLt)]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i.val ≤ q.2.val
                · simp only [hi, ↓reduceIte]
                  have hlt1 : j * (d + 1) + i.val < (j + 1) * (d + 1) := by have := i.isLt; nlinarith
                  have hnot2 : ¬ (j + 1) * (d + 1) + (q.2.val - i.val) < (j + 1) * (d + 1) := by omega
                  have heqv : finProdFinEquiv.symm ⟨j * (d + 1) + i.val, hlt1⟩ =
                      (⟨j, Nat.lt_succ_self j⟩, i) := by
                    apply finProdFinEquiv.injective
                    rw [Equiv.apply_symm_apply]
                    apply Fin.ext; simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
                  simp only [hlt1, hnot2, ↓reduceDIte, heqv, Nat.add_sub_cancel_left]
                  rw [hpolyOfPrev_coeff]; have hsub : q.2.val - i.val < d + 1 := by omega
                  simp only [hsub, ↓reduceDIte]
                · simp only [hi, ↓reduceIte]
        let Nq := KD + (L + 1) * (d + 1)
        have hpackQ : FVecComputable ((L + 1) * ((d + 1) * (2 * d + 5)))
            (fun (w : Fin KD → ZMod p) (idx : Fin Nq) =>
              if h : idx.val < KD then w ⟨idx.val, h⟩
              else
                let jt : Fin (L + 1) × Fin (d + 1) := finProdFinEquiv.symm ⟨idx.val - KD, by dsimp only [Nq]; omega⟩
                ((polyOfPrev w) ^ jt.1.val).coeff jt.2.val) := by
          refine fvc_mono (by omega) (fvc_congr (fun w idx => ?_)
            (fvc_reindex (fun idx : Fin Nq =>
              if h : idx.val < KD then Sum.inl ⟨idx.val, h⟩
              else Sum.inr (finProdFinEquiv.symm ⟨idx.val - KD, by dsimp only [Nq]; omega⟩))
              (fvc_pair (fvc_input p KD) (hpow_all L))))
          by_cases h : idx.val < KD <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
        let idxGrid : Fin (L + 1) → Fin (d + 1) → Fin Nq := fun j u =>
          ⟨(finProdFinEquiv (j, u)).val, by have := (finProdFinEquiv (j, u)).isLt; dsimp only [Nq, KD, K]; omega⟩
        let idxPow : Fin (L + 1) → Fin (d + 1) → Fin Nq := fun j u =>
          ⟨KD + (finProdFinEquiv (j, u)).val, by have := (finProdFinEquiv (j, u)).isLt; dsimp only [Nq]; omega⟩
        let idxInvD : Fin Nq := ⟨(L + 1) * (d + 1), by dsimp only [Nq, KD, K]; omega⟩
        have heval_c : FVecComputable ((L + 1) * (2 * d + 5) + 4)
            (fun (z : Fin Nq → ZMod p) (_ : Unit) =>
              -(z idxInvD *
                ∑ j : Fin (L + 1), ∑ u : Fin (d + 1),
                  if u.val ≤ step + 1 then
                    z (idxGrid j u) * z (idxPow j ⟨step + 1 - u.val, by omega⟩)
                  else 0)) := by
          have hrow : FVecComputable ((L + 1) * (2 * d + 3))
              (fun (z : Fin Nq → ZMod p) (j : Fin (L + 1)) =>
                ∑ u : Fin (d + 1),
                  if u.val ≤ step + 1 then
                    z (idxGrid j u) * z (idxPow j ⟨step + 1 - u.val, by omega⟩)
                  else 0) := by
            refine fvc_reindex (fun j => (j, ())) (fvc_fin (fun j z _ =>
              ∑ u : Fin (d + 1),
                if u.val ≤ step + 1 then
                  z (idxGrid j u) * z (idxPow j ⟨step + 1 - u.val, by omega⟩)
                else 0) fun j => ?_)
            have hterms : FVecComputable ((d + 1) * 1)
                (fun (z : Fin Nq → ZMod p) (u : Fin (d + 1)) =>
                  if u.val ≤ step + 1 then
                    z (idxGrid j u) * z (idxPow j ⟨step + 1 - u.val, by omega⟩)
                  else 0) := by
              refine fvc_reindex (fun u => (u, ())) (fvc_fin (fun u z _ =>
                if u.val ≤ step + 1 then
                  z (idxGrid j u) * z (idxPow j ⟨step + 1 - u.val, by omega⟩)
                else 0) fun u => ?_)
              by_cases hu : u.val ≤ step + 1
              · simp only [hu, ↓reduceIte]
                have hb := fvc_binary_of (· * ·)
                  (fvc_reindex (fun _ => idxGrid j u) (fvc_input p Nq))
                  (fvc_reindex (fun _ => idxPow j ⟨step + 1 - u.val, by omega⟩) (fvc_input p Nq))
                exact fvc_mono (by omega) hb
              · simp only [hu, ↓reduceIte]; exact fvc_const p Nq 0
            exact fvc_mono (by omega) (fvc_sum_of hterms)
          have htot := fvc_unary_of (- ·) (fvc_binary_of (· * ·)
            (fvc_reindex (fun _ => idxInvD) (fvc_input p Nq)) (fvc_sum_of hrow))
          refine fvc_mono ?_ htot
          have : (L + 1) * (2 * d + 3) + (L + 1) = (L + 1) * (2 * d + 4) := by ring
          have : (L + 1) * (2 * d + 4) ≤ (L + 1) * (2 * d + 5) := Nat.mul_le_mul_left _ (by omega)
          omega
        have hpackKD : FVecComputable
            ((d + 1) + step * ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10))
            (fun (v : Fin K → ZMod p) (j : Fin KD) =>
              if h : j.val < K then v ⟨j.val, h⟩
              else (henselPoly (polyOfGridCoeffs L d (gridOf v)) a (invDOf v) step).coeff (j.val - K)) := by
          refine fvc_mono (by omega) (fvc_congr (fun v j => ?_)
            (fvc_reindex (fun j : Fin KD => if h : j.val < K then Sum.inl ⟨j.val, h⟩
              else Sum.inr ⟨j.val - K, by dsimp only [KD]; omega⟩) (fvc_pair (fvc_input p K) hprev)))
          by_cases h : j.val < K <;> simp only [h, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
        have hstep_out := fvc_compose hpackKD
          (fvc_compose hpackQ (fvc_pair (fvc_input p Nq) heval_c))
        have hstep_reindex := fvc_reindex (fun t : Fin (d + 1) =>
          if t.val = step + 1 then Sum.inr () else Sum.inl ⟨K + t.val, by dsimp only [Nq, KD]; omega⟩)
          hstep_out
        have hsz : (d + 1) + step * ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10) +
            ((L + 1) * ((d + 1) * (2 * d + 5)) + (0 + ((L + 1) * (2 * d + 5) + 4))) ≤
            (d + 1) + (step + 1) * ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10) := by
          have : (step + 1) * ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10) =
              step * ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10) +
              ((L + 1) * (d + 1) * (2 * d + 5) + (L + 1) * (2 * d + 5) + 10) := by ring
          have : (L + 1) * ((d + 1) * (2 * d + 5)) = (L + 1) * (d + 1) * (2 * d + 5) := by ring
          omega
        refine fvc_mono hsz (fvc_congr (fun v t => ?_) hstep_reindex)
        let P := polyOfGridCoeffs L d (gridOf v)
        let prev := henselPoly P a (invDOf v) step
        have hprev_hi : ∀ k, ∀ j > k, (henselPoly P a (invDOf v) k).coeff j = 0 := by
          intro k; induction k with
          | zero => intro j hj; simp [henselPoly, Polynomial.coeff_C, Nat.ne_of_gt hj]
          | succ m ihm =>
              intro j hj; simp only [henselPoly, Polynomial.coeff_add, Polynomial.coeff_monomial]
              rw [ihm j (by omega), ite_eq_right_iff.mpr (fun h => by omega), add_zero]
        have hpoly_eq : polyOfPrev (fun j : Fin KD => if h : j.val < K then v ⟨j.val, h⟩
            else prev.coeff (j.val - K)) = prev := by
          ext u
          have hc := hpolyOfPrev_coeff (fun j : Fin KD => if h : j.val < K then v ⟨j.val, h⟩
            else prev.coeff (j.val - K)) u
          rw [hc]
          by_cases hu : u < d + 1
          · have hn : ¬ K + u < K := by omega
            simp only [hu, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
          · simp only [hu, ↓reduceDIte]
            exact (hprev_hi step u (by omega)).symm
        by_cases ht : t.val = step + 1
        · have hrhs : (henselPoly P a (invDOf v) (step + 1)).coeff t.val =
              -(invDOf v * (P.eval prev).coeff (step + 1)) := by
            rw [ht, henselPoly, Polynomial.coeff_add, Polynomial.coeff_monomial,
              hprev_hi step (step + 1) (Nat.lt_succ_self step), zero_add, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          rw [hrhs]
          simp only [ht, ↓reduceIte, Sum.elim_inr]
          have h1 : idxInvD.val < KD := by dsimp only [idxInvD, KD, K]; omega
          have h2 : idxInvD.val < K := by dsimp only [idxInvD, K]; omega
          simp only [h1, h2, ↓reduceDIte]
          have hinv_eq : v ⟨idxInvD.val, h2⟩ = invDOf v := rfl
          rw [hinv_eq]
          congr 2
          have hP_eval : P.eval prev = ∑ j : Fin (L + 1), P.coeff j.val * prev ^ j.val := by
            rw [Polynomial.eval_eq_sum_range' (n := L + 1) (by
              by_cases h0 : P = 0
              · simp [h0]
              · have hnd : P.natDegree ≤ L := by
                  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
                  ext u; dsimp only [P]; rw [coeff_polyOfGridCoeffs]
                  have hn : ¬ j < L + 1 := by omega
                  simp only [hn, false_and, ↓reduceDIte, Polynomial.coeff_zero]
                omega)]
            exact (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * prev ^ j) (L + 1)).symm
          rw [hP_eval, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [coeff_mul_trunc _ _ hstep]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u.val ≤ step + 1
          · simp only [hu, ↓reduceIte]
            have hl1 : (idxGrid j u).val < KD := by
              dsimp only [idxGrid, KD, K]; have := (finProdFinEquiv (j, u)).isLt; omega
            have hl2 : (idxGrid j u).val < K := by
              dsimp only [idxGrid, K]; have := (finProdFinEquiv (j, u)).isLt; omega
            set u' : Fin (d + 1) := ⟨step + 1 - u.val, by omega⟩
            have hn3 : ¬ (idxPow j u').val < KD := by dsimp only [idxPow]; omega
            simp only [hl1, hl2, hn3, ↓reduceDIte]
            have hpow_lt : (idxPow j u').val - KD < (L + 1) * (d + 1) := by
              dsimp only [idxPow]; have := (finProdFinEquiv (j, u')).isLt; omega
            have hpow_sub : (idxPow j u').val - KD = (finProdFinEquiv (j, u')).val := by
              dsimp only [idxPow]; omega
            have hsymm : (finProdFinEquiv.symm ⟨(idxPow j u').val - KD, hpow_lt⟩ :
                  Fin (L + 1) × Fin (d + 1)) = (j, u') := by
              apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpow_sub
            rw [hsymm, hpoly_eq]
            dsimp only [P, u']; rw [coeff_polyOfGridCoeffs]
            simp only [j.isLt, u.isLt, and_self, ↓reduceDIte, gridOf, idxGrid]
          · simp only [hu, ↓reduceIte]
        · have hrhs : (henselPoly P a (invDOf v) (step + 1)).coeff t.val = prev.coeff t.val := by
            rw [henselPoly, Polynomial.coeff_add, Polynomial.coeff_monomial,
              ite_eq_right_iff.mpr (fun h => absurd h.symm ht), add_zero]
          rw [hrhs]
          simp only [ht, ↓reduceIte, Sum.elim_inl]
          have hlt1 : K + t.val < KD := by dsimp only [KD]; omega
          have hn2 : ¬ K + t.val < K := by omega
          simp only [hlt1, hn2, ↓reduceDIte, Nat.add_sub_cancel_left]
          rfl
  -- Evaluate the degree-`≤ d` polynomial `henselPoly ... d` at `-s` via `fvc_linComb_of`.
  have hev := fvc_linComb_of (fun t : Fin (d + 1) => (-s) ^ t.val) (hstep_fvc d (le_refl d))
  refine fvc_mono (by dsimp only [henselFGateBound]; omega) (fvc_congr (fun v _ => ?_) hev)
  set H := henselPoly (polyOfGridCoeffs L d (gridOf v)) a (invDOf v) d
  have hH_hi : ∀ k, ∀ j > k, (henselPoly (polyOfGridCoeffs L d (gridOf v)) a (invDOf v) k).coeff j = 0 := by
    intro k; induction k with
    | zero => intro j hj; simp [henselPoly, Polynomial.coeff_C, Nat.ne_of_gt hj]
    | succ m ihm =>
        intro j hj; simp only [henselPoly, Polynomial.coeff_add, Polynomial.coeff_monomial]
        rw [ihm j (by omega), ite_eq_right_iff.mpr (fun h => by omega), add_zero]
  have hH_deg : H.natDegree < d + 1 := by
    by_cases h0 : H = 0
    · simp [h0]
    · have : H.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hH_hi d)
      omega
  rw [Polynomial.eval_eq_sum_range' hH_deg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => mul_comm _ _

end StraightLineFieldPrograms

end PNP.STV01ReedSolomonListDecodingCore
