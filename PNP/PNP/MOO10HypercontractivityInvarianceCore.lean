/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MOO10 Hypercontractivity, Product Ensembles, and Taylor Remainder Core

This module builds the foundational analytic engine for the invariance principle of
Elchanan Mossel, Ryan O'Donnell, and Krzysztof Oleszkiewicz, *"Noise Stability of Functions
with Low Influences: Invariance and Optimality"*, *Annals of Mathematics* 171(1):295–341
(2010), `doi:10.4007/annals.2010.171.295` (preliminary version *FOCS 2005*,
`doi:10.1109/sfcs.2005.53`).

## Contents

1. **Multilinear polynomials, influences, and variance.** Multilinear polynomials
   `Q : Finset (Fin n) → ℝ` evaluated at `x : Fin n → ℝ`, coordinate influences
   `infCoord Q i`, total influence `totalInf Q`, variance `variance Q`, `L^2` norm squared
   `l2Sq Q`, single-coordinate decomposition `evalPoly Q x = U_i(x) + x_i * V_i(x)`, and
   the noise/truncation operators `noisePoly ρ Q` and `truncPoly d Q`.
2. **Finite-support product ensembles.** Zero-overhead finite-support random variables
   `FinRV` and product ensembles `Ensemble n := Fin n → FinRV`, coordinate-splitting
   identities, single-coordinate replacement, orthogonality and Parseval for zero-mean
   unit-variance ensembles, Cauchy–Schwarz, and `L^2` Minkowski's inequality.
3. **Concrete ensembles.** The uniform `±1` Rademacher variable `rademacherRV`, the
   three-point `N(0, 1)`-moment-matched discrete Gaussian `discreteGauss3RV` supported on
   `{-√3, 0, +√3}`, and the standardized `m`-bit binomial CLT approximation `stdBinomRV m`.
4. **Exact Bonami–Beckner `(2, 4)`-hypercontractivity.** The single-variable `(2, 4)`
   hypercontractivity bound for arbitrary zero-mean unit-variance variables with bounded
   fourth moment (`C = 3 + √B` generally, and the sharp `C = max 3 √B` when symmetric),
   inductive `n`-variable `(2, 4)`-hypercontractivity `moo10_bonami_2_4_hypercontractivity`
   (`𝔼[Q^4] ≤ C^(2 d) (𝔼[Q^2])^2`), and the third-moment corollary.
5. **Exact 3rd- and 4th-order Taylor bounds and `C^4` clipping mollifier.** Elementary
   3rd- and 4th-order Taylor remainder bounds (`HasTaylorBound3`, `HasTaylorBound4`),
   bridges from Mathlib's `ContDiff ℝ 3` and `ContDiff ℝ 4`, and an explicit piecewise
   degree-9 `C^4` smooth approximation `smoothClipDistSq ε` to the `[0, 1]`-clipping
   squared distance `clipDistSq t = dist(t, [0, 1])^2` with uniform `ε^2` error and
   explicit `O(1/ε)` third-derivative and `O(1/ε^2)` fourth-derivative bounds.

## Scope

Every theorem in this module is proved unconditionally from the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) using finite-support expectations.
-/

set_option autoImplicit false

namespace PNP.MOO10HypercontractivityInvarianceCore

open Finset

noncomputable section

/-! ## Section 1: Multilinear polynomials, influences, and variance -/

/-- The multilinear monomial `∏ i ∈ S, x i` on `Fin n → ℝ`. -/
def monomial {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∏ i ∈ S, x i

/-- Evaluation of a multilinear polynomial represented by its coefficient map
`Q : Finset (Fin n) → ℝ`. -/
def evalPoly {n : ℕ} (Q : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), Q S * monomial S x

/-- A multilinear polynomial `Q` has degree at most `d` when every monomial of cardinality
strictly greater than `d` has coefficient zero. -/
def HasDegLe {n : ℕ} (Q : Finset (Fin n) → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → Q S = 0

/-- The coordinate influence `Inf_i(Q) = ∑_{S ∋ i} Q(S)^2` of coordinate `i`. -/
def infCoord {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), (Q S) ^ 2

/-- The total influence `I(Q) = ∑_i Inf_i(Q)`. -/
def totalInf {n : ℕ} (Q : Finset (Fin n) → ℝ) : ℝ :=
  ∑ i : Fin n, infCoord Q i

/-- The variance `Var(Q) = ∑_{S ≠ ∅} Q(S)^2`. -/
def variance {n : ℕ} (Q : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty), (Q S) ^ 2

/-- The squared `L^2` norm `‖Q‖_2^2 = ∑_S Q(S)^2`. -/
def l2Sq {n : ℕ} (Q : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (Q S) ^ 2

/-- The part of `Q` not involving coordinate `i`. -/
def polyWithout {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n) : Finset (Fin n) → ℝ :=
  fun S => if i ∈ S then 0 else Q S

/-- The formal partial derivative of `Q` with respect to coordinate `i`, retaining only
monomials not containing `i` with coefficient `Q (insert i S)`. -/
def polyDeriv {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n) : Finset (Fin n) → ℝ :=
  fun S => if i ∈ S then 0 else Q (insert i S)

/-- Spectral noise operator `T_ρ` acting on multilinear coefficients:
`(noisePoly ρ Q)(S) = ρ^|S| * Q(S)`. -/
def noisePoly {n : ℕ} (ρ : ℝ) (Q : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  fun S => ρ ^ S.card * Q S

/-- Degree-`≤ d` truncation of a multilinear polynomial. -/
def truncPoly {n : ℕ} (d : ℕ) (Q : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  fun S => if S.card ≤ d then Q S else 0

/-- Restriction of a polynomial on `Fin (n + 1)` to monomials not containing `0`, viewed
on `Fin n` via `Fin.succ`. -/
def polyHeadFree {n : ℕ} (Q : Finset (Fin (n + 1)) → ℝ) : Finset (Fin n) → ℝ :=
  fun S => Q (S.map ⟨Fin.succ, Fin.succ_injective n⟩)

/-- Restriction of a polynomial on `Fin (n + 1)` to monomials containing `0`, viewed on
`Fin n` via `Fin.succ`. -/
def polyHeadCoeff {n : ℕ} (Q : Finset (Fin (n + 1)) → ℝ) : Finset (Fin n) → ℝ :=
  fun S => Q (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective n⟩))

/-- The empty monomial evaluates to `1`. -/
@[simp]
theorem monomial_empty {n : ℕ} (x : Fin n → ℝ) : monomial (∅ : Finset (Fin n)) x = 1 := by
  simp [monomial]

/-- Updating a coordinate outside `S` does not change `monomial S`. -/
theorem monomial_update_of_notMem {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (x : Fin n → ℝ) (t : ℝ) :
    monomial S (Function.update x i t) = monomial S x := by
  unfold monomial
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  exact Function.update_of_ne hji t x

/-- Inserting an element `i ∉ S` multiplies `monomial S x` by `x i`. -/
theorem monomial_insert {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (x : Fin n → ℝ) :
    monomial (insert i S) x = x i * monomial S x := by
  simp [monomial, Finset.prod_insert hi]

/-- Coordinate influences are nonnegative. -/
theorem infCoord_nonneg {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n) : 0 ≤ infCoord Q i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Total influence is nonnegative. -/
theorem totalInf_nonneg {n : ℕ} (Q : Finset (Fin n) → ℝ) : 0 ≤ totalInf Q :=
  Finset.sum_nonneg fun i _ => infCoord_nonneg Q i

/-- Variance is nonnegative. -/
theorem variance_nonneg {n : ℕ} (Q : Finset (Fin n) → ℝ) : 0 ≤ variance Q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Squared `L^2` norm is nonnegative. -/
theorem l2Sq_nonneg {n : ℕ} (Q : Finset (Fin n) → ℝ) : 0 ≤ l2Sq Q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `l2Sq Q = (Q ∅)^2 + variance Q`. -/
theorem l2Sq_eq_const_add_variance {n : ℕ} (Q : Finset (Fin n) → ℝ) :
    l2Sq Q = (Q ∅) ^ 2 + variance Q := by
  unfold l2Sq variance
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.Nonempty)]
  have hnot :
      Finset.univ.filter (fun S : Finset (Fin n) => ¬S.Nonempty) = {∅} := by
    ext S
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hnot, Finset.sum_singleton, add_comm]

/-- Variance is bounded above by `l2Sq`. -/
theorem variance_le_l2Sq {n : ℕ} (Q : Finset (Fin n) → ℝ) : variance Q ≤ l2Sq Q := by
  rw [l2Sq_eq_const_add_variance]
  linarith [sq_nonneg (Q ∅)]

/-- Total influence equals `∑_S |S| · Q(S)^2`. -/
theorem totalInf_eq_sum_card_mul_sq {n : ℕ} (Q : Finset (Fin n) → ℝ) :
    totalInf Q = ∑ S : Finset (Fin n), (S.card : ℝ) * (Q S) ^ 2 := by
  unfold totalInf infCoord
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 :
      (∑ i : Fin n, if i ∈ S then (Q S) ^ 2 else 0) =
        ∑ _i ∈ S, (Q S) ^ 2 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [h1, Finset.sum_const, nsmul_eq_mul]

/-- For a degree-`≤ d` polynomial, `totalInf Q ≤ d * variance Q`. -/
theorem totalInf_le_deg_mul_variance {n d : ℕ} {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d) :
    totalInf Q ≤ (d : ℝ) * variance Q := by
  rw [totalInf_eq_sum_card_mul_sq, variance, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.Nonempty)]
  have hzero :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬S.Nonempty),
          (S.card : ℝ) * (Q S) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.mem_filter] at hS
    rw [Finset.not_nonempty_iff_eq_empty.mp hS.2]
    simp
  rw [hzero, add_zero]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hcard : S.card ≤ d
  · have hcast : (S.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hcard
    exact mul_le_mul_of_nonneg_right hcast (sq_nonneg _)
  · have hQ : Q S = 0 := hdeg S (Nat.lt_of_not_ge hcard)
    simp [hQ]

/-- `polyWithout Q i` does not depend on coordinate `i`. -/
theorem evalPoly_polyWithout_update {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) (t : ℝ) :
    evalPoly (polyWithout Q i) (Function.update x i t) = evalPoly (polyWithout Q i) x := by
  unfold evalPoly polyWithout
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, monomial_update_of_notMem hi]

/-- `polyDeriv Q i` does not depend on coordinate `i`. -/
theorem evalPoly_polyDeriv_update {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) (t : ℝ) :
    evalPoly (polyDeriv Q i) (Function.update x i t) = evalPoly (polyDeriv Q i) x := by
  unfold evalPoly polyDeriv
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, monomial_update_of_notMem hi]

/-- Single-coordinate linear decomposition `Q(x) = U_i(x) + x_i · V_i(x)`. -/
theorem evalPoly_decomp {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    evalPoly Q x = evalPoly (polyWithout Q i) x + x i * evalPoly (polyDeriv Q i) x := by
  unfold evalPoly polyWithout polyDeriv
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S)]
  have hno :
      (∑ S : Finset (Fin n), (if i ∈ S then (0 : ℝ) else Q S) * monomial S x) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), Q S * monomial S x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hyes :
      x i * (∑ S : Finset (Fin n), (if i ∈ S then (0 : ℝ) else Q (insert i S)) * monomial S x) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), Q S * monomial S x := by
    rw [Finset.mul_sum]
    have hfilt :
        (∑ S : Finset (Fin n),
            x i * ((if i ∈ S then (0 : ℝ) else Q (insert i S)) * monomial S x)) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
            Q (insert i S) * (x i * monomial S x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi]; ring
    rw [hfilt]
    refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
    · intro S hS
      simp [Finset.mem_filter]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : i ∉ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : i ∉ S₂ := (Finset.mem_filter.mp hS₂).2
      have := congrArg (fun T => T.erase i) hEq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro T hT
      have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
      refine ⟨T.erase i, ?_, Finset.insert_erase hiT⟩
      simp [Finset.mem_filter]
    · intro S hS
      have h1 : i ∉ S := (Finset.mem_filter.mp hS).2
      rw [monomial_insert h1]
  rw [hno, hyes, add_comm]

/-- `polyWithout Q i` preserves degree bound `≤ d`. -/
theorem hasDegLe_polyWithout {n d : ℕ} {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (i : Fin n) : HasDegLe (polyWithout Q i) d := by
  intro S hS
  unfold polyWithout
  split_ifs
  · rfl
  · exact hdeg S hS

/-- `polyDeriv Q i` drops the degree bound from `d` to `d - 1`. -/
theorem hasDegLe_polyDeriv {n d : ℕ} {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (i : Fin n) : HasDegLe (polyDeriv Q i) (d - 1) := by
  intro S hS
  unfold polyDeriv
  split_ifs with hi
  · rfl
  · refine hdeg (insert i S) ?_
    rw [Finset.card_insert_of_notMem hi]
    omega

/-- The squared `L^2` norm of `polyDeriv Q i` equals `infCoord Q i`. -/
theorem l2Sq_polyDeriv {n : ℕ} (Q : Finset (Fin n) → ℝ) (i : Fin n) :
    l2Sq (polyDeriv Q i) = infCoord Q i := by
  unfold l2Sq polyDeriv infCoord
  have h1 :
      (∑ S : Finset (Fin n), (if i ∈ S then (0 : ℝ) else Q (insert i S)) ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), (Q (insert i S)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h1]
  refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
  · intro S _
    simp [Finset.mem_filter]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h1' : i ∉ S₁ := (Finset.mem_filter.mp hS₁).2
    have h2' : i ∉ S₂ := (Finset.mem_filter.mp hS₂).2
    have := congrArg (fun T => T.erase i) hEq
    simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
  · intro T hT
    have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
    refine ⟨T.erase i, ?_, Finset.insert_erase hiT⟩
    simp [Finset.mem_filter]
  · intro _ _
    rfl

/-- Evaluation of a polynomial on `Fin (n + 1)` splits cleanly at coordinate `0`. -/
theorem evalPoly_cons_decomp {n : ℕ} (Q : Finset (Fin (n + 1)) → ℝ) (a : ℝ) (y : Fin n → ℝ) :
    evalPoly Q (Fin.cons a y) =
      evalPoly (polyHeadFree Q) y + a * evalPoly (polyHeadCoeff Q) y := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hmon : ∀ S : Finset (Fin n), monomial (S.map emb) (Fin.cons a y) = monomial S y := by
    intro S
    unfold monomial
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [emb]
  have hnot0 : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map emb := by
    intro S h0
    rcases Finset.mem_map.mp h0 with ⟨j, _, hj⟩
    exact Fin.succ_ne_zero j hj
  unfold evalPoly polyHeadFree polyHeadCoeff
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ T)]
  have hfree :
      (∑ S : Finset (Fin n), Q (S.map emb) * monomial S y) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ T),
          Q T * monomial T (Fin.cons a y) := by
    refine Finset.sum_bij (fun S _ => S.map emb) ?_ ?_ ?_ ?_
    · intro S _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot0 S⟩
    · intro S₁ _ S₂ _ hEq
      exact (Finset.map_inj (f := emb)).mp hEq
    · intro T hT
      have h0T : (0 : Fin (n + 1)) ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun j : Fin n => j.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext k
      cases k using Fin.cases with
      | zero =>
        simp [emb, h0T]
      | succ j =>
        simp [emb]
    · intro S _
      rw [hmon S]
  have hcoeff :
      a * (∑ S : Finset (Fin n), Q (insert 0 (S.map emb)) * monomial S y) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ T),
          Q T * monomial T (Fin.cons a y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => insert 0 (S.map emb)) ?_ ?_ ?_ ?_
    · intro S _
      simp [Finset.mem_filter]
    · intro S₁ _ S₂ _ hEq
      have h' := congrArg (fun T => T.erase (0 : Fin (n + 1))) hEq
      rw [Finset.erase_insert (hnot0 S₁), Finset.erase_insert (hnot0 S₂)] at h'
      exact (Finset.map_inj (f := emb)).mp h'
    · intro T hT
      have h0T : (0 : Fin (n + 1)) ∈ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun j : Fin n => j.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext k
      cases k using Fin.cases with
      | zero =>
        simp [emb, h0T]
      | succ j =>
        simp [emb]
    · intro S _
      rw [monomial_insert (hnot0 S), hmon S]
      simp only [Fin.cons_zero]
      ring
  rw [hfree, hcoeff, add_comm]

/-- `l2Sq` on `Fin (n + 1)` splits cleanly into `polyHeadFree` and `polyHeadCoeff`. -/
theorem l2Sq_cons_decomp {n : ℕ} (Q : Finset (Fin (n + 1)) → ℝ) :
    l2Sq Q = l2Sq (polyHeadFree Q) + l2Sq (polyHeadCoeff Q) := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have hnot0 : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map emb := by
    intro S h0
    rcases Finset.mem_map.mp h0 with ⟨j, _, hj⟩
    exact Fin.succ_ne_zero j hj
  unfold l2Sq polyHeadFree polyHeadCoeff
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ T)]
  have hfree :
      (∑ S : Finset (Fin n), (Q (S.map emb)) ^ 2) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ T),
          (Q T) ^ 2 := by
    refine Finset.sum_bij (fun S _ => S.map emb) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot0 S⟩
    · intro S₁ _ S₂ _ hEq; exact (Finset.map_inj (f := emb)).mp hEq
    · intro T hT
      have h0T : (0 : Fin (n + 1)) ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun j : Fin n => j.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext k
      cases k using Fin.cases with
      | zero => simp [emb, h0T]
      | succ j => simp [emb]
    · intro _ _; rfl
  have hcoeff :
      (∑ S : Finset (Fin n), (Q (insert 0 (S.map emb))) ^ 2) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ T),
          (Q T) ^ 2 := by
    refine Finset.sum_bij (fun S _ => insert 0 (S.map emb)) ?_ ?_ ?_ ?_
    · intro S _; simp [Finset.mem_filter]
    · intro S₁ _ S₂ _ hEq
      have h' := congrArg (fun T => T.erase (0 : Fin (n + 1))) hEq
      rw [Finset.erase_insert (hnot0 S₁), Finset.erase_insert (hnot0 S₂)] at h'
      exact (Finset.map_inj (f := emb)).mp h'
    · intro T hT
      have h0T : (0 : Fin (n + 1)) ∈ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun j : Fin n => j.succ ∈ T), Finset.mem_univ _, ?_⟩
      ext k
      cases k using Fin.cases with
      | zero => simp [emb, h0T]
      | succ j => simp [emb]
    · intro _ _; rfl
  rw [hfree, hcoeff, add_comm]

/-- `polyHeadFree` preserves degree bound `≤ d`. -/
theorem hasDegLe_polyHeadFree {n d : ℕ} {Q : Finset (Fin (n + 1)) → ℝ} (hdeg : HasDegLe Q d) :
    HasDegLe (polyHeadFree Q) d := by
  intro S hS
  unfold polyHeadFree
  refine hdeg _ ?_
  simpa [Finset.card_map] using hS

/-- `polyHeadCoeff` drops degree bound from `d + 1` to `d`. -/
theorem hasDegLe_polyHeadCoeff {n d : ℕ} {Q : Finset (Fin (n + 1)) → ℝ}
    (hdeg : HasDegLe Q (d + 1)) : HasDegLe (polyHeadCoeff Q) d := by
  intro S hS
  unfold polyHeadCoeff
  refine hdeg _ ?_
  have hnot0 : (0 : Fin (n + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    intro h0
    rcases Finset.mem_map.mp h0 with ⟨j, _, hj⟩
    exact Fin.succ_ne_zero j hj
  rw [Finset.card_insert_of_notMem hnot0, Finset.card_map]
  omega

/-- If `HasDegLe Q 0`, then `polyHeadCoeff Q` is identically zero. -/
theorem polyHeadCoeff_eq_zero_of_deg_zero {n : ℕ} {Q : Finset (Fin (n + 1)) → ℝ}
    (hdeg : HasDegLe Q 0) (S : Finset (Fin n)) : polyHeadCoeff Q S = 0 := by
  unfold polyHeadCoeff
  refine hdeg _ ?_
  exact Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩

/-- `noisePoly` interacts cleanly with `polyHeadFree`. -/
theorem polyHeadFree_noisePoly {n : ℕ} (ρ : ℝ) (Q : Finset (Fin (n + 1)) → ℝ) :
    polyHeadFree (noisePoly ρ Q) = noisePoly ρ (polyHeadFree Q) := by
  ext S
  simp [polyHeadFree, noisePoly]

/-- `noisePoly` interacts cleanly with `polyHeadCoeff`, pulling out a factor of `ρ`. -/
theorem polyHeadCoeff_noisePoly {n : ℕ} (ρ : ℝ) (Q : Finset (Fin (n + 1)) → ℝ) :
    polyHeadCoeff (noisePoly ρ Q) = fun S => ρ * noisePoly ρ (polyHeadCoeff Q) S := by
  ext S
  have hnot0 : (0 : Fin (n + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    intro h0
    rcases Finset.mem_map.mp h0 with ⟨j, _, hj⟩
    exact Fin.succ_ne_zero j hj
  simp [polyHeadCoeff, noisePoly, Finset.card_insert_of_notMem hnot0, pow_succ]
  ring

/-- Scaling a polynomial's coefficients scales `evalPoly`. -/
theorem evalPoly_const_mul {n : ℕ} (c : ℝ) (Q : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :
    evalPoly (fun S => c * Q S) x = c * evalPoly Q x := by
  unfold evalPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- `evalPoly` is additive in the coefficients. -/
theorem evalPoly_add {n : ℕ} (P Q : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :
    evalPoly (fun S => P S + Q S) x = evalPoly P x + evalPoly Q x := by
  unfold evalPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- `evalPoly` is subtractive in the coefficients. -/
theorem evalPoly_sub {n : ℕ} (P Q : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :
    evalPoly (fun S => P S - Q S) x = evalPoly P x - evalPoly Q x := by
  unfold evalPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- `truncPoly d Q` has degree at most `d`. -/
theorem hasDegLe_truncPoly {n : ℕ} (d : ℕ) (Q : Finset (Fin n) → ℝ) :
    HasDegLe (truncPoly d Q) d := by
  intro S hS
  unfold truncPoly
  simp [Nat.not_le.mpr hS]

/-! ## Section 2: Finite-support random variables and product ensembles -/

/-- A finite-support real-valued random variable, avoiding heavy measure-theory machinery. -/
structure FinRV where
  -- Cardinality of the discrete sample index space.
  support : ℕ
  -- Value attained at each outcome index.
  val : Fin support → ℝ
  -- Probability mass at each outcome index.
  prob : Fin support → ℝ
  -- Every outcome has nonnegative probability.
  prob_nonneg : ∀ k, 0 ≤ prob k
  -- Total probability mass equals `1`.
  sum_prob : ∑ k : Fin support, prob k = 1

/-- Expectation `𝔼[g(X)]` of a real-valued function under a finite-support random variable. -/
def FinRV.expect (X : FinRV) (g : ℝ → ℝ) : ℝ :=
  ∑ k : Fin X.support, X.prob k * g (X.val k)

/-- A random variable is standardized when it has mean `0` and variance `1`. -/
structure IsStandardRV (X : FinRV) : Prop where
  -- Zero mean: `𝔼[X] = 0`.
  mean_zero : X.expect (fun t => t) = 0
  -- Unit second moment: `𝔼[X^2] = 1`.
  second_moment_one : X.expect (fun t => t ^ 2) = 1

/-- Expectation of a constant is that constant. -/
theorem FinRV.expect_const (X : FinRV) (c : ℝ) : X.expect (fun _ => c) = c := by
  unfold FinRV.expect
  rw [← Finset.sum_mul, X.sum_prob, one_mul]

/-- Expectation is additive. -/
theorem FinRV.expect_add (X : FinRV) (f g : ℝ → ℝ) :
    X.expect (fun t => f t + g t) = X.expect f + X.expect g := by
  unfold FinRV.expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Expectation is subtractive. -/
theorem FinRV.expect_sub (X : FinRV) (f g : ℝ → ℝ) :
    X.expect (fun t => f t - g t) = X.expect f - X.expect g := by
  unfold FinRV.expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Expectation commutes with left scalar multiplication. -/
theorem FinRV.expect_const_mul (X : FinRV) (c : ℝ) (f : ℝ → ℝ) :
    X.expect (fun t => c * f t) = c * X.expect f := by
  unfold FinRV.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Expectation preserves nonnegativity. -/
theorem FinRV.expect_nonneg (X : FinRV) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ X.expect f :=
  Finset.sum_nonneg fun k _ => mul_nonneg (X.prob_nonneg k) (hf (X.val k))

/-- Expectation is monotone. -/
theorem FinRV.expect_mono (X : FinRV) {f g : ℝ → ℝ} (hfg : ∀ t, f t ≤ g t) :
    X.expect f ≤ X.expect g :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hfg (X.val k)) (X.prob_nonneg k)

/-- Triangle inequality for `FinRV.expect`. -/
theorem FinRV.abs_expect_le (X : FinRV) (f : ℝ → ℝ) :
    |X.expect f| ≤ X.expect (fun t => |f t|) := by
  unfold FinRV.expect
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_mul, abs_of_nonneg (X.prob_nonneg k)]

/-- Cauchy–Schwarz for `FinRV.expect`: `(𝔼[f g])^2 ≤ 𝔼[f^2] · 𝔼[g^2]`. -/
theorem FinRV.expect_cauchy_schwarz (X : FinRV) (f g : ℝ → ℝ) :
    (X.expect (fun t => f t * g t)) ^ 2 ≤
      X.expect (fun t => (f t) ^ 2) * X.expect (fun t => (g t) ^ 2) := by
  have hquad : ∀ s : ℝ, 0 ≤ X.expect (fun t => (s * f t + g t) ^ 2) := fun s =>
    X.expect_nonneg fun t => sq_nonneg _
  have hexp : ∀ s : ℝ,
      X.expect (fun t => (s * f t + g t) ^ 2) =
        s ^ 2 * X.expect (fun t => (f t) ^ 2) +
        2 * s * X.expect (fun t => f t * g t) +
        X.expect (fun t => (g t) ^ 2) := by
    intro s
    have hpt : (fun t => (s * f t + g t) ^ 2) =
        fun t => (s ^ 2 * (f t) ^ 2 + 2 * s * (f t * g t)) + (g t) ^ 2 := by
      ext t; ring
    rw [hpt, X.expect_add, X.expect_add, X.expect_const_mul, X.expect_const_mul]
  set A := X.expect (fun t => (f t) ^ 2)
  set B := X.expect (fun t => f t * g t)
  set C := X.expect (fun t => (g t) ^ 2)
  have hA : 0 ≤ A := X.expect_nonneg fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hexp, hA0] at h1
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    simp [hA0, hB0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (-B / A)
    rw [hexp] at h1
    have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]
      ring
    rw [h2] at h1
    have h3 : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg h1 (le_of_lt hApos)
      rwa [div_mul_cancel₀ _ hA0] at this
    linarith

/-- For a standardized variable, `(𝔼[|X|^3])^2 ≤ 𝔼[X^4]`. -/
theorem IsStandardRV.expect_abs_cube_sq_le {X : FinRV} (hX : IsStandardRV X) :
    (X.expect (fun t => |t| ^ 3)) ^ 2 ≤ X.expect (fun t => t ^ 4) := by
  have hcs := X.expect_cauchy_schwarz (fun t : ℝ => |t|) (fun t : ℝ => t ^ 2)
  have h1 : (fun t : ℝ => |t| * t ^ 2) = fun t => |t| ^ 3 := by
    ext t
    rw [← sq_abs t]
    ring
  have h2 : (fun t : ℝ => |t| ^ 2) = fun t => t ^ 2 := by
    ext t; exact sq_abs t
  have h3 : (fun t : ℝ => (t ^ 2) ^ 2) = fun t => t ^ 4 := by
    ext t; ring
  rw [h1, h2, h3, hX.second_moment_one, one_mul] at hcs
  exact hcs

/-- For a standardized variable with `𝔼[X^4] ≤ B`, we have `1 ≤ B` and `𝔼[|X|^3] ≤ √B`. -/
theorem IsStandardRV.expect_abs_cube_le_sqrt {X : FinRV} (hX : IsStandardRV X) {B : ℝ}
    (hB : X.expect (fun t => t ^ 4) ≤ B) :
    X.expect (fun t => |t| ^ 3) ≤ Real.sqrt B := by
  have hsq : (X.expect (fun t => |t| ^ 3)) ^ 2 ≤ B :=
    hX.expect_abs_cube_sq_le.trans hB
  have hnn : 0 ≤ X.expect (fun t => |t| ^ 3) := X.expect_nonneg fun t => by positivity
  calc
    X.expect (fun t => |t| ^ 3) = Real.sqrt ((X.expect (fun t => |t| ^ 3)) ^ 2) :=
      (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq

/-- For a standardized variable, `1 ≤ 𝔼[X^4]`. -/
theorem IsStandardRV.one_le_fourth_moment {X : FinRV} (hX : IsStandardRV X) :
    1 ≤ X.expect (fun t => t ^ 4) := by
  have hcs := X.expect_cauchy_schwarz (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2)
  have h1 : (fun t : ℝ => (1 : ℝ) * t ^ 2) = fun t => t ^ 2 := by ext t; ring
  have h2 : (fun _ : ℝ => (1 : ℝ) ^ 2) = fun _ => (1 : ℝ) := by ext t; ring
  have h3 : (fun t : ℝ => (t ^ 2) ^ 2) = fun t => t ^ 4 := by ext t; ring
  rw [h1, h2, h3, hX.second_moment_one, X.expect_const] at hcs
  linarith

/-- An independent product ensemble of `n` finite-support random variables. -/
abbrev Ensemble (n : ℕ) := Fin n → FinRV

/-- The product sample space of an ensemble `E`. -/
abbrev SampleSpace {n : ℕ} (E : Ensemble n) := ∀ i : Fin n, Fin (E i).support

/-- Product probability weight of an outcome `ω` in `SampleSpace E`. -/
def prodProb {n : ℕ} (E : Ensemble n) (ω : SampleSpace E) : ℝ :=
  ∏ i : Fin n, (E i).prob (ω i)

/-- Real coordinate vector realized by outcome `ω`. -/
def prodVal {n : ℕ} (E : Ensemble n) (ω : SampleSpace E) : Fin n → ℝ :=
  fun i => (E i).val (ω i)

/-- Product expectation `𝔼_{X ~ E}[F(X)]`. -/
def expectProd {n : ℕ} (E : Ensemble n) (F : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ ω : SampleSpace E, prodProb E ω * F (prodVal E ω)

/-- An ensemble is standardized when every coordinate is standardized. -/
def IsStandardEnsemble {n : ℕ} (E : Ensemble n) : Prop :=
  ∀ i : Fin n, IsStandardRV (E i)

/-- Product weights are nonnegative. -/
theorem prodProb_nonneg {n : ℕ} (E : Ensemble n) (ω : SampleSpace E) : 0 ≤ prodProb E ω :=
  Finset.prod_nonneg fun i _ => (E i).prob_nonneg (ω i)

/-- Product weights sum to `1`. -/
theorem sum_prodProb {n : ℕ} (E : Ensemble n) : ∑ ω : SampleSpace E, prodProb E ω = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum (fun i k => (E i).prob k)]
  refine Finset.prod_eq_one fun i _ => (E i).sum_prob

/-- Expectation of a constant under a product ensemble. -/
theorem expectProd_const {n : ℕ} (E : Ensemble n) (c : ℝ) :
    expectProd E (fun _ => c) = c := by
  unfold expectProd
  rw [← Finset.sum_mul, sum_prodProb, one_mul]

/-- Product expectation is additive. -/
theorem expectProd_add {n : ℕ} (E : Ensemble n) (F G : (Fin n → ℝ) → ℝ) :
    expectProd E (fun x => F x + G x) = expectProd E F + expectProd E G := by
  unfold expectProd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Product expectation is subtractive. -/
theorem expectProd_sub {n : ℕ} (E : Ensemble n) (F G : (Fin n → ℝ) → ℝ) :
    expectProd E (fun x => F x - G x) = expectProd E F - expectProd E G := by
  unfold expectProd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Product expectation commutes with scalar multiplication. -/
theorem expectProd_const_mul {n : ℕ} (E : Ensemble n) (c : ℝ) (F : (Fin n → ℝ) → ℝ) :
    expectProd E (fun x => c * F x) = c * expectProd E F := by
  unfold expectProd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Product expectation preserves nonnegativity. -/
theorem expectProd_nonneg {n : ℕ} (E : Ensemble n) {F : (Fin n → ℝ) → ℝ}
    (hF : ∀ x, 0 ≤ F x) : 0 ≤ expectProd E F :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (prodProb_nonneg E ω) (hF (prodVal E ω))

/-- Product expectation is monotone. -/
theorem expectProd_mono {n : ℕ} (E : Ensemble n) {F G : (Fin n → ℝ) → ℝ}
    (hFG : ∀ x, F x ≤ G x) : expectProd E F ≤ expectProd E G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hFG (prodVal E ω)) (prodProb_nonneg E ω)

/-- Triangle inequality for `expectProd`. -/
theorem abs_expectProd_le {n : ℕ} (E : Ensemble n) (F : (Fin n → ℝ) → ℝ) :
    |expectProd E F| ≤ expectProd E (fun x => |F x|) := by
  unfold expectProd
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [abs_mul, abs_of_nonneg (prodProb_nonneg E ω)]

/-- Product expectation commutes with finite sums. -/
theorem expectProd_sum {n : ℕ} {ι : Type*} (s : Finset ι) (E : Ensemble n)
    (F : ι → (Fin n → ℝ) → ℝ) :
    expectProd E (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, expectProd E (F a) := by
  unfold expectProd
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Cauchy–Schwarz for `expectProd`: `(𝔼[F G])^2 ≤ 𝔼[F^2] · 𝔼[G^2]`. -/
theorem expectProd_cauchy_schwarz {n : ℕ} (E : Ensemble n) (F G : (Fin n → ℝ) → ℝ) :
    (expectProd E (fun x => F x * G x)) ^ 2 ≤
      expectProd E (fun x => (F x) ^ 2) * expectProd E (fun x => (G x) ^ 2) := by
  have hquad : ∀ s : ℝ, 0 ≤ expectProd E (fun x => (s * F x + G x) ^ 2) := fun s =>
    expectProd_nonneg E fun x => sq_nonneg _
  have hexp : ∀ s : ℝ,
      expectProd E (fun x => (s * F x + G x) ^ 2) =
        s ^ 2 * expectProd E (fun x => (F x) ^ 2) +
        2 * s * expectProd E (fun x => F x * G x) +
        expectProd E (fun x => (G x) ^ 2) := by
    intro s
    have hpt : (fun x => (s * F x + G x) ^ 2) =
        fun x => (s ^ 2 * (F x) ^ 2 + 2 * s * (F x * G x)) + (G x) ^ 2 := by
      ext x; ring
    rw [hpt, expectProd_add, expectProd_add, expectProd_const_mul, expectProd_const_mul]
  set A := expectProd E (fun x => (F x) ^ 2)
  set B := expectProd E (fun x => F x * G x)
  set C := expectProd E (fun x => (G x) ^ 2)
  have hA : 0 ≤ A := expectProd_nonneg E fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hexp, hA0] at h1
      have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    simp [hA0, hB0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (-B / A)
    rw [hexp] at h1
    have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]
      ring
    rw [h2] at h1
    have h3 : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg h1 (le_of_lt hApos)
      rwa [div_mul_cancel₀ _ hA0] at this
    linarith

/-- `L^2` Minkowski's inequality for `expectProd`. -/
theorem expectProd_minkowski_l2 {n : ℕ} (E : Ensemble n) (u v : (Fin n → ℝ) → ℝ) :
    Real.sqrt (expectProd E (fun x => (u x + v x) ^ 2)) ≤
      Real.sqrt (expectProd E (fun x => (u x) ^ 2)) +
      Real.sqrt (expectProd E (fun x => (v x) ^ 2)) := by
  have hu2 : 0 ≤ expectProd E (fun x => (u x) ^ 2) := expectProd_nonneg E fun _ => sq_nonneg _
  have hv2 : 0 ≤ expectProd E (fun x => (v x) ^ 2) := expectProd_nonneg E fun _ => sq_nonneg _
  have hcs : expectProd E (fun x => u x * v x) ≤
      Real.sqrt (expectProd E (fun x => (u x) ^ 2)) *
      Real.sqrt (expectProd E (fun x => (v x) ^ 2)) := by
    have h1 := expectProd_cauchy_schwarz E u v
    calc
      expectProd E (fun x => u x * v x)
          ≤ |expectProd E (fun x => u x * v x)| := le_abs_self _
      _ = Real.sqrt ((expectProd E (fun x => u x * v x)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (expectProd E (fun x => (u x) ^ 2) * expectProd E (fun x => (v x) ^ 2)) :=
            Real.sqrt_le_sqrt h1
      _ = Real.sqrt (expectProd E (fun x => (u x) ^ 2)) *
          Real.sqrt (expectProd E (fun x => (v x) ^ 2)) := Real.sqrt_mul hu2 _
  have hexp :
      expectProd E (fun x => (u x + v x) ^ 2) ≤
        (Real.sqrt (expectProd E (fun x => (u x) ^ 2)) +
          Real.sqrt (expectProd E (fun x => (v x) ^ 2))) ^ 2 := by
    have hpt : (fun x => (u x + v x) ^ 2) =
        fun x => ((u x) ^ 2 + 2 * (u x * v x)) + (v x) ^ 2 := by
      ext x; ring
    rw [hpt, expectProd_add, expectProd_add, expectProd_const_mul]
    have hsq :
        (Real.sqrt (expectProd E (fun x => (u x) ^ 2)) +
          Real.sqrt (expectProd E (fun x => (v x) ^ 2))) ^ 2 =
        expectProd E (fun x => (u x) ^ 2) +
        2 * (Real.sqrt (expectProd E (fun x => (u x) ^ 2)) *
          Real.sqrt (expectProd E (fun x => (v x) ^ 2))) +
        expectProd E (fun x => (v x) ^ 2) := by
      have h1 : (Real.sqrt (expectProd E (fun x => (u x) ^ 2)) +
          Real.sqrt (expectProd E (fun x => (v x) ^ 2))) ^ 2 =
          Real.sqrt (expectProd E (fun x => (u x) ^ 2)) ^ 2 +
          2 * (Real.sqrt (expectProd E (fun x => (u x) ^ 2)) *
            Real.sqrt (expectProd E (fun x => (v x) ^ 2))) +
          Real.sqrt (expectProd E (fun x => (v x) ^ 2)) ^ 2 := by ring
      rw [h1, Real.sq_sqrt hu2, Real.sq_sqrt hv2]
    linarith
  have hrhs : 0 ≤ Real.sqrt (expectProd E (fun x => (u x) ^ 2)) +
      Real.sqrt (expectProd E (fun x => (v x) ^ 2)) := by positivity
  calc
    Real.sqrt (expectProd E (fun x => (u x + v x) ^ 2))
        ≤ Real.sqrt ((Real.sqrt (expectProd E (fun x => (u x) ^ 2)) +
            Real.sqrt (expectProd E (fun x => (v x) ^ 2))) ^ 2) := Real.sqrt_le_sqrt hexp
    _ = Real.sqrt (expectProd E (fun x => (u x) ^ 2)) +
        Real.sqrt (expectProd E (fun x => (v x) ^ 2)) := Real.sqrt_sq hrhs

/-- For `n = 0`, product expectation simply evaluates at the empty tuple. -/
theorem expectProd_zero (E : Ensemble 0) (F : (Fin 0 → ℝ) → ℝ) :
    expectProd E F = F Fin.elim0 := by
  unfold expectProd prodProb prodVal
  have huniq : ∀ ω : SampleSpace E, ω = fun i => Fin.elim0 i := by
    intro ω; ext i; exact Fin.elim0 i
  have hval : (fun i => (E i).val (Fin.elim0 i)) = Fin.elim0 := by
    ext i; exact Fin.elim0 i
  rw [Fintype.sum_eq_single (fun i => Fin.elim0 i) (fun ω hω => (hω (huniq ω)).elim)]
  simp [hval]

/-- Splitting coordinate `0` out of an `(n + 1)`-coordinate product expectation. -/
theorem expectProd_cons {n : ℕ} (E : Ensemble (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) :
    expectProd E F =
      expectProd (fun j : Fin n => E j.succ)
        (fun y => (E 0).expect (fun a => F (Fin.cons a y))) := by
  unfold expectProd FinRV.expect prodProb prodVal
  let e := Fin.consEquiv (fun i : Fin (n + 1) => Fin (E i).support)
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod :
      (∏ i : Fin (n + 1), (E i).prob (e (k, ω') i)) =
        (E 0).prob k * ∏ j : Fin n, (E j.succ).prob (ω' j) := by
    rw [Fin.prod_univ_succ]
    simp [e]
  have hval :
      (fun i : Fin (n + 1) => (E i).val (e (k, ω') i)) =
        Fin.cons ((E 0).val k) (fun j : Fin n => (E j.succ).val (ω' j)) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [e]
    | succ j => simp [e]
  rw [hprod, hval]
  ring

/-- Splitting an arbitrary coordinate `i : Fin n` out of `expectProd E F`. -/
theorem expectProd_split_coord {n : ℕ} (E : Ensemble n) (i : Fin n)
    (F : (Fin n → ℝ) → ℝ) :
    expectProd E F =
      ∑ ω' : (∀ j : {j : Fin n // j ≠ i}, Fin (E j.1).support),
        (∏ j : {j : Fin n // j ≠ i}, (E j.1).prob (ω' j)) *
        (E i).expect (fun t =>
          F (fun j => if h : j = i then t else (E j).val (ω' ⟨j, h⟩))) := by
  unfold expectProd FinRV.expect prodProb prodVal
  let e := Equiv.piSplitAt i (fun j : Fin n => Fin (E j).support)
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod :
      (∏ j : Fin n, (E j).prob (e.symm (k, ω') j)) =
        (E i).prob k * ∏ j : {j : Fin n // j ≠ i}, (E j.1).prob (ω' j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : e.symm (k, ω') i = k := by
      simp [e, Equiv.piSplitAt]
    rw [hi]
    congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ hEq; exact congrArg Subtype.val hEq
    · intro ⟨j, hj⟩ _; exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
    · intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [e, Equiv.piSplitAt, hne]
  have hval :
      (fun j : Fin n => (E j).val (e.symm (k, ω') j)) =
        (fun j : Fin n => if h : j = i then (E i).val k else (E j).val (ω' ⟨j, h⟩)) := by
    ext j
    by_cases h : j = i
    · subst h; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, h]
  rw [hprod, hval]
  ring

/-- Transporting a probability value across an equality of `FinRV`s. -/
private theorem FinRV.prob_cast {X Y : FinRV} (h : X = Y) (k : Fin X.support) :
    Y.prob (Equiv.cast (congrArg (fun Z : FinRV => Fin Z.support) h) k) = X.prob k := by
  subst h; rfl

/-- Transporting an outcome value across an equality of `FinRV`s. -/
private theorem FinRV.val_cast {X Y : FinRV} (h : X = Y) (k : Fin X.support) :
    Y.val (Equiv.cast (congrArg (fun Z : FinRV => Fin Z.support) h) k) = X.val k := by
  subst h; rfl

/-- If `G` does not depend on coordinate `i` and ensembles `E₁, E₂` agree off `i`, then
their expectations of `G` are identical. -/
theorem expectProd_eq_of_indep {n : ℕ} (E₁ E₂ : Ensemble n) (i : Fin n)
    (hagree : ∀ j : Fin n, j ≠ i → E₁ j = E₂ j)
    {G : (Fin n → ℝ) → ℝ} (hindep : ∀ x t, G (Function.update x i t) = G x) :
    expectProd E₁ G = expectProd E₂ G := by
  have hconst : ∀ (E : Ensemble n)
      (ω' : ∀ j : {j : Fin n // j ≠ i}, Fin (E j.1).support),
      (E i).expect (fun t => G (fun j => if h : j = i then t else (E j).val (ω' ⟨j, h⟩))) =
        G (fun j => if h : j = i then 0 else (E j).val (ω' ⟨j, h⟩)) := by
    intro E ω'
    have hpt : (fun t => G (fun j => if h : j = i then t else (E j).val (ω' ⟨j, h⟩))) =
        fun _ => G (fun j => if h : j = i then 0 else (E j).val (ω' ⟨j, h⟩)) := by
      ext t
      have hu : (fun j => if h : j = i then t else (E j).val (ω' ⟨j, h⟩)) =
          Function.update (fun j => if h : j = i then 0 else (E j).val (ω' ⟨j, h⟩)) i t := by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [Function.update, h]
      rw [hu, hindep]
    rw [hpt, FinRV.expect_const]
  rw [expectProd_split_coord E₁ i, expectProd_split_coord E₂ i]
  simp_rw [hconst]
  let castEquiv :
      (∀ j : {j : Fin n // j ≠ i}, Fin (E₁ j.1).support) ≃
      (∀ j : {j : Fin n // j ≠ i}, Fin (E₂ j.1).support) :=
    Equiv.piCongrRight fun j =>
      Equiv.cast (congrArg (fun X : FinRV => Fin X.support) (hagree j.1 j.2))
  rw [← Equiv.sum_comp castEquiv]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have hp :
      (∏ j : {j : Fin n // j ≠ i}, (E₂ j.1).prob (castEquiv ω' j)) =
        ∏ j : {j : Fin n // j ≠ i}, (E₁ j.1).prob (ω' j) := by
    refine Finset.prod_congr rfl fun j _ => FinRV.prob_cast (hagree j.1 j.2) (ω' j)
  have hv :
      (fun j : Fin n => if h : j = i then (0 : ℝ) else (E₂ j).val (castEquiv ω' ⟨j, h⟩)) =
        fun j : Fin n => if h : j = i then (0 : ℝ) else (E₁ j).val (ω' ⟨j, h⟩) := by
    ext j
    by_cases h : j = i
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact FinRV.val_cast (hagree j h) (ω' ⟨j, h⟩)
  rw [hp, hv]

/-- Single-coordinate replacement identity: when `E₁` and `E₂` agree on all coordinates `j ≠ i`,
and `Φ t x` does not depend on `x i`, replacing `E₁ i` by `E₂ i` simply replaces the inner
one-variable expectation. -/
theorem expectProd_replace_coord {n : ℕ} (E₁ E₂ : Ensemble n) (i : Fin n)
    (hagree : ∀ j : Fin n, j ≠ i → E₁ j = E₂ j)
    (Φ : ℝ → (Fin n → ℝ) → ℝ)
    (hindep : ∀ t x s, Φ t (Function.update x i s) = Φ t x) :
    expectProd E₁ (fun x => Φ (x i) x) - expectProd E₂ (fun x => Φ (x i) x) =
      expectProd E₁ (fun x => (E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x)) := by
  have hstep : ∀ (E : Ensemble n) (X : FinRV),
      (∀ j : Fin n, j ≠ i → E j = E₁ j) →
      expectProd E (fun x => X.expect (fun t => Φ t x)) =
        expectProd E₁ (fun x => X.expect (fun t => Φ t x)) := by
    intro E X hE
    refine expectProd_eq_of_indep E E₁ i hE ?_
    intro x s
    unfold FinRV.expect
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [hindep]
  have hinner : ∀ (E : Ensemble n),
      expectProd E (fun x => Φ (x i) x) =
        expectProd E (fun x => (E i).expect (fun t => Φ t x)) := by
    intro E
    rw [expectProd_split_coord E i (fun x => Φ (x i) x)]
    rw [expectProd_split_coord E i (fun x => (E i).expect (fun t => Φ t x))]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    congr 1
    have hpt1 :
        (fun t => Φ (if h : i = i then t else (E i).val (ω' ⟨i, h⟩))
            (fun j => if h : j = i then t else (E j).val (ω' ⟨j, h⟩))) =
        fun t => Φ t (fun j => if h : j = i then 0 else (E j).val (ω' ⟨j, h⟩)) := by
      ext t
      simp only [dite_true]
      have hu : (fun j => if h : j = i then t else (E j).val (ω' ⟨j, h⟩)) =
          Function.update (fun j => if h : j = i then 0 else (E j).val (ω' ⟨j, h⟩)) i t := by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [Function.update, h]
      rw [hu, hindep]
    have hpt2 :
        (fun s => (E i).expect (fun t =>
            Φ t (fun j => if h : j = i then s else (E j).val (ω' ⟨j, h⟩)))) =
        fun _ => (E i).expect (fun t =>
            Φ t (fun j => if h : j = i then 0 else (E j).val (ω' ⟨j, h⟩))) := by
      ext s
      unfold FinRV.expect
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      have hu : (fun j => if h : j = i then s else (E j).val (ω' ⟨j, h⟩)) =
          Function.update (fun j => if h : j = i then 0 else (E j).val (ω' ⟨j, h⟩)) i s := by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [Function.update, h]
      rw [hu, hindep]
    rw [hpt1, hpt2, FinRV.expect_const]
  rw [hinner E₁, hinner E₂, hstep E₂ (E₂ i) (fun j hj => (hagree j hj).symm), expectProd_sub]

/-- Independence factorization: if `G` does not depend on coordinate `i`, then
`𝔼[h(X_i) · G(X)] = 𝔼[h(X_i)] · 𝔼[G(X)]`. -/
theorem expectProd_mul_indep {n : ℕ} (E : Ensemble n) (i : Fin n) (h : ℝ → ℝ)
    {G : (Fin n → ℝ) → ℝ} (hindep : ∀ x t, G (Function.update x i t) = G x) :
    expectProd E (fun x => h (x i) * G x) = (E i).expect h * expectProd E G := by
  rw [expectProd_split_coord E i (fun x => h (x i) * G x),
      expectProd_split_coord E i G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have hG : ∀ s : ℝ,
      G (fun j => if h' : j = i then s else (E j).val (ω' ⟨j, h'⟩)) =
        G (fun j => if h' : j = i then 0 else (E j).val (ω' ⟨j, h'⟩)) := by
    intro s
    have hu : (fun j => if h' : j = i then s else (E j).val (ω' ⟨j, h'⟩)) =
        Function.update (fun j => if h' : j = i then 0 else (E j).val (ω' ⟨j, h'⟩)) i s := by
      ext j
      by_cases h' : j = i
      · subst h'; simp
      · simp [Function.update, h']
    rw [hu, hindep]
  have h1 :
      (E i).expect (fun t =>
          h (if h' : i = i then t else (E i).val (ω' ⟨i, h'⟩)) *
            G (fun j => if h' : j = i then t else (E j).val (ω' ⟨j, h'⟩))) =
        G (fun j => if h' : j = i then 0 else (E j).val (ω' ⟨j, h'⟩)) * (E i).expect h := by
    have hpt :
        (fun t => h (if h' : i = i then t else (E i).val (ω' ⟨i, h'⟩)) *
            G (fun j => if h' : j = i then t else (E j).val (ω' ⟨j, h'⟩))) =
        fun t => G (fun j => if h' : j = i then 0 else (E j).val (ω' ⟨j, h'⟩)) * h t := by
      ext t
      simp only [dite_true]
      rw [hG t, mul_comm]
    rw [hpt, FinRV.expect_const_mul]
  have h2 :
      (E i).expect (fun t => G (fun j => if h' : j = i then t else (E j).val (ω' ⟨j, h'⟩))) =
        G (fun j => if h' : j = i then 0 else (E j).val (ω' ⟨j, h'⟩)) := by
    have hpt :
        (fun t => G (fun j => if h' : j = i then t else (E j).val (ω' ⟨j, h'⟩))) =
        fun _ => G (fun j => if h' : j = i then 0 else (E j).val (ω' ⟨j, h'⟩)) := by
      ext t; exact hG t
    rw [hpt, FinRV.expect_const]
  rw [h1, h2]
  ring

/-- Expectation of a product of coordinatewise functions factors across coordinates. -/
theorem expectProd_prod_coords {n : ℕ} (E : Ensemble n) (g : Fin n → ℝ → ℝ) :
    expectProd E (fun x => ∏ i : Fin n, g i (x i)) = ∏ i : Fin n, (E i).expect (g i) := by
  unfold expectProd FinRV.expect prodProb prodVal
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => (E i).prob k * g i ((E i).val k))).symm

/-- Monomial expectation under a standardized ensemble: `1` if `S = ∅`, else `0`. -/
theorem expectProd_monomial {n : ℕ} {E : Ensemble n} (hE : IsStandardEnsemble E)
    (S : Finset (Fin n)) :
    expectProd E (monomial S) = if S = ∅ then 1 else 0 := by
  have hpt : monomial S = fun x => ∏ i : Fin n, (fun i t => if i ∈ S then t else 1) i (x i) := by
    ext x
    unfold monomial
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hpt, expectProd_prod_coords E (fun i t => if i ∈ S then t else 1)]
  by_cases hS : S = ∅
  · subst hS
    simp only [ite_true, Finset.notMem_empty, ite_false]
    refine Finset.prod_eq_one fun i _ => (E i).expect_const 1
  · simp only [hS, ite_false]
    rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [hi, ite_true]
    exact (hE i).mean_zero

/-- Orthogonality of multilinear monomials under any standardized product ensemble. -/
theorem expectProd_monomial_mul {n : ℕ} {E : Ensemble n} (hE : IsStandardEnsemble E)
    (S T : Finset (Fin n)) :
    expectProd E (fun x => monomial S x * monomial T x) = if S = T then 1 else 0 := by
  let g : Fin n → ℝ → ℝ := fun i t => (if i ∈ S then t else 1) * (if i ∈ T then t else 1)
  have hpt : (fun x => monomial S x * monomial T x) = fun x => ∏ i : Fin n, g i (x i) := by
    ext x
    unfold monomial
    simp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.univ_inter]
  rw [hpt, expectProd_prod_coords E g]
  simp only [g]
  by_cases hST : S = T
  · subst hST
    simp only [ite_true]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      have hsq : (fun t : ℝ => t * t) = fun t => t ^ 2 := by ext t; ring
      rw [hsq]
      exact (hE i).second_moment_one
    · simp only [hi, ite_false, mul_one]
      exact (E i).expect_const 1
  · simp only [hST, ite_false]
    have hdiff : ∃ i : Fin n, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      exact ⟨fun hiS => (hall i).1 hiS, fun hiT => by_contra fun hiS => (hall i).2 hiS hiT⟩
    rcases hdiff with ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hiS, hiT, ite_true, ite_false, mul_one]
      exact (hE i).mean_zero
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hiS, hiT, ite_true, ite_false, one_mul]
      exact (hE i).mean_zero

/-- The expectation of `evalPoly Q` under any standardized ensemble is its constant term `Q ∅`. -/
theorem expectProd_evalPoly {n : ℕ} {E : Ensemble n} (hE : IsStandardEnsemble E)
    (Q : Finset (Fin n) → ℝ) :
    expectProd E (evalPoly Q) = Q ∅ := by
  unfold evalPoly
  rw [expectProd_sum]
  simp_rw [expectProd_const_mul, expectProd_monomial hE]
  simp

/-- Parseval's identity for any standardized product ensemble: `𝔼[Q(X)^2] = l2Sq Q`. -/
theorem expectProd_evalPoly_sq {n : ℕ} {E : Ensemble n} (hE : IsStandardEnsemble E)
    (Q : Finset (Fin n) → ℝ) :
    expectProd E (fun x => (evalPoly Q x) ^ 2) = l2Sq Q := by
  have hpt : (fun x => (evalPoly Q x) ^ 2) =
      fun x => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (Q S * Q T) * (monomial S x * monomial T x) := by
    ext x
    unfold evalPoly
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hpt, expectProd_sum]
  unfold l2Sq
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [expectProd_sum]
  simp_rw [expectProd_const_mul, expectProd_monomial_mul hE]
  simp [sq]

/-- Inner product Parseval identity: `𝔼[P(X) Q(X)] = ∑_S P(S) Q(S)`. -/
theorem expectProd_evalPoly_mul {n : ℕ} {E : Ensemble n} (hE : IsStandardEnsemble E)
    (P Q : Finset (Fin n) → ℝ) :
    expectProd E (fun x => evalPoly P x * evalPoly Q x) =
      ∑ S : Finset (Fin n), P S * Q S := by
  have hpt : (fun x => evalPoly P x * evalPoly Q x) =
      fun x => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (P S * Q T) * (monomial S x * monomial T x) := by
    ext x
    unfold evalPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hpt, expectProd_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [expectProd_sum]
  simp_rw [expectProd_const_mul, expectProd_monomial_mul hE]
  simp

/-- Centered second moment equals `variance Q`. -/
theorem expectProd_centered_sq {n : ℕ} {E : Ensemble n} (hE : IsStandardEnsemble E)
    (Q : Finset (Fin n) → ℝ) :
    expectProd E (fun x => (evalPoly Q x - Q ∅) ^ 2) = variance Q := by
  have hpt : (fun x => (evalPoly Q x - Q ∅) ^ 2) =
      fun x => ((evalPoly Q x) ^ 2 - (2 * Q ∅) * evalPoly Q x) + (Q ∅) ^ 2 := by
    ext x; ring
  rw [hpt, expectProd_add, expectProd_sub, expectProd_const_mul, expectProd_const,
    expectProd_evalPoly_sq hE, expectProd_evalPoly hE, l2Sq_eq_const_add_variance]
  ring

/-! ## Section 3: Hypercontractivity definition and concrete ensembles -/

/-- One-variable `(2, 4)`-hypercontractivity with parameter `C ≥ 1`:
`𝔼[(a + b X)^4] ≤ (a^2 + C b^2)^2` for all `a, b ∈ ℝ`. -/
structure IsHypercontractive24 (X : FinRV) (C : ℝ) : Prop extends IsStandardRV X where
  -- Hypercontractivity constant satisfies `1 ≤ C`.
  one_le_const : 1 ≤ C
  -- Exact 1-variable `(2, 4)`-hypercontractive inequality.
  two_four_ineq : ∀ a b : ℝ,
    X.expect (fun t => (a + b * t) ^ 4) ≤ (a ^ 2 + C * b ^ 2) ^ 2

/-- Sharp 1-variable `(2, 4)`-hypercontractivity for symmetric variables (`𝔼[X^3] = 0`):
any `C ≥ max 3 (√B)` suffices when `𝔼[X^4] ≤ B`. -/
theorem isHypercontractive24_of_symmetric {X : FinRV} (hX : IsStandardRV X)
    (hsym : X.expect (fun t => t ^ 3) = 0) {B : ℝ}
    (hB : X.expect (fun t => t ^ 4) ≤ B) :
    IsHypercontractive24 X (max 3 (Real.sqrt B)) where
  mean_zero := hX.mean_zero
  second_moment_one := hX.second_moment_one
  one_le_const := le_trans (by norm_num : (1 : ℝ) ≤ 3) (le_max_left _ _)
  two_four_ineq := by
    intro a b
    have hexp :
        X.expect (fun t => (a + b * t) ^ 4) =
          a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4 * X.expect (fun t => t ^ 4) := by
      have hpt : (fun t => (a + b * t) ^ 4) =
          fun t => (((a ^ 4 + (4 * a ^ 3 * b) * t) + (6 * a ^ 2 * b ^ 2) * t ^ 2) +
            (4 * a * b ^ 3) * t ^ 3) + b ^ 4 * t ^ 4 := by
        ext t; ring
      rw [hpt, X.expect_add, X.expect_add, X.expect_add, X.expect_add,
        X.expect_const, X.expect_const_mul, X.expect_const_mul, X.expect_const_mul,
        X.expect_const_mul, hX.mean_zero, hX.second_moment_one, hsym]
      ring
    rw [hexp]
    set C := max 3 (Real.sqrt B)
    have hC3 : 3 ≤ C := le_max_left _ _
    have hBnn : 0 ≤ B := le_trans (by norm_num) (hX.one_le_fourth_moment.trans hB)
    have hC2 : B ≤ C ^ 2 := by
      have h1 : Real.sqrt B ≤ C := le_max_right _ _
      calc
        B = (Real.sqrt B) ^ 2 := (Real.sq_sqrt hBnn).symm
        _ ≤ C ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg B]) h1
    have hdiff :
        (a ^ 2 + C * b ^ 2) ^ 2 - (a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4 * B) =
          2 * (C - 3) * (a ^ 2 * b ^ 2) + (C ^ 2 - B) * b ^ 4 := by ring
    have hnn1 : 0 ≤ 2 * (C - 3) * (a ^ 2 * b ^ 2) := by
      have : 0 ≤ C - 3 := by linarith
      positivity
    have hnn2 : 0 ≤ (C ^ 2 - B) * b ^ 4 := by
      have : 0 ≤ C ^ 2 - B := by linarith
      positivity
    have hmul : b ^ 4 * X.expect (fun t => t ^ 4) ≤ b ^ 4 * B :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    linarith

/-- General 1-variable `(2, 4)`-hypercontractivity without symmetry:
for ANY standardized `X` with `𝔼[X^4] ≤ B`, `C = 3 + √B` satisfies `IsHypercontractive24 X C`. -/
theorem isHypercontractive24_of_fourth_moment {X : FinRV} (hX : IsStandardRV X)
    {B : ℝ} (hB : X.expect (fun t => t ^ 4) ≤ B) :
    IsHypercontractive24 X (3 + Real.sqrt B) where
  mean_zero := hX.mean_zero
  second_moment_one := hX.second_moment_one
  one_le_const := by linarith [Real.sqrt_nonneg B]
  two_four_ineq := by
    intro a b
    have hexp :
        X.expect (fun t => (a + b * t) ^ 4) =
          a ^ 4 + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 * X.expect (fun t => t ^ 3) +
            b ^ 4 * X.expect (fun t => t ^ 4) := by
      have hpt : (fun t => (a + b * t) ^ 4) =
          fun t => (((a ^ 4 + (4 * a ^ 3 * b) * t) + (6 * a ^ 2 * b ^ 2) * t ^ 2) +
            (4 * a * b ^ 3) * t ^ 3) + b ^ 4 * t ^ 4 := by
        ext t; ring
      rw [hpt, X.expect_add, X.expect_add, X.expect_add, X.expect_add,
        X.expect_const, X.expect_const_mul, X.expect_const_mul, X.expect_const_mul,
        X.expect_const_mul, hX.mean_zero, hX.second_moment_one]
      ring
    rw [hexp]
    have hBnn : 0 ≤ B := le_trans (by norm_num) (hX.one_le_fourth_moment.trans hB)
    have h3 : |X.expect (fun t => t ^ 3)| ≤ Real.sqrt B := by
      calc
        |X.expect (fun t => t ^ 3)| ≤ X.expect (fun t => |t ^ 3|) := X.abs_expect_le _
        _ = X.expect (fun t => |t| ^ 3) := by
              congr 1; ext t; exact abs_pow t 3
        _ ≤ Real.sqrt B := hX.expect_abs_cube_le_sqrt hB
    have hterm3 : 4 * a * b ^ 3 * X.expect (fun t => t ^ 3) ≤
        4 * Real.sqrt B * |a * b| * b ^ 2 := by
      have h1 : 4 * a * b ^ 3 * X.expect (fun t => t ^ 3) ≤
          |4 * a * b ^ 3 * X.expect (fun t => t ^ 3)| := le_abs_self _
      have h2 : |4 * a * b ^ 3 * X.expect (fun t => t ^ 3)| =
          4 * |a * b| * b ^ 2 * |X.expect (fun t => t ^ 3)| := by
        have hrew : 4 * a * b ^ 3 * X.expect (fun t => t ^ 3) =
            4 * (a * b) * (b ^ 2) * X.expect (fun t => t ^ 3) := by ring
        rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg (sq_nonneg b)]
      have h3' : 4 * |a * b| * b ^ 2 * |X.expect (fun t => t ^ 3)| ≤
          4 * |a * b| * b ^ 2 * Real.sqrt B :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have hterm4 : b ^ 4 * X.expect (fun t => t ^ 4) ≤ b ^ 4 * B :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    set s := Real.sqrt B
    have hs : 0 ≤ s := Real.sqrt_nonneg B
    have hs2 : s ^ 2 = B := Real.sq_sqrt hBnn
    have hsq_ab : |a * b| ^ 2 = a ^ 2 * b ^ 2 := by
      rw [sq_abs]; ring
    have hcomplete :
        0 ≤ 2 * s * (|a * b| - b ^ 2) ^ 2 + (9 + 4 * s) * b ^ 4 := by
      positivity
    have hident :
        (a ^ 2 + (3 + s) * b ^ 2) ^ 2 -
          (a ^ 4 + 6 * a ^ 2 * b ^ 2 + 4 * s * |a * b| * b ^ 2 + b ^ 4 * B) =
        2 * s * (|a * b| - b ^ 2) ^ 2 + (9 + 4 * s) * b ^ 4 := by
      have h1 : 2 * s * (|a * b| - b ^ 2) ^ 2 =
          2 * s * |a * b| ^ 2 - 4 * s * |a * b| * b ^ 2 + 2 * s * b ^ 4 := by ring
      rw [h1, hsq_ab, ← hs2]
      ring
    linarith

/-- Uniform `±1` Rademacher random variable. -/
def rademacherRV : FinRV where
  support := 2
  val := ![1, -1]
  prob := ![1 / 2, 1 / 2]
  prob_nonneg := by
    intro k; fin_cases k <;> norm_num
  sum_prob := by
    simp [Fin.sum_univ_two]
    norm_num

/-- Product ensemble of `n` independent uniform `±1` Rademacher bits. -/
def rademacherEnsemble (n : ℕ) : Ensemble n := fun _ => rademacherRV

/-- `rademacherRV` is standardized. -/
theorem rademacherRV_isStandard : IsStandardRV rademacherRV where
  mean_zero := by
    unfold FinRV.expect rademacherRV
    simp [Fin.sum_univ_two]
  second_moment_one := by
    unfold FinRV.expect rademacherRV
    simp [Fin.sum_univ_two]
    norm_num

/-- `rademacherRV` has third moment `0`. -/
theorem rademacherRV_third_moment : rademacherRV.expect (fun t => t ^ 3) = 0 := by
  unfold FinRV.expect rademacherRV
  simp [Fin.sum_univ_two]
  norm_num

/-- `rademacherRV` has fourth moment `1`. -/
theorem rademacherRV_fourth_moment : rademacherRV.expect (fun t => t ^ 4) = 1 := by
  unfold FinRV.expect rademacherRV
  simp [Fin.sum_univ_two]
  norm_num

/-- `rademacherRV` has third absolute moment `1`. -/
theorem rademacherRV_abs_third_moment : rademacherRV.expect (fun t => |t| ^ 3) = 1 := by
  unfold FinRV.expect rademacherRV
  simp [Fin.sum_univ_two]
  norm_num

/-- `rademacherRV` is `(2, 4)`-hypercontractive with the sharp Bonami–Beckner constant `3`. -/
theorem rademacherRV_hypercontractive : IsHypercontractive24 rademacherRV 3 := by
  have h := isHypercontractive24_of_symmetric rademacherRV_isStandard
    rademacherRV_third_moment (le_of_eq rademacherRV_fourth_moment)
  have hmax : max (3 : ℝ) (Real.sqrt 1) = 3 := by
    rw [Real.sqrt_one, max_eq_left (by norm_num)]
  rwa [hmax] at h

/-- Three-point discrete Gaussian `{-√3, 0, +√3}` with probabilities `(1/6, 2/3, 1/6)`,
matching the first four moments `(0, 1, 0, 3)` of `N(0, 1)` exactly. -/
noncomputable def discreteGauss3RV : FinRV where
  support := 3
  val := ![-Real.sqrt 3, 0, Real.sqrt 3]
  prob := ![1 / 6, 2 / 3, 1 / 6]
  prob_nonneg := by
    intro k; fin_cases k <;> norm_num
  sum_prob := by
    simp [Fin.sum_univ_three]
    norm_num

/-- Product ensemble of `n` independent three-point moment-matched discrete Gaussians. -/
noncomputable def discreteGauss3Ensemble (n : ℕ) : Ensemble n := fun _ => discreteGauss3RV

/-- `discreteGauss3RV` is standardized (`𝔼[G] = 0`, `𝔼[G^2] = 1`). -/
theorem discreteGauss3RV_isStandard : IsStandardRV discreteGauss3RV where
  mean_zero := by
    unfold FinRV.expect discreteGauss3RV
    simp [Fin.sum_univ_three]
  second_moment_one := by
    unfold FinRV.expect discreteGauss3RV
    simp [Fin.sum_univ_three]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- `discreteGauss3RV` has third moment `0`. -/
theorem discreteGauss3RV_third_moment : discreteGauss3RV.expect (fun t => t ^ 3) = 0 := by
  unfold FinRV.expect discreteGauss3RV
  simp [Fin.sum_univ_three]
  ring

/-- `discreteGauss3RV` has fourth moment `3` (matching `N(0, 1)`). -/
theorem discreteGauss3RV_fourth_moment : discreteGauss3RV.expect (fun t => t ^ 4) = 3 := by
  unfold FinRV.expect discreteGauss3RV
  simp [Fin.sum_univ_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    calc
      Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hsq]
      _ = 9 := by norm_num
  nlinarith

/-- `discreteGauss3RV` is `(2, 4)`-hypercontractive with the sharp constant `3`. -/
theorem discreteGauss3RV_hypercontractive : IsHypercontractive24 discreteGauss3RV 3 := by
  have h := isHypercontractive24_of_symmetric discreteGauss3RV_isStandard
    discreteGauss3RV_third_moment (le_of_eq discreteGauss3RV_fourth_moment)
  have hle : Real.sqrt 3 ≤ 3 := by
    calc
      Real.sqrt 3 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : max (3 : ℝ) (Real.sqrt 3) = 3 := max_eq_left hle
  rwa [hmax] at h

/-- Standardized `m`-bit binomial CLT approximation `(1/√m) ∑_{j=1}^m X_j` of `N(0, 1)`,
represented as a finite-support random variable over `2^m` equally likely bitstrings. -/
noncomputable def stdBinomRV (m : ℕ) : FinRV where
  support := Fintype.card (SampleSpace (rademacherEnsemble m))
  val := fun k =>
    let ω := (Fintype.equivFin (SampleSpace (rademacherEnsemble m))).symm k
    (Real.sqrt m)⁻¹ * ∑ j : Fin m, prodVal (rademacherEnsemble m) ω j
  prob := fun k =>
    let ω := (Fintype.equivFin (SampleSpace (rademacherEnsemble m))).symm k
    prodProb (rademacherEnsemble m) ω
  prob_nonneg := fun k => prodProb_nonneg (rademacherEnsemble m) _
  sum_prob := by
    let e := Fintype.equivFin (SampleSpace (rademacherEnsemble m))
    simpa [e] using (Equiv.sum_comp e.symm (prodProb (rademacherEnsemble m))).trans
      (sum_prodProb (rademacherEnsemble m))

/-- Product ensemble of `n` independent standardized `m`-bit binomial CLT variables. -/
noncomputable def stdBinomEnsemble (m n : ℕ) : Ensemble n := fun _ => stdBinomRV m

/-- Expectation under `stdBinomRV m` equals the product expectation of the normalized sum
of `m` independent Rademacher bits. -/
theorem stdBinomRV_expect_eq (m : ℕ) (g : ℝ → ℝ) :
    (stdBinomRV m).expect g =
      expectProd (rademacherEnsemble m)
        (fun x => g ((Real.sqrt m)⁻¹ * ∑ j : Fin m, x j)) := by
  unfold FinRV.expect stdBinomRV expectProd
  let e := Fintype.equivFin (SampleSpace (rademacherEnsemble m))
  exact Equiv.sum_comp e.symm
    (fun ω => prodProb (rademacherEnsemble m) ω *
      g ((Real.sqrt m)⁻¹ * ∑ j : Fin m, prodVal (rademacherEnsemble m) ω j))

/-- The linear polynomial `x ↦ (1/√m) ∑_j x_j` represented in multilinear coefficients. -/
noncomputable def avgLinearPoly (m : ℕ) : Finset (Fin m) → ℝ :=
  fun S => if S.card = 1 then (Real.sqrt m)⁻¹ else 0

/-- Evaluation of `avgLinearPoly m` equals `(1/√m) ∑_j x_j`. -/
theorem evalPoly_avgLinearPoly (m : ℕ) (x : Fin m → ℝ) :
    evalPoly (avgLinearPoly m) x = (Real.sqrt m)⁻¹ * ∑ j : Fin m, x j := by
  unfold evalPoly avgLinearPoly
  have h1 :
      (∑ S : Finset (Fin m), (if S.card = 1 then (Real.sqrt m)⁻¹ else 0) * monomial S x) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = 1),
          (Real.sqrt m)⁻¹ * monomial S x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : S.card = 1 <;> simp [h]
  rw [h1, Finset.mul_sum]
  refine (Finset.sum_bij (fun j _ => ({j} : Finset (Fin m))) ?_ ?_ ?_ ?_).symm
  · intro j _; simp
  · intro j₁ _ j₂ _ hEq; exact Finset.singleton_injective hEq
  · intro S hS
    rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2 with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · intro j _; simp [monomial]

/-- `stdBinomRV m` is standardized for every `m ≥ 1`. -/
theorem stdBinomRV_isStandard {m : ℕ} (hm : 1 ≤ m) : IsStandardRV (stdBinomRV m) where
  mean_zero := by
    rw [stdBinomRV_expect_eq]
    have hstd : IsStandardEnsemble (rademacherEnsemble m) := fun _ => rademacherRV_isStandard
    have hpt : (fun x : Fin m → ℝ => (Real.sqrt m)⁻¹ * ∑ j : Fin m, x j) =
        evalPoly (avgLinearPoly m) := by
      ext x; exact (evalPoly_avgLinearPoly m x).symm
    rw [hpt, expectProd_evalPoly hstd]
    simp [avgLinearPoly]
  second_moment_one := by
    rw [stdBinomRV_expect_eq]
    have hstd : IsStandardEnsemble (rademacherEnsemble m) := fun _ => rademacherRV_isStandard
    have hpt : (fun x : Fin m → ℝ => ((Real.sqrt m)⁻¹ * ∑ j : Fin m, x j) ^ 2) =
        fun x => (evalPoly (avgLinearPoly m) x) ^ 2 := by
      ext x; rw [evalPoly_avgLinearPoly]
    rw [hpt, expectProd_evalPoly_sq hstd]
    unfold l2Sq avgLinearPoly
    have hfilt :
        (∑ S : Finset (Fin m), (if S.card = 1 then (Real.sqrt m)⁻¹ else (0 : ℝ)) ^ 2) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = 1),
            ((Real.sqrt m)⁻¹) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : S.card = 1 <;> simp [h]
    rw [hfilt]
    have hbij :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = 1),
            ((Real.sqrt m)⁻¹) ^ 2) =
          ∑ _j : Fin m, ((Real.sqrt m)⁻¹) ^ 2 := by
      refine (Finset.sum_bij (fun j _ => ({j} : Finset (Fin m))) ?_ ?_ ?_ ?_).symm
      · intro j _; simp
      · intro j₁ _ j₂ _ hEq; exact Finset.singleton_injective hEq
      · intro S hS
        rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2 with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ j, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [inv_pow, Real.sq_sqrt (le_of_lt hmpos)]
    exact mul_inv_cancel₀ (ne_of_gt hmpos)

/-- `stdBinomRV m` has third moment `0` (by sign-flip symmetry of Rademacher bits). -/
theorem stdBinomRV_third_moment (m : ℕ) : (stdBinomRV m).expect (fun t => t ^ 3) = 0 := by
  rw [stdBinomRV_expect_eq]
  have hneg :
      expectProd (rademacherEnsemble m)
        (fun x => ((Real.sqrt m)⁻¹ * ∑ j : Fin m, x j) ^ 3) =
      - expectProd (rademacherEnsemble m)
        (fun x => ((Real.sqrt m)⁻¹ * ∑ j : Fin m, x j) ^ 3) := by
    unfold expectProd prodProb prodVal rademacherEnsemble rademacherRV
    let flip : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
      Equiv.piCongrRight fun _ =>
        { toFun := fun k => ⟨1 - k.1, by omega⟩
          invFun := fun k => ⟨1 - k.1, by omega⟩
          left_inv := fun k => by ext; dsimp; omega
          right_inv := fun k => by ext; dsimp; omega }
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    have hp : (∏ i : Fin m, (![1 / 2, 1 / 2] : Fin 2 → ℝ) (flip ω i)) =
        ∏ i : Fin m, (![1 / 2, 1 / 2] : Fin 2 → ℝ) (ω i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      match h : ω i with
      | ⟨0, _⟩ => simp [flip, h]
      | ⟨1, _⟩ => simp [flip, h]
    have hv : (∑ j : Fin m, (![1, -1] : Fin 2 → ℝ) (flip ω j)) =
        -(∑ j : Fin m, (![1, -1] : Fin 2 → ℝ) (ω j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      match h : ω j with
      | ⟨0, _⟩ => simp [flip, h]
      | ⟨1, _⟩ => simp [flip, h]
    rw [hp, hv]
    ring
  linarith

/-! ## Section 4: Exact Bonami–Beckner `(2, 4)`-Hypercontractivity -/

/-- Noise-operator form of Bonami–Beckner `(2, 4)`-hypercontractivity for arbitrary product
ensembles: if every coordinate is `(2, 4)`-hypercontractive with constant `C` and
`C * ρ^2 ≤ 1`, then `√(𝔼[(T_ρ Q)^4]) ≤ ‖Q‖_2^2`. -/
theorem moo10_bonami_2_4_noise_sqrt {n : ℕ} {E : Ensemble n} {C ρ : ℝ}
    (hE : ∀ i : Fin n, IsHypercontractive24 (E i) C) (hρ : C * ρ ^ 2 ≤ 1)
    (Q : Finset (Fin n) → ℝ) :
    Real.sqrt (expectProd E (fun x => (evalPoly (noisePoly ρ Q) x) ^ 4)) ≤ l2Sq Q := by
  induction n with
  | zero =>
    rw [expectProd_zero]
    have hval : evalPoly (noisePoly ρ Q) Fin.elim0 = Q ∅ := by
      unfold evalPoly noisePoly
      rw [Fintype.sum_eq_single (∅ : Finset (Fin 0))]
      · simp
      · intro S hS; exact (hS (Finset.eq_empty_of_isEmpty S)).elim
    have hl2 : l2Sq Q = (Q ∅) ^ 2 := by
      unfold l2Sq
      rw [Fintype.sum_eq_single (∅ : Finset (Fin 0))]
      intro S hS; exact (hS (Finset.eq_empty_of_isEmpty S)).elim
    rw [hval, hl2]
    have h4 : (Q ∅) ^ 4 = ((Q ∅) ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (sq_nonneg _)]
  | succ n ih =>
    rw [expectProd_cons]
    let E' : Ensemble n := fun j => E j.succ
    let U := polyHeadFree (noisePoly ρ Q)
    let V := polyHeadCoeff (noisePoly ρ Q)
    have hstep1 :
        expectProd E' (fun y => (E 0).expect (fun a => (evalPoly (noisePoly ρ Q) (Fin.cons a y)) ^ 4))
          ≤ expectProd E' (fun y => ((evalPoly U y) ^ 2 + C * (evalPoly V y) ^ 2) ^ 2) := by
      refine expectProd_mono E' fun y => ?_
      have hpt : (fun a => (evalPoly (noisePoly ρ Q) (Fin.cons a y)) ^ 4) =
          fun a => (evalPoly U y + evalPoly V y * a) ^ 4 := by
        ext a
        rw [evalPoly_cons_decomp]
        ring
      rw [hpt]
      exact (hE 0).two_four_ineq (evalPoly U y) (evalPoly V y)
    have hmink :
        Real.sqrt (expectProd E' (fun y => ((evalPoly U y) ^ 2 + C * (evalPoly V y) ^ 2) ^ 2)) ≤
          Real.sqrt (expectProd E' (fun y => ((evalPoly U y) ^ 2) ^ 2)) +
          Real.sqrt (expectProd E' (fun y => (C * (evalPoly V y) ^ 2) ^ 2)) :=
      expectProd_minkowski_l2 E' (fun y => (evalPoly U y) ^ 2) (fun y => C * (evalPoly V y) ^ 2)
    have hU :
        Real.sqrt (expectProd E' (fun y => ((evalPoly U y) ^ 2) ^ 2)) ≤
          l2Sq (polyHeadFree Q) := by
      have hUeq : U = noisePoly ρ (polyHeadFree Q) := polyHeadFree_noisePoly ρ Q
      have h4 : (fun y => ((evalPoly U y) ^ 2) ^ 2) =
          fun y => (evalPoly (noisePoly ρ (polyHeadFree Q)) y) ^ 4 := by
        ext y; rw [hUeq]; ring
      rw [h4]
      exact ih (fun j => hE j.succ) (polyHeadFree Q)
    have hCnn : 0 ≤ C := le_trans (by norm_num) (hE 0).one_le_const
    have hV :
        Real.sqrt (expectProd E' (fun y => (C * (evalPoly V y) ^ 2) ^ 2)) ≤
          l2Sq (polyHeadCoeff Q) := by
      have hVeq : ∀ y, evalPoly V y = ρ * evalPoly (noisePoly ρ (polyHeadCoeff Q)) y := by
        intro y
        change evalPoly (polyHeadCoeff (noisePoly ρ Q)) y = _
        rw [polyHeadCoeff_noisePoly, evalPoly_const_mul]
      have h4 : (fun y => (C * (evalPoly V y) ^ 2) ^ 2) =
          fun y => (C * ρ ^ 2) ^ 2 * (evalPoly (noisePoly ρ (polyHeadCoeff Q)) y) ^ 4 := by
        ext y; rw [hVeq y]; ring
      rw [h4, expectProd_const_mul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg hCnn (sq_nonneg ρ))]
      have hihV := ih (fun j => hE j.succ) (polyHeadCoeff Q)
      calc
        C * ρ ^ 2 * Real.sqrt (expectProd E' (fun y =>
            (evalPoly (noisePoly ρ (polyHeadCoeff Q)) y) ^ 4))
            ≤ 1 * l2Sq (polyHeadCoeff Q) :=
              mul_le_mul hρ hihV (Real.sqrt_nonneg _) (by norm_num)
        _ = l2Sq (polyHeadCoeff Q) := one_mul _
    calc
      Real.sqrt (expectProd E' (fun y => (E 0).expect (fun a =>
          (evalPoly (noisePoly ρ Q) (Fin.cons a y)) ^ 4)))
          ≤ Real.sqrt (expectProd E' (fun y =>
              ((evalPoly U y) ^ 2 + C * (evalPoly V y) ^ 2) ^ 2)) :=
            Real.sqrt_le_sqrt hstep1
      _ ≤ Real.sqrt (expectProd E' (fun y => ((evalPoly U y) ^ 2) ^ 2)) +
          Real.sqrt (expectProd E' (fun y => (C * (evalPoly V y) ^ 2) ^ 2)) := hmink
      _ ≤ l2Sq (polyHeadFree Q) + l2Sq (polyHeadCoeff Q) := add_le_add hU hV
      _ = l2Sq Q := (l2Sq_cons_decomp Q).symm

/-- Exact Bonami–Beckner `(2, 4)`-hypercontractivity for arbitrary degree-`≤ d` multilinear
polynomials over arbitrary `(2, 4)`-hypercontractive product ensembles (`√(𝔼[Q^4]) ≤ C^d ‖Q‖_2^2`). -/
theorem moo10_bonami_2_4_hypercontractivity_sqrt {n d : ℕ} {E : Ensemble n} {C : ℝ}
    (hC : 1 ≤ C) (hE : ∀ i : Fin n, IsHypercontractive24 (E i) C)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d) :
    Real.sqrt (expectProd E (fun x => (evalPoly Q x) ^ 4)) ≤ C ^ d * l2Sq Q := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  set ρ := (Real.sqrt C)⁻¹
  have hCρ : C * ρ ^ 2 ≤ 1 := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt hCpos), mul_inv_cancel₀ (ne_of_gt hCpos)]
  let Q' : Finset (Fin n) → ℝ := fun S => (Real.sqrt C) ^ S.card * Q S
  have hnoise : noisePoly ρ Q' = Q := by
    ext S
    simp only [noisePoly, Q', ρ]
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr hCpos))),
      one_mul]
  have hmain := moo10_bonami_2_4_noise_sqrt hE hCρ Q'
  rw [hnoise] at hmain
  refine hmain.trans ?_
  unfold l2Sq Q'
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hcard : S.card ≤ d
  · have hpow : ((Real.sqrt C) ^ S.card) ^ 2 = C ^ S.card := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (le_of_lt hCpos)]
    rw [mul_pow, hpow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard) (sq_nonneg _)
  · have hQ0 : Q S = 0 := hdeg S (Nat.lt_of_not_ge hcard)
    simp [hQ0]

/-- Exact Bonami–Beckner `(2, 4)`-hypercontractivity in fourth-moment form:
`𝔼[Q(X)^4] ≤ C^(2 d) · (𝔼[Q(X)^2])^2`. -/
theorem moo10_bonami_2_4_hypercontractivity {n d : ℕ} {E : Ensemble n} {C : ℝ}
    (hC : 1 ≤ C) (hE : ∀ i : Fin n, IsHypercontractive24 (E i) C)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d) :
    expectProd E (fun x => (evalPoly Q x) ^ 4) ≤ C ^ (2 * d) * (l2Sq Q) ^ 2 := by
  have hsqrt := moo10_bonami_2_4_hypercontractivity_sqrt hC hE hdeg
  have hnn : 0 ≤ expectProd E (fun x => (evalPoly Q x) ^ 4) :=
    expectProd_nonneg E fun _ => by positivity
  have hsq := sq_le_sq'
    (by linarith [Real.sqrt_nonneg (expectProd E (fun x => (evalPoly Q x) ^ 4))]) hsqrt
  rw [Real.sq_sqrt hnn] at hsq
  calc
    expectProd E (fun x => (evalPoly Q x) ^ 4) ≤ (C ^ d * l2Sq Q) ^ 2 := hsq
    _ = C ^ (2 * d) * (l2Sq Q) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm d 2]

/-- Third absolute moment bound from `(2, 4)`-hypercontractivity and Cauchy–Schwarz:
`𝔼[|Q(X)|^3] ≤ C^d · ‖Q‖_2^2 · √(‖Q‖_2^2)`. -/
theorem expectProd_abs_cube_le_of_hypercontractive {n d : ℕ} {E : Ensemble n} {C : ℝ}
    (hC : 1 ≤ C) (hE : ∀ i : Fin n, IsHypercontractive24 (E i) C)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d) :
    expectProd E (fun x => |evalPoly Q x| ^ 3) ≤ C ^ d * l2Sq Q * Real.sqrt (l2Sq Q) := by
  have hstd : IsStandardEnsemble E := fun i => (hE i).toIsStandardRV
  have hcs := expectProd_cauchy_schwarz E (fun x => |evalPoly Q x|) (fun x => (evalPoly Q x) ^ 2)
  have h1 : (fun x => |evalPoly Q x| * (evalPoly Q x) ^ 2) = fun x => |evalPoly Q x| ^ 3 := by
    ext x; rw [← sq_abs (evalPoly Q x)]; ring
  have h2 : (fun x => |evalPoly Q x| ^ 2) = fun x => (evalPoly Q x) ^ 2 := by
    ext x; exact sq_abs _
  have h3 : (fun x => ((evalPoly Q x) ^ 2) ^ 2) = fun x => (evalPoly Q x) ^ 4 := by
    ext x; ring
  rw [h1, h2, h3, expectProd_evalPoly_sq hstd] at hcs
  have h4 := moo10_bonami_2_4_hypercontractivity hC hE hdeg
  have hsq :
      (expectProd E (fun x => |evalPoly Q x| ^ 3)) ^ 2 ≤
        (C ^ d * l2Sq Q * Real.sqrt (l2Sq Q)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h4 (l2Sq_nonneg Q)
    have hrhs : (C ^ d * l2Sq Q * Real.sqrt (l2Sq Q)) ^ 2 =
        l2Sq Q * (C ^ (2 * d) * (l2Sq Q) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (l2Sq_nonneg Q), ← pow_mul, mul_comm d 2]
      ring
    linarith
  have hnn : 0 ≤ expectProd E (fun x => |evalPoly Q x| ^ 3) :=
    expectProd_nonneg E fun _ => by positivity
  have hrhs_nn : 0 ≤ C ^ d * l2Sq Q * Real.sqrt (l2Sq Q) := by
    have hCnn : 0 ≤ C := le_trans (by norm_num) hC
    have hl2 : 0 ≤ l2Sq Q := l2Sq_nonneg Q
    positivity
  calc
    expectProd E (fun x => |evalPoly Q x| ^ 3)
        = Real.sqrt ((expectProd E (fun x => |evalPoly Q x| ^ 3)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((C ^ d * l2Sq Q * Real.sqrt (l2Sq Q)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C ^ d * l2Sq Q * Real.sqrt (l2Sq Q) := Real.sqrt_sq hrhs_nn

/-- Fourth moment of `stdBinomRV m` is at most `3` for all `m ≥ 1` (proved directly from
Rademacher `(2, 4)`-hypercontractivity!). -/
theorem stdBinomRV_fourth_moment_le_three {m : ℕ} (hm : 1 ≤ m) :
    (stdBinomRV m).expect (fun t => t ^ 4) ≤ 3 := by
  rw [stdBinomRV_expect_eq]
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 :
      expectProd (rademacherEnsemble m) (fun x => ((Real.sqrt m)⁻¹ * ∑ j : Fin m, x j) ^ 4) =
        (m : ℝ)⁻¹ ^ 2 * expectProd (rademacherEnsemble m) (fun x => (∑ j : Fin m, x j) ^ 4) := by
    have hpt : (fun x : Fin m → ℝ => ((Real.sqrt m)⁻¹ * ∑ j : Fin m, x j) ^ 4) =
        fun x => (m : ℝ)⁻¹ ^ 2 * (∑ j : Fin m, x j) ^ 4 := by
      ext x
      rw [mul_pow, inv_pow]
      have hsq4 : Real.sqrt (m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
        calc
          Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hmpos)]
      rw [hsq4, inv_pow]
    rw [hpt, expectProd_const_mul]
  rw [h4]
  -- Exact fourth moment of `∑_{j : Fin m} X_j` by direct induction on `m`!
  have hsum4 : ∀ k : ℕ,
      expectProd (rademacherEnsemble k) (fun x => (∑ j : Fin k, x j) ^ 4) ≤
        3 * (k : ℝ) ^ 2 := by
    intro k
    induction k with
    | zero =>
      rw [expectProd_zero]
      simp
    | succ k ih =>
      rw [expectProd_cons]
      have hstd : IsStandardEnsemble (rademacherEnsemble k) := fun _ => rademacherRV_isStandard
      have hpt : ∀ y : Fin k → ℝ,
          rademacherRV.expect (fun a => (∑ j : Fin (k + 1), Fin.cons a y j) ^ 4) =
            (∑ j : Fin k, y j) ^ 4 + 6 * (∑ j : Fin k, y j) ^ 2 + 1 := by
        intro y
        have hcons : ∀ a : ℝ, (∑ j : Fin (k + 1), Fin.cons a y j) = a + ∑ j : Fin k, y j := by
          intro a; rw [Fin.sum_univ_succ]; simp
        simp_rw [hcons]
        set s := ∑ j : Fin k, y j
        have hexp : (fun a : ℝ => (a + s) ^ 4) =
            fun a => (((s ^ 4 + (4 * s ^ 3) * a) + (6 * s ^ 2) * a ^ 2) +
              (4 * s) * a ^ 3) + a ^ 4 := by
          ext a; ring
        rw [hexp, rademacherRV.expect_add, rademacherRV.expect_add, rademacherRV.expect_add,
          rademacherRV.expect_add, rademacherRV.expect_const, rademacherRV.expect_const_mul,
          rademacherRV.expect_const_mul, rademacherRV.expect_const_mul,
          rademacherRV_isStandard.mean_zero, rademacherRV_isStandard.second_moment_one,
          rademacherRV_third_moment, rademacherRV_fourth_moment]
        ring
      have hfn :
          (fun y : Fin k → ℝ =>
            rademacherRV.expect (fun a => (∑ j : Fin (k + 1), Fin.cons a y j) ^ 4)) =
          fun y => ((∑ j : Fin k, y j) ^ 4 + 6 * (∑ j : Fin k, y j) ^ 2) + 1 := by
        ext y; exact hpt y
      change expectProd (rademacherEnsemble k)
        (fun y => rademacherRV.expect (fun a => (∑ j : Fin (k + 1), Fin.cons a y j) ^ 4)) ≤ _
      rw [hfn, expectProd_add, expectProd_add, expectProd_const_mul, expectProd_const]
      have h2 : expectProd (rademacherEnsemble k) (fun y => (∑ j : Fin k, y j) ^ 2) = (k : ℝ) := by
        have hlin : ∀ y : Fin k → ℝ, (∑ j : Fin k, y j) =
            evalPoly (fun S => if S.card = 1 then 1 else 0) y := by
          intro y
          unfold evalPoly
          have hfilt :
              (∑ S : Finset (Fin k), (if S.card = 1 then (1 : ℝ) else 0) * monomial S y) =
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = 1), monomial S y := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases h : S.card = 1 <;> simp [h]
          rw [hfilt]
          refine Finset.sum_bij (fun j _ => ({j} : Finset (Fin k))) ?_ ?_ ?_ ?_
          · intro j _; simp
          · intro j₁ _ j₂ _ hEq; exact Finset.singleton_injective hEq
          · intro S hS
            rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2 with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_univ j, rfl⟩
          · intro j _; simp [monomial]
        have hsq : (fun y : Fin k → ℝ => (∑ j : Fin k, y j) ^ 2) =
            fun y => (evalPoly (fun S => if S.card = 1 then 1 else 0) y) ^ 2 := by
          ext y; rw [hlin y]
        rw [hsq, expectProd_evalPoly_sq hstd]
        unfold l2Sq
        have hfilt :
            (∑ S : Finset (Fin k), (if S.card = 1 then (1 : ℝ) else 0) ^ 2) =
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = 1), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases h : S.card = 1 <;> simp [h]
        rw [hfilt]
        have hbij :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = 1), (1 : ℝ)) =
              ∑ _j : Fin k, (1 : ℝ) := by
          refine (Finset.sum_bij (fun j _ => ({j} : Finset (Fin k))) ?_ ?_ ?_ ?_).symm
          · intro j _; simp
          · intro j₁ _ j₂ _ hEq; exact Finset.singleton_injective hEq
          · intro S hS
            rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2 with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_univ j, rfl⟩
          · intro _ _; rfl
        rw [hbij]
        simp
      rw [h2]
      push_cast
      nlinarith
  have hm4 := hsum4 m
  calc
    (m : ℝ)⁻¹ ^ 2 * expectProd (rademacherEnsemble m) (fun x => (∑ j : Fin m, x j) ^ 4)
        ≤ (m : ℝ)⁻¹ ^ 2 * (3 * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hm4 (sq_nonneg _)
    _ = 3 := by
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
          field_simp [hmne]

/-- `stdBinomRV m` is `(2, 4)`-hypercontractive with the sharp constant `3` for every `m ≥ 1`. -/
theorem stdBinomRV_hypercontractive {m : ℕ} (hm : 1 ≤ m) :
    IsHypercontractive24 (stdBinomRV m) 3 := by
  have h := isHypercontractive24_of_symmetric (stdBinomRV_isStandard hm)
    (stdBinomRV_third_moment m) (stdBinomRV_fourth_moment_le_three hm)
  have hle : Real.sqrt 3 ≤ 3 := by
    calc
      Real.sqrt 3 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : max (3 : ℝ) (Real.sqrt 3) = 3 := max_eq_left hle
  rwa [hmax] at h

/-! ## Section 5: Taylor remainder bounds and the `C^4` `[0, 1]`-clipping mollifier -/

/-- Exact 3rd-order Taylor remainder bound for `ψ` with linear term `ψ₁`, quadratic term `ψ₂`,
and third-derivative constant `C₃`. -/
structure HasTaylorBound3 (ψ ψ₁ ψ₂ : ℝ → ℝ) (C₃ : ℝ) : Prop where
  -- The remainder constant is nonnegative.
  const_nonneg : 0 ≤ C₃
  -- Uniform third-order remainder bound at every basepoint `u` and step `h`.
  remainder_le : ∀ u h : ℝ,
    |ψ (u + h) - (ψ u + ψ₁ u * h + (1 / 2) * ψ₂ u * h ^ 2)| ≤ (C₃ / 6) * |h| ^ 3

/-- Exact 4th-order Taylor remainder bound for `ψ` with derivatives `ψ₁, ψ₂, ψ₃` and
fourth-derivative constant `C₄`. -/
structure HasTaylorBound4 (ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (C₄ : ℝ) : Prop where
  -- The remainder constant is nonnegative.
  const_nonneg : 0 ≤ C₄
  -- Uniform fourth-order remainder bound at every basepoint `u` and step `h`.
  remainder_le : ∀ u h : ℝ,
    |ψ (u + h) - (ψ u + ψ₁ u * h + (1 / 2) * ψ₂ u * h ^ 2 + (1 / 6) * ψ₃ u * h ^ 3)| ≤
      (C₄ / 24) * h ^ 4

/-- Derivative of `x ↦ f (u + x)` from `HasDerivAt f f' (u + t)`. -/
private theorem hasDerivAt_comp_add_left {f : ℝ → ℝ} {f' u t : ℝ}
    (hf : HasDerivAt f f' (u + t)) :
    HasDerivAt (fun x => f (u + x)) f' t := by
  have ha : HasDerivAt (fun x => u + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add u
  have hc := hf.comp t ha
  change HasDerivAt (fun x => f (u + x)) (f' * 1) t at hc
  simpa only [mul_one] using hc

/-- Derivative of `x ↦ f (-x)` from `HasDerivAt f f' (-t)`. -/
private theorem hasDerivAt_comp_neg {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' (-t)) :
    HasDerivAt (fun x => f (-x)) (-f') t := by
  have hc := hf.comp t (hasDerivAt_neg t)
  change HasDerivAt (fun x => f (-x)) (f' * -1) t at hc
  convert hc using 1
  ring

/-- Derivative of `x ↦ -f (-x)` from `HasDerivAt f f' (-t)`. -/
private theorem hasDerivAt_comp_neg_neg {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' (-t)) :
    HasDerivAt (fun x => -f (-x)) f' t := by
  have hc := (hasDerivAt_comp_neg hf).neg
  change HasDerivAt (fun x => -f (-x)) (-(-f')) t at hc
  rwa [neg_neg] at hc

/-- Derivative of `x ↦ f (x - 1)` from `HasDerivAt f f' (t - 1)`. -/
private theorem hasDerivAt_comp_sub_one {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' (t - 1)) :
    HasDerivAt (fun x => f (x - 1)) f' t := by
  have hb : HasDerivAt (fun x => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const 1
  have hc := hf.comp t hb
  change HasDerivAt (fun x => f (x - 1)) (f' * 1) t at hc
  simpa only [mul_one] using hc

/-- A real function with nonnegative derivative on `[0, ∞)` and value `0` at `0` is nonnegative
on `[0, ∞)`. -/
private theorem nonneg_on_Ici_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (g' t) t)
    (hpos : ∀ t, 0 ≤ t → 0 ≤ g' t) :
    ∀ t, 0 ≤ t → 0 ≤ g t := by
  intro t ht
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).hasDerivWithinAt)
      (fun x hx => hpos x (le_of_lt (by simpa [interior_Ici] using hx)))
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  linarith

/-- One-sided nonnegativity of the 3rd-order remainder for `h ≥ 0`. -/
private theorem taylor3_nonneg_right {f₀ f₁ f₂ f₃ : ℝ → ℝ} {C₃ : ℝ}
    (h1 : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h3 : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (hbd : ∀ t, |f₃ t| ≤ C₃) (u h : ℝ) (hh : 0 ≤ h) :
    |f₀ (u + h) - (f₀ u + f₁ u * h + (1 / 2) * f₂ u * h ^ 2)| ≤ (C₃ / 6) * h ^ 3 := by
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 ≤ (C₃ / 6) * h ^ 3 - s * (f₀ (u + h) - (f₀ u + f₁ u * h + (1 / 2) * f₂ u * h ^ 2)) := by
    intro s hs
    let g₂ : ℝ → ℝ := fun t => C₃ * t - s * (f₂ (u + t) - f₂ u)
    let g₁ : ℝ → ℝ := fun t => (C₃ / 2) * t ^ 2 - s * (f₁ (u + t) - f₁ u - f₂ u * t)
    let g₀ : ℝ → ℝ := fun t => (C₃ / 6) * t ^ 3 -
      s * (f₀ (u + t) - (f₀ u + f₁ u * t + (1 / 2) * f₂ u * t ^ 2))
    have hd₂ : ∀ t, HasDerivAt g₂ (C₃ - s * f₃ (u + t)) t := by
      intro t
      have hf := hasDerivAt_comp_add_left (h3 (u + t))
      have hsub : HasDerivAt (fun x => f₂ (u + x) - f₂ u) (f₃ (u + t)) t := hf.sub_const (f₂ u)
      have hlin : HasDerivAt (fun x => C₃ * x) C₃ t := by
        simpa using (hasDerivAt_id t).const_mul C₃
      exact hlin.sub (hsub.const_mul s)
    have hg₂ : ∀ t, 0 ≤ t → 0 ≤ g₂ t := by
      refine nonneg_on_Ici_of_hasDerivAt (by simp [g₂]) hd₂ fun t _ => ?_
      have hle := hbd (u + t)
      rcases hs with rfl | rfl <;> linarith [abs_le.mp hle]
    have hd₁ : ∀ t, HasDerivAt g₁ (g₂ t) t := by
      intro t
      have hf := hasDerivAt_comp_add_left (h2 (u + t))
      have hlin1 : HasDerivAt (fun x => f₂ u * x) (f₂ u) t := by
        simpa using (hasDerivAt_id t).const_mul (f₂ u)
      have hinner : HasDerivAt (fun x => f₁ (u + x) - f₁ u - f₂ u * x) (f₂ (u + t) - f₂ u) t :=
        (hf.sub_const (f₁ u)).sub hlin1
      have hsq : HasDerivAt (fun x => (C₃ / 2) * x ^ 2) (C₃ * t) t := by
        have hp : HasDerivAt (fun x => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hp.const_mul (C₃ / 2) using 1
        ring
      exact hsq.sub (hinner.const_mul s)
    have hg₁ : ∀ t, 0 ≤ t → 0 ≤ g₁ t :=
      nonneg_on_Ici_of_hasDerivAt (by simp [g₁]) hd₁ hg₂
    have hd₀ : ∀ t, HasDerivAt g₀ (g₁ t) t := by
      intro t
      have hf := hasDerivAt_comp_add_left (h1 (u + t))
      have hlin : HasDerivAt (fun x => f₁ u * x) (f₁ u) t := by
        simpa using (hasDerivAt_id t).const_mul (f₁ u)
      have hsq : HasDerivAt (fun x => (1 / 2) * f₂ u * x ^ 2) (f₂ u * t) t := by
        have hp : HasDerivAt (fun x => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hp.const_mul ((1 / 2) * f₂ u) using 1
        ring
      have hpoly : HasDerivAt (fun x => f₀ u + f₁ u * x + (1 / 2) * f₂ u * x ^ 2)
          (f₁ u + f₂ u * t) t :=
        (hlin.const_add (f₀ u)).add hsq
      have hinner : HasDerivAt
          (fun x => f₀ (u + x) - (f₀ u + f₁ u * x + (1 / 2) * f₂ u * x ^ 2))
          (f₁ (u + t) - f₁ u - f₂ u * t) t := by
        have hsub := hf.sub hpoly
        convert hsub using 1
        ring
      have hcube : HasDerivAt (fun x => (C₃ / 6) * x ^ 3) ((C₃ / 2) * t ^ 2) t := by
        have hp : HasDerivAt (fun x => x ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        convert hp.const_mul (C₃ / 6) using 1
        ring
      exact hcube.sub (hinner.const_mul s)
    exact nonneg_on_Ici_of_hasDerivAt (by simp [g₀]) hd₀ hg₁ h hh
  have hp := hside 1 (Or.inl rfl)
  have hm := hside (-1) (Or.inr rfl)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact 3rd-order Taylor remainder bound from explicit derivative chains. -/
theorem hasTaylorBound3_of_hasDerivAt {f₀ f₁ f₂ f₃ : ℝ → ℝ} {C₃ : ℝ}
    (h1 : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h3 : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (hbd : ∀ t, |f₃ t| ≤ C₃) :
    HasTaylorBound3 f₀ f₁ f₂ C₃ where
  const_nonneg := le_trans (abs_nonneg _) (hbd 0)
  remainder_le := by
    intro u h
    by_cases hh : 0 ≤ h
    · rw [abs_of_nonneg hh]
      exact taylor3_nonneg_right h1 h2 h3 hbd u h hh
    · have hh' : 0 ≤ -h := by linarith
      have hneg1 : ∀ t, HasDerivAt (fun x => f₀ (-x)) (-f₁ (-t)) t := fun t =>
        hasDerivAt_comp_neg (h1 (-t))
      have hneg2 : ∀ t, HasDerivAt (fun x => -f₁ (-x)) (f₂ (-t)) t := fun t =>
        hasDerivAt_comp_neg_neg (h2 (-t))
      have hneg3 : ∀ t, HasDerivAt (fun x => f₂ (-x)) (-f₃ (-t)) t := fun t =>
        hasDerivAt_comp_neg (h3 (-t))
      have hbd' : ∀ t, |-f₃ (-t)| ≤ C₃ := fun t => by rw [abs_neg]; exact hbd (-t)
      have hres := taylor3_nonneg_right hneg1 hneg2 hneg3 hbd' (-u) (-h) hh'
      rw [abs_of_neg (lt_of_not_ge hh)]
      have hsimp : -(-u + -h) = u + h := by ring
      have hsimp2 : -(-u) = u := by ring
      have hsimp3 : f₀ u + -f₁ u * -h + (1 / 2) * f₂ u * (-h) ^ 2 =
          f₀ u + f₁ u * h + (1 / 2) * f₂ u * h ^ 2 := by ring
      simpa [hsimp, hsimp2, hsimp3] using hres

/-- One-sided nonnegativity of the 4th-order remainder for `h ≥ 0`. -/
private theorem taylor4_nonneg_right {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {C₄ : ℝ}
    (h1 : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h3 : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (h4 : ∀ t, HasDerivAt f₃ (f₄ t) t)
    (hbd : ∀ t, |f₄ t| ≤ C₄) (u h : ℝ) (hh : 0 ≤ h) :
    |f₀ (u + h) - (f₀ u + f₁ u * h + (1 / 2) * f₂ u * h ^ 2 + (1 / 6) * f₃ u * h ^ 3)| ≤
      (C₄ / 24) * h ^ 4 := by
  have hside : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 ≤ (C₄ / 24) * h ^ 4 -
        s * (f₀ (u + h) - (f₀ u + f₁ u * h + (1 / 2) * f₂ u * h ^ 2 + (1 / 6) * f₃ u * h ^ 3)) := by
    intro s hs
    let g₃ : ℝ → ℝ := fun t => C₄ * t - s * (f₃ (u + t) - f₃ u)
    let g₂ : ℝ → ℝ := fun t => (C₄ / 2) * t ^ 2 - s * (f₂ (u + t) - f₂ u - f₃ u * t)
    let g₁ : ℝ → ℝ := fun t => (C₄ / 6) * t ^ 3 -
      s * (f₁ (u + t) - (f₁ u + f₂ u * t + (1 / 2) * f₃ u * t ^ 2))
    let g₀ : ℝ → ℝ := fun t => (C₄ / 24) * t ^ 4 -
      s * (f₀ (u + t) - (f₀ u + f₁ u * t + (1 / 2) * f₂ u * t ^ 2 + (1 / 6) * f₃ u * t ^ 3))
    have hd₃ : ∀ t, HasDerivAt g₃ (C₄ - s * f₄ (u + t)) t := by
      intro t
      have hf := hasDerivAt_comp_add_left (h4 (u + t))
      have hsub : HasDerivAt (fun x => f₃ (u + x) - f₃ u) (f₄ (u + t)) t := hf.sub_const (f₃ u)
      have hlin : HasDerivAt (fun x => C₄ * x) C₄ t := by
        simpa using (hasDerivAt_id t).const_mul C₄
      exact hlin.sub (hsub.const_mul s)
    have hg₃ : ∀ t, 0 ≤ t → 0 ≤ g₃ t := by
      refine nonneg_on_Ici_of_hasDerivAt (by simp [g₃]) hd₃ fun t _ => ?_
      have hle := hbd (u + t)
      rcases hs with rfl | rfl <;> linarith [abs_le.mp hle]
    have hd₂ : ∀ t, HasDerivAt g₂ (g₃ t) t := by
      intro t
      have hf := hasDerivAt_comp_add_left (h3 (u + t))
      have hlin : HasDerivAt (fun x => f₃ u * x) (f₃ u) t := by
        simpa using (hasDerivAt_id t).const_mul (f₃ u)
      have hinner : HasDerivAt (fun x => f₂ (u + x) - f₂ u - f₃ u * x) (f₃ (u + t) - f₃ u) t :=
        (hf.sub_const (f₂ u)).sub hlin
      have hsq : HasDerivAt (fun x => (C₄ / 2) * x ^ 2) (C₄ * t) t := by
        have hp : HasDerivAt (fun x => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hp.const_mul (C₄ / 2) using 1
        ring
      exact hsq.sub (hinner.const_mul s)
    have hg₂ : ∀ t, 0 ≤ t → 0 ≤ g₂ t :=
      nonneg_on_Ici_of_hasDerivAt (by simp [g₂]) hd₂ hg₃
    have hd₁ : ∀ t, HasDerivAt g₁ (g₂ t) t := by
      intro t
      have hf := hasDerivAt_comp_add_left (h2 (u + t))
      have hlin : HasDerivAt (fun x => f₂ u * x) (f₂ u) t := by
        simpa using (hasDerivAt_id t).const_mul (f₂ u)
      have hsq : HasDerivAt (fun x => (1 / 2) * f₃ u * x ^ 2) (f₃ u * t) t := by
        have hp : HasDerivAt (fun x => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hp.const_mul ((1 / 2) * f₃ u) using 1
        ring
      have hpoly : HasDerivAt (fun x => f₁ u + f₂ u * x + (1 / 2) * f₃ u * x ^ 2)
          (f₂ u + f₃ u * t) t :=
        (hlin.const_add (f₁ u)).add hsq
      have hinner : HasDerivAt
          (fun x => f₁ (u + x) - (f₁ u + f₂ u * x + (1 / 2) * f₃ u * x ^ 2))
          (f₂ (u + t) - f₂ u - f₃ u * t) t := by
        have hsub := hf.sub hpoly
        convert hsub using 1
        ring
      have hcube : HasDerivAt (fun x => (C₄ / 6) * x ^ 3) ((C₄ / 2) * t ^ 2) t := by
        have hp : HasDerivAt (fun x => x ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        convert hp.const_mul (C₄ / 6) using 1
        ring
      exact hcube.sub (hinner.const_mul s)
    have hg₁ : ∀ t, 0 ≤ t → 0 ≤ g₁ t :=
      nonneg_on_Ici_of_hasDerivAt (by simp [g₁]) hd₁ hg₂
    have hd₀ : ∀ t, HasDerivAt g₀ (g₁ t) t := by
      intro t
      have hf := hasDerivAt_comp_add_left (h1 (u + t))
      have hlin : HasDerivAt (fun x => f₁ u * x) (f₁ u) t := by
        simpa using (hasDerivAt_id t).const_mul (f₁ u)
      have hsq : HasDerivAt (fun x => (1 / 2) * f₂ u * x ^ 2) (f₂ u * t) t := by
        have hp : HasDerivAt (fun x => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hp.const_mul ((1 / 2) * f₂ u) using 1
        ring
      have hcube : HasDerivAt (fun x => (1 / 6) * f₃ u * x ^ 3) ((1 / 2) * f₃ u * t ^ 2) t := by
        have hp : HasDerivAt (fun x => x ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        convert hp.const_mul ((1 / 6) * f₃ u) using 1
        ring
      have hpoly : HasDerivAt
          (fun x => f₀ u + f₁ u * x + (1 / 2) * f₂ u * x ^ 2 + (1 / 6) * f₃ u * x ^ 3)
          (f₁ u + f₂ u * t + (1 / 2) * f₃ u * t ^ 2) t :=
        ((hlin.const_add (f₀ u)).add hsq).add hcube
      have hinner : HasDerivAt
          (fun x => f₀ (u + x) - (f₀ u + f₁ u * x + (1 / 2) * f₂ u * x ^ 2 +
            (1 / 6) * f₃ u * x ^ 3))
          (f₁ (u + t) - (f₁ u + f₂ u * t + (1 / 2) * f₃ u * t ^ 2)) t :=
        hf.sub hpoly
      have hquart : HasDerivAt (fun x => (C₄ / 24) * x ^ 4) ((C₄ / 6) * t ^ 3) t := by
        have hp : HasDerivAt (fun x => x ^ 4) (4 * t ^ 3) t := by
          simpa using hasDerivAt_pow 4 t
        convert hp.const_mul (C₄ / 24) using 1
        ring
      exact hquart.sub (hinner.const_mul s)
    exact nonneg_on_Ici_of_hasDerivAt (by simp [g₀]) hd₀ hg₁ h hh
  have hp := hside 1 (Or.inl rfl)
  have hm := hside (-1) (Or.inr rfl)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact 4th-order Taylor remainder bound from explicit derivative chains. -/
theorem hasTaylorBound4_of_hasDerivAt {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {C₄ : ℝ}
    (h1 : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h3 : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (h4 : ∀ t, HasDerivAt f₃ (f₄ t) t)
    (hbd : ∀ t, |f₄ t| ≤ C₄) :
    HasTaylorBound4 f₀ f₁ f₂ f₃ C₄ where
  const_nonneg := le_trans (abs_nonneg _) (hbd 0)
  remainder_le := by
    intro u h
    by_cases hh : 0 ≤ h
    · exact taylor4_nonneg_right h1 h2 h3 h4 hbd u h hh
    · have hh' : 0 ≤ -h := by linarith
      have hneg1 : ∀ t, HasDerivAt (fun x => f₀ (-x)) (-f₁ (-t)) t := fun t =>
        hasDerivAt_comp_neg (h1 (-t))
      have hneg2 : ∀ t, HasDerivAt (fun x => -f₁ (-x)) (f₂ (-t)) t := fun t =>
        hasDerivAt_comp_neg_neg (h2 (-t))
      have hneg3 : ∀ t, HasDerivAt (fun x => f₂ (-x)) (-f₃ (-t)) t := fun t =>
        hasDerivAt_comp_neg (h3 (-t))
      have hneg4 : ∀ t, HasDerivAt (fun x => -f₃ (-x)) (f₄ (-t)) t := fun t =>
        hasDerivAt_comp_neg_neg (h4 (-t))
      have hbd' : ∀ t, |f₄ (-t)| ≤ C₄ := fun t => hbd (-t)
      have hres := taylor4_nonneg_right hneg1 hneg2 hneg3 hneg4 hbd' (-u) (-h) hh'
      have hsimp : -(-u + -h) = u + h := by ring
      have hsimp2 : -(-u) = u := by ring
      have hpow : (-h) ^ 4 = h ^ 4 := by ring
      rw [hsimp, hsimp2, hpow] at hres
      have hsimp3 :
          f₀ (u + h) - (f₀ u + -f₁ u * -h + (1 / 2) * f₂ u * (-h) ^ 2 + (1 / 6) * -f₃ u * (-h) ^ 3) =
          f₀ (u + h) - (f₀ u + f₁ u * h + (1 / 2) * f₂ u * h ^ 2 + (1 / 6) * f₃ u * h ^ 3) := by
        ring
      rwa [hsimp3] at hres

/-- Any `C^3` function with uniformly bounded 3rd derivative satisfies `HasTaylorBound3`. -/
theorem hasTaylorBound3_of_contDiff {ψ : ℝ → ℝ} {C₃ : ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hbd : ∀ t, |iteratedDeriv 3 ψ t| ≤ C₃) :
    HasTaylorBound3 ψ (deriv ψ) (iteratedDeriv 2 ψ) C₃ := by
  have h1 : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t =>
    (hψ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h2 : ∀ t, HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ t) t := by
    intro t
    have hd : Differentiable ℝ (iteratedDeriv 1 ψ) :=
      hψ.differentiable_iteratedDeriv 1 (by norm_num)
    have h := (hd t).hasDerivAt
    rw [iteratedDeriv_one] at h
    have hsucc : deriv (deriv ψ) t = iteratedDeriv 2 ψ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [hsucc] at h
  have h3 : ∀ t, HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ t) t := by
    intro t
    have hd : Differentiable ℝ (iteratedDeriv 2 ψ) :=
      hψ.differentiable_iteratedDeriv 2 (by norm_num)
    have h := (hd t).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  exact hasTaylorBound3_of_hasDerivAt h1 h2 h3 hbd

/-- Any `C^4` function with uniformly bounded 4th derivative satisfies `HasTaylorBound4`. -/
theorem hasTaylorBound4_of_contDiff {ψ : ℝ → ℝ} {C₄ : ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hbd : ∀ t, |iteratedDeriv 4 ψ t| ≤ C₄) :
    HasTaylorBound4 ψ (deriv ψ) (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ) C₄ := by
  have h1 : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t =>
    (hψ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h2 : ∀ t, HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ t) t := by
    intro t
    have hd : Differentiable ℝ (iteratedDeriv 1 ψ) :=
      hψ.differentiable_iteratedDeriv 1 (by norm_num)
    have h := (hd t).hasDerivAt
    rw [iteratedDeriv_one] at h
    have hsucc : deriv (deriv ψ) t = iteratedDeriv 2 ψ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [hsucc] at h
  have h3 : ∀ t, HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ t) t := by
    intro t
    have hd : Differentiable ℝ (iteratedDeriv 2 ψ) :=
      hψ.differentiable_iteratedDeriv 2 (by norm_num)
    have h := (hd t).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have h4 : ∀ t, HasDerivAt (iteratedDeriv 3 ψ) (iteratedDeriv 4 ψ t) t := by
    intro t
    have hd : Differentiable ℝ (iteratedDeriv 3 ψ) :=
      hψ.differentiable_iteratedDeriv 3 (by norm_num)
    have h := (hd t).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  exact hasTaylorBound4_of_hasDerivAt h1 h2 h3 h4 hbd

/-- Projection (clipping) onto the unit interval `[0, 1]`. -/
def clip01 (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Squared distance `dist(t, [0, 1])^2 = (t - clip01 t)^2`. -/
def clipDistSq (t : ℝ) : ℝ := (t - clip01 t) ^ 2

/-- `clip01 t` always lies in `[0, 1]`. -/
theorem clip01_mem_Icc (t : ℝ) : 0 ≤ clip01 t ∧ clip01 t ≤ 1 := by
  unfold clip01
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `clip01` fixes every point in `[0, 1]`. -/
theorem clip01_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clip01 t = t := by
  unfold clip01
  rw [min_eq_right h1, max_eq_right h0]

/-- `clipDistSq` is nonnegative. -/
theorem clipDistSq_nonneg (t : ℝ) : 0 ≤ clipDistSq t := sq_nonneg _

/-- `clipDistSq` vanishes on `[0, 1]`. -/
theorem clipDistSq_eq_zero_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    clipDistSq t = 0 := by
  unfold clipDistSq
  rw [clip01_of_mem_Icc h0 h1, sub_self, zero_pow (by norm_num)]

/-- Explicit piecewise formula for `clipDistSq`. -/
theorem clipDistSq_eq_sum_pos (t : ℝ) :
    clipDistSq t = (max 0 (-t)) ^ 2 + (max 0 (t - 1)) ^ 2 := by
  unfold clipDistSq clip01
  by_cases h0 : t ≤ 0
  · have h1 : t ≤ 1 := by linarith
    rw [min_eq_right h1, max_eq_left h0, max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · by_cases h1 : t ≤ 1
    · rw [min_eq_right h1, max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num), max_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring

/-- Distance to `[0, 1]` is at most distance to any point `b ∈ [0, 1]`. -/
theorem clipDistSq_le_sq_sub_of_mem_Icc (a : ℝ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    clipDistSq a ≤ (a - b) ^ 2 := by
  rw [clipDistSq_eq_sum_pos]
  by_cases h0 : a ≤ 0
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith
  · by_cases h1 : a ≤ 1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      nlinarith
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      nlinarith

/-- Degree-9 `C^4`-smoothstep transition polynomial `u^2 · s_7(u)` on `[0, 1]` matching `0`
(with derivatives 0–4) at `u = 0` and `u^2` (with derivatives 0–4) at `u = 1`. -/
def phi9 (u : ℝ) : ℝ :=
  35 * u ^ 5 - 105 * u ^ 6 + 126 * u ^ 7 - 70 * u ^ 8 + 15 * u ^ 9

/-- First derivative of `phi9`. -/
def phi9d1 (u : ℝ) : ℝ :=
  175 * u ^ 4 - 630 * u ^ 5 + 882 * u ^ 6 - 560 * u ^ 7 + 135 * u ^ 8

/-- Second derivative of `phi9`. -/
def phi9d2 (u : ℝ) : ℝ :=
  700 * u ^ 3 - 3150 * u ^ 4 + 5292 * u ^ 5 - 3920 * u ^ 6 + 1080 * u ^ 7

/-- Third derivative of `phi9`. -/
def phi9d3 (u : ℝ) : ℝ :=
  2100 * u ^ 2 - 12600 * u ^ 3 + 26460 * u ^ 4 - 23520 * u ^ 5 + 7560 * u ^ 6

/-- Fourth derivative of `phi9`. -/
def phi9d4 (u : ℝ) : ℝ :=
  4200 * u - 37800 * u ^ 2 + 105840 * u ^ 3 - 117600 * u ^ 4 + 45360 * u ^ 5

/-- Smoothstep polynomial `s_7(u) = phi9(u) / u^2` satisfies `0 ≤ phi9 u ≤ u^2` on `[0, 1]`. -/
theorem phi9_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ phi9 u ∧ phi9 u ≤ u ^ 2 := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hs : u ^ 2 - phi9 u = u ^ 2 * (1 - u) ^ 5 * (1 + 5 * u + 15 * u ^ 2) := by
    unfold phi9; ring
  have hfac : phi9 u = u ^ 5 * (35 * (1 - u) ^ 4 + 35 * u * (1 - u) ^ 3 +
      21 * u ^ 2 * (1 - u) ^ 2 + 7 * u ^ 3 * (1 - u) + u ^ 4) := by
    unfold phi9; ring
  constructor
  · rw [hfac]; positivity
  · have : 0 ≤ u ^ 2 - phi9 u := by rw [hs]; positivity
    linarith

/-- Uniform bound `|phi9d3 u| ≤ 72240` on `[0, 1]`. -/
theorem abs_phi9d3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |phi9d3 u| ≤ 72240 := by
  unfold phi9d3
  have hp2 : u ^ 2 ≤ 1 := by nlinarith
  have hp3 : u ^ 3 ≤ 1 := by nlinarith
  have hp4 : u ^ 4 ≤ 1 := by nlinarith
  have hp5 : u ^ 5 ≤ 1 := by nlinarith
  have hp6 : u ^ 6 ≤ 1 := by nlinarith
  have hnn2 : 0 ≤ u ^ 2 := by positivity
  have hnn3 : 0 ≤ u ^ 3 := by positivity
  have hnn4 : 0 ≤ u ^ 4 := by positivity
  have hnn5 : 0 ≤ u ^ 5 := by positivity
  have hnn6 : 0 ≤ u ^ 6 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform bound `|phi9d4 u| ≤ 310800` on `[0, 1]`. -/
theorem abs_phi9d4_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |phi9d4 u| ≤ 310800 := by
  unfold phi9d4
  have hp2 : u ^ 2 ≤ 1 := by nlinarith
  have hp3 : u ^ 3 ≤ 1 := by nlinarith
  have hp4 : u ^ 4 ≤ 1 := by nlinarith
  have hp5 : u ^ 5 ≤ 1 := by nlinarith
  have hnn2 : 0 ≤ u ^ 2 := by positivity
  have hnn3 : 0 ≤ u ^ 3 := by positivity
  have hnn4 : 0 ≤ u ^ 4 := by positivity
  have hnn5 : 0 ≤ u ^ 5 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Piecewise `C^4` smooth approximation to `max(0, t)^2` with transition width `ε > 0`. -/
def smoothSqPos (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then ε ^ 2 * phi9 (t / ε) else t ^ 2

/-- First derivative of `smoothSqPos ε`. -/
def smoothSqPosD1 (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then ε * phi9d1 (t / ε) else 2 * t

/-- Second derivative of `smoothSqPos ε`. -/
def smoothSqPosD2 (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then phi9d2 (t / ε) else 2

/-- Third derivative of `smoothSqPos ε`. -/
def smoothSqPosD3 (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then ε⁻¹ * phi9d3 (t / ε) else 0

/-- Fourth derivative of `smoothSqPos ε`. -/
def smoothSqPosD4 (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ ε then ε⁻¹ ^ 2 * phi9d4 (t / ε) else 0

/-- Helper gluing `HasDerivAt` for a 3-piece function on `(-∞, 0]`, `[0, ε]`, `[ε, ∞)` whose
pieces and derivatives match at both endpoints `0` and `ε`. -/
private theorem hasDerivAt_three_piece {ε : ℝ} (hε : 0 < ε)
    {f g h f' g' h' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t)
    (h0v : f 0 = g 0) (h0d : f' 0 = g' 0)
    (hεv : g ε = h ε) (hεd : g' ε = h' ε) (t : ℝ) :
    HasDerivAt (fun x => if x ≤ 0 then f x else if x ≤ ε then g x else h x)
      (if t ≤ 0 then f' t else if t ≤ ε then g' t else h' t) t := by
  let F : ℝ → ℝ := fun x => if x ≤ 0 then f x else if x ≤ ε then g x else h x
  change HasDerivAt F _ t
  by_cases ht0 : t < 0
  · simp only [le_of_lt ht0, ite_true]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht0] with x hx
    simp [F, le_of_lt hx]
  · by_cases hteq0 : t = 0
    · subst hteq0
      simp only [le_refl, ite_true]
      have hleft : HasDerivWithinAt F (f' 0) (Set.Iic 0) 0 := by
        refine (hf 0).hasDerivWithinAt.congr (fun x hx => ?_) (by simp [F])
        simp [F, Set.mem_Iic.mp hx]
      have hright : HasDerivWithinAt F (f' 0) (Set.Ici 0) 0 := by
        rw [h0d]
        have hev : F =ᶠ[nhdsWithin 0 (Set.Ici 0)] g := by
          filter_upwards [Ico_mem_nhdsGE hε] with x hx
          by_cases hx0 : x = 0
          · subst hx0; simp [F, h0v]
          · have hgt : ¬ x ≤ 0 := not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hx0))
            simp [F, hgt, le_of_lt hx.2]
        exact (hg 0).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [F, h0v])
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hgt0 : 0 < t := lt_of_le_of_ne (not_lt.mp ht0) (Ne.symm hteq0)
      by_cases htε : t < ε
      · simp only [not_le.mpr hgt0, ite_false, le_of_lt htε, ite_true]
        refine (hg t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt0 htε] with x hx
        simp [F, not_le.mpr hx.1, le_of_lt hx.2]
      · by_cases hteqε : t = ε
        · subst t
          simp only [not_le.mpr hε, ite_false, le_refl, ite_true]
          have hleft : HasDerivWithinAt F (g' ε) (Set.Iic ε) ε := by
            have hev : F =ᶠ[nhdsWithin ε (Set.Iic ε)] g := by
              filter_upwards [Ioc_mem_nhdsLE hε] with x hx
              simp [F, not_le.mpr hx.1, hx.2]
            exact (hg ε).hasDerivWithinAt.congr_of_eventuallyEq hev
              (by simp [F, not_le.mpr hε])
          have hright : HasDerivWithinAt F (g' ε) (Set.Ici ε) ε := by
            rw [hεd]
            have hev : F =ᶠ[nhdsWithin ε (Set.Ici ε)] h := by
              filter_upwards [self_mem_nhdsWithin] with x hx
              by_cases hxε : x = ε
              · subst hxε; simp [F, not_le.mpr hε, hεv]
              · have hgt : ε < x := lt_of_le_of_ne hx (Ne.symm hxε)
                simp [F, not_le.mpr (lt_trans hε hgt), not_le.mpr hgt]
            exact (hh ε).hasDerivWithinAt.congr_of_eventuallyEq hev
              (by simp [F, not_le.mpr hε, hεv])
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          exact hunion
        · have hgtε : ε < t := lt_of_le_of_ne (not_lt.mp htε) (Ne.symm hteqε)
          simp only [not_le.mpr hgt0, not_le.mpr hgtε, ite_false]
          refine (hh t).congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hgtε] with x hx
          simp [F, not_le.mpr (lt_trans hε hx), not_le.mpr hx]

/-- `phi9` has derivative `phi9d1`. -/
private theorem hasDerivAt_phi9 (u : ℝ) : HasDerivAt phi9 (phi9d1 u) u := by
  unfold phi9 phi9d1
  have h5 := (hasDerivAt_pow 5 u).const_mul (35 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (105 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (126 : ℝ)
  have h8 := (hasDerivAt_pow 8 u).const_mul (70 : ℝ)
  have h9 := (hasDerivAt_pow 9 u).const_mul (15 : ℝ)
  convert (((h5.sub h6).add h7).sub h8).add h9 using 1
  ring

/-- `phi9d1` has derivative `phi9d2`. -/
private theorem hasDerivAt_phi9d1 (u : ℝ) : HasDerivAt phi9d1 (phi9d2 u) u := by
  unfold phi9d1 phi9d2
  have h4 := (hasDerivAt_pow 4 u).const_mul (175 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (630 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (882 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (560 : ℝ)
  have h8 := (hasDerivAt_pow 8 u).const_mul (135 : ℝ)
  convert (((h4.sub h5).add h6).sub h7).add h8 using 1
  ring

/-- `phi9d2` has derivative `phi9d3`. -/
private theorem hasDerivAt_phi9d2 (u : ℝ) : HasDerivAt phi9d2 (phi9d3 u) u := by
  unfold phi9d2 phi9d3
  have h3 := (hasDerivAt_pow 3 u).const_mul (700 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (3150 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (5292 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (3920 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (1080 : ℝ)
  convert (((h3.sub h4).add h5).sub h6).add h7 using 1
  ring

/-- `phi9d3` has derivative `phi9d4`. -/
private theorem hasDerivAt_phi9d3 (u : ℝ) : HasDerivAt phi9d3 (phi9d4 u) u := by
  unfold phi9d3 phi9d4
  have h2 := (hasDerivAt_pow 2 u).const_mul (2100 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (12600 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (26460 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (23520 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (7560 : ℝ)
  convert (((h2.sub h3).add h4).sub h5).add h6 using 1
  ring

/-- First derivative of `smoothSqPos ε`. -/
theorem hasDerivAt_smoothSqPos {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothSqPos ε) (smoothSqPosD1 ε t) t := by
  have hne : ε ≠ 0 := ne_of_gt hε
  refine hasDerivAt_three_piece hε
    (f := fun _ => 0) (g := fun x => ε ^ 2 * phi9 (x / ε)) (h := fun x => x ^ 2)
    (f' := fun _ => 0) (g' := fun x => ε * phi9d1 (x / ε)) (h' := fun x => 2 * x)
    (fun x => hasDerivAt_const x (0 : ℝ))
    (fun x => by
      have hd := ((hasDerivAt_phi9 (x / ε)).comp x ((hasDerivAt_id x).div_const ε)).const_mul (ε ^ 2)
      have hfn : (fun y => ε ^ 2 * (phi9 ∘ fun z => id z / ε) y) =
          fun y => ε ^ 2 * phi9 (y / ε) := rfl
      rw [hfn] at hd
      convert hd using 1
      field_simp [hne])
    (fun x => by simpa using hasDerivAt_pow 2 x)
    (by simp [phi9])
    (by simp [phi9d1])
    (by rw [div_self hne]; unfold phi9; ring)
    (by rw [div_self hne]; unfold phi9d1; ring)
    t

/-- Second derivative of `smoothSqPos ε`. -/
theorem hasDerivAt_smoothSqPosD1 {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothSqPosD1 ε) (smoothSqPosD2 ε t) t := by
  have hne : ε ≠ 0 := ne_of_gt hε
  refine hasDerivAt_three_piece hε
    (f := fun _ => 0) (g := fun x => ε * phi9d1 (x / ε)) (h := fun x => 2 * x)
    (f' := fun _ => 0) (g' := fun x => phi9d2 (x / ε)) (h' := fun _ => 2)
    (fun x => hasDerivAt_const x (0 : ℝ))
    (fun x => by
      have hd := ((hasDerivAt_phi9d1 (x / ε)).comp x ((hasDerivAt_id x).div_const ε)).const_mul ε
      have hfn : (fun y => ε * (phi9d1 ∘ fun z => id z / ε) y) =
          fun y => ε * phi9d1 (y / ε) := rfl
      rw [hfn] at hd
      convert hd using 1
      field_simp [hne])
    (fun x => by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
    (by simp [phi9d1])
    (by simp [phi9d2])
    (by rw [div_self hne]; unfold phi9d1; ring)
    (by rw [div_self hne]; unfold phi9d2; ring)
    t

/-- Third derivative of `smoothSqPos ε`. -/
theorem hasDerivAt_smoothSqPosD2 {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothSqPosD2 ε) (smoothSqPosD3 ε t) t := by
  have hne : ε ≠ 0 := ne_of_gt hε
  refine hasDerivAt_three_piece hε
    (f := fun _ => 0) (g := fun x => phi9d2 (x / ε)) (h := fun _ => 2)
    (f' := fun _ => 0) (g' := fun x => ε⁻¹ * phi9d3 (x / ε)) (h' := fun _ => 0)
    (fun x => hasDerivAt_const x (0 : ℝ))
    (fun x => by
      have hd := (hasDerivAt_phi9d2 (x / ε)).comp x ((hasDerivAt_id x).div_const ε)
      have hfn : (phi9d2 ∘ fun z => id z / ε) = fun y => phi9d2 (y / ε) := rfl
      rw [hfn] at hd
      convert hd using 1
      field_simp [hne])
    (fun x => hasDerivAt_const x (2 : ℝ))
    (by simp [phi9d2])
    (by simp [phi9d3])
    (by rw [div_self hne]; unfold phi9d2; ring)
    (by rw [div_self hne]; unfold phi9d3; ring)
    t

/-- Fourth derivative of `smoothSqPos ε`. -/
theorem hasDerivAt_smoothSqPosD3 {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothSqPosD3 ε) (smoothSqPosD4 ε t) t := by
  have hne : ε ≠ 0 := ne_of_gt hε
  refine hasDerivAt_three_piece hε
    (f := fun _ => 0) (g := fun x => ε⁻¹ * phi9d3 (x / ε)) (h := fun _ => 0)
    (f' := fun _ => 0) (g' := fun x => ε⁻¹ ^ 2 * phi9d4 (x / ε)) (h' := fun _ => 0)
    (fun x => hasDerivAt_const x (0 : ℝ))
    (fun x => by
      have hd := ((hasDerivAt_phi9d3 (x / ε)).comp x ((hasDerivAt_id x).div_const ε)).const_mul ε⁻¹
      have hfn : (fun y => ε⁻¹ * (phi9d3 ∘ fun z => id z / ε) y) =
          fun y => ε⁻¹ * phi9d3 (y / ε) := rfl
      rw [hfn] at hd
      convert hd using 1
      field_simp [hne])
    (fun x => hasDerivAt_const x (0 : ℝ))
    (by simp [phi9d3])
    (by simp [phi9d4])
    (by rw [div_self hne]; unfold phi9d3; ring)
    (by rw [div_self hne]; unfold phi9d4; ring)
    t

/-- Pointwise approximation bounds for `smoothSqPos ε`. -/
theorem smoothSqPos_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothSqPos ε t ∧ smoothSqPos ε t ≤ (max 0 t) ^ 2 ∧
      (max 0 t) ^ 2 - smoothSqPos ε t ≤ ε ^ 2 := by
  unfold smoothSqPos
  by_cases h0 : t ≤ 0
  · simp [h0]
    positivity
  · have ht0 : 0 < t := lt_of_not_ge h0
    by_cases hεt : t ≤ ε
    · simp only [h0, ite_false, hεt, ite_true, max_eq_right (le_of_lt ht0)]
      have hu0 : 0 ≤ t / ε := div_nonneg (le_of_lt ht0) (le_of_lt hε)
      have hu1 : t / ε ≤ 1 := (div_le_one hε).mpr hεt
      have hphi := phi9_bounds hu0 hu1
      have heq : ε ^ 2 * (t / ε) ^ 2 = t ^ 2 := by
        have hne : ε ≠ 0 := ne_of_gt hε
        field_simp [hne]
      refine ⟨mul_nonneg (sq_nonneg ε) hphi.1, ?_, ?_⟩
      · calc
          ε ^ 2 * phi9 (t / ε) ≤ ε ^ 2 * (t / ε) ^ 2 :=
            mul_le_mul_of_nonneg_left hphi.2 (sq_nonneg ε)
          _ = t ^ 2 := heq
      · have ht2 : t ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith) hεt
        have hnn : 0 ≤ ε ^ 2 * phi9 (t / ε) := mul_nonneg (sq_nonneg ε) hphi.1
        linarith
    · simp only [h0, hεt, ite_false, max_eq_right (le_of_lt ht0), sub_self]
      exact ⟨sq_nonneg t, le_refl _, sq_nonneg ε⟩

/-- Explicit `C^4` smooth approximation `ζ_ε(t)` to the `[0, 1]`-clipping squared distance
`clipDistSq t = dist(t, [0, 1])^2`. -/
def smoothClipDistSq (ε t : ℝ) : ℝ :=
  smoothSqPos ε (-t) + smoothSqPos ε (t - 1)

/-- First derivative of `smoothClipDistSq ε`. -/
def smoothClipDistSqD1 (ε t : ℝ) : ℝ :=
  -smoothSqPosD1 ε (-t) + smoothSqPosD1 ε (t - 1)

/-- Second derivative of `smoothClipDistSq ε`. -/
def smoothClipDistSqD2 (ε t : ℝ) : ℝ :=
  smoothSqPosD2 ε (-t) + smoothSqPosD2 ε (t - 1)

/-- Third derivative of `smoothClipDistSq ε`. -/
def smoothClipDistSqD3 (ε t : ℝ) : ℝ :=
  -smoothSqPosD3 ε (-t) + smoothSqPosD3 ε (t - 1)

/-- Fourth derivative of `smoothClipDistSq ε`. -/
def smoothClipDistSqD4 (ε t : ℝ) : ℝ :=
  smoothSqPosD4 ε (-t) + smoothSqPosD4 ε (t - 1)

/-- `smoothClipDistSq ε` is nonnegative and satisfies `0 ≤ clipDistSq t - smoothClipDistSq ε t ≤ ε^2`
uniformly for all `t ∈ ℝ` and all `ε > 0`! -/
theorem smoothClipDistSq_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothClipDistSq ε t ∧
    smoothClipDistSq ε t ≤ clipDistSq t ∧
    clipDistSq t - smoothClipDistSq ε t ≤ ε ^ 2 := by
  rw [clipDistSq_eq_sum_pos]
  unfold smoothClipDistSq
  have hL := smoothSqPos_bounds hε (-t)
  have hR := smoothSqPos_bounds hε (t - 1)
  refine ⟨add_nonneg hL.1 hR.1, add_le_add hL.2.1 hR.2.1, ?_⟩
  by_cases ht0 : t ≤ 0
  · have hR0 : max 0 (t - 1) = 0 := max_eq_left (by linarith)
    have hRs : smoothSqPos ε (t - 1) = 0 := by
      unfold smoothSqPos; simp [show t - 1 ≤ 0 by linarith]
    rw [hR0, hRs]
    linarith [hL.2.2]
  · have hL0 : max 0 (-t) = 0 := max_eq_left (by linarith)
    have hLs : smoothSqPos ε (-t) = 0 := by
      unfold smoothSqPos; simp [show -t ≤ 0 by linarith]
    rw [hL0, hLs]
    linarith [hR.2.2]

/-- Explicit 3rd-order Taylor bound for `smoothClipDistSq ε` with constant `144480 / ε`. -/
theorem smoothClipDistSq_hasTaylorBound3 {ε : ℝ} (hε : 0 < ε) :
    HasTaylorBound3 (smoothClipDistSq ε) (smoothClipDistSqD1 ε) (smoothClipDistSqD2 ε)
      (144480 / ε) := by
  have hd1 : ∀ t, HasDerivAt (smoothClipDistSq ε) (smoothClipDistSqD1 ε t) t := fun t =>
    (hasDerivAt_comp_neg (hasDerivAt_smoothSqPos hε (-t))).add
      (hasDerivAt_comp_sub_one (hasDerivAt_smoothSqPos hε (t - 1)))
  have hd2 : ∀ t, HasDerivAt (smoothClipDistSqD1 ε) (smoothClipDistSqD2 ε t) t := fun t =>
    (hasDerivAt_comp_neg_neg (hasDerivAt_smoothSqPosD1 hε (-t))).add
      (hasDerivAt_comp_sub_one (hasDerivAt_smoothSqPosD1 hε (t - 1)))
  have hd3 : ∀ t, HasDerivAt (smoothClipDistSqD2 ε) (smoothClipDistSqD3 ε t) t := fun t =>
    (hasDerivAt_comp_neg (hasDerivAt_smoothSqPosD2 hε (-t))).add
      (hasDerivAt_comp_sub_one (hasDerivAt_smoothSqPosD2 hε (t - 1)))
  have hsingle : ∀ s : ℝ, |smoothSqPosD3 ε s| ≤ 72240 / ε := by
    intro s
    unfold smoothSqPosD3
    split_ifs with h1 h2
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
      have hu0 : 0 ≤ s / ε := div_nonneg (le_of_lt (lt_of_not_ge h1)) (le_of_lt hε)
      have hu1 : s / ε ≤ 1 := (div_le_one hε).mpr h2
      have hb := abs_phi9d3_le hu0 hu1
      calc
        ε⁻¹ * |phi9d3 (s / ε)| ≤ ε⁻¹ * 72240 :=
          mul_le_mul_of_nonneg_left hb (le_of_lt (inv_pos.mpr hε))
        _ = 72240 / ε := by ring
    · rw [abs_zero]; positivity
  refine hasTaylorBound3_of_hasDerivAt hd1 hd2 hd3 fun t => ?_
  unfold smoothClipDistSqD3
  calc
    |-smoothSqPosD3 ε (-t) + smoothSqPosD3 ε (t - 1)|
        ≤ |-smoothSqPosD3 ε (-t)| + |smoothSqPosD3 ε (t - 1)| := abs_add_le _ _
    _ = |smoothSqPosD3 ε (-t)| + |smoothSqPosD3 ε (t - 1)| := by rw [abs_neg]
    _ ≤ 72240 / ε + 72240 / ε := add_le_add (hsingle (-t)) (hsingle (t - 1))
    _ = 144480 / ε := by ring

/-- Explicit 4th-order Taylor bound for `smoothClipDistSq ε` with constant `621600 / ε^2`. -/
theorem smoothClipDistSq_hasTaylorBound4 {ε : ℝ} (hε : 0 < ε) :
    HasTaylorBound4 (smoothClipDistSq ε) (smoothClipDistSqD1 ε) (smoothClipDistSqD2 ε)
      (smoothClipDistSqD3 ε) (621600 / ε ^ 2) := by
  have hd1 : ∀ t, HasDerivAt (smoothClipDistSq ε) (smoothClipDistSqD1 ε t) t := fun t =>
    (hasDerivAt_comp_neg (hasDerivAt_smoothSqPos hε (-t))).add
      (hasDerivAt_comp_sub_one (hasDerivAt_smoothSqPos hε (t - 1)))
  have hd2 : ∀ t, HasDerivAt (smoothClipDistSqD1 ε) (smoothClipDistSqD2 ε t) t := fun t =>
    (hasDerivAt_comp_neg_neg (hasDerivAt_smoothSqPosD1 hε (-t))).add
      (hasDerivAt_comp_sub_one (hasDerivAt_smoothSqPosD1 hε (t - 1)))
  have hd3 : ∀ t, HasDerivAt (smoothClipDistSqD2 ε) (smoothClipDistSqD3 ε t) t := fun t =>
    (hasDerivAt_comp_neg (hasDerivAt_smoothSqPosD2 hε (-t))).add
      (hasDerivAt_comp_sub_one (hasDerivAt_smoothSqPosD2 hε (t - 1)))
  have hd4 : ∀ t, HasDerivAt (smoothClipDistSqD3 ε) (smoothClipDistSqD4 ε t) t := fun t =>
    (hasDerivAt_comp_neg_neg (hasDerivAt_smoothSqPosD3 hε (-t))).add
      (hasDerivAt_comp_sub_one (hasDerivAt_smoothSqPosD3 hε (t - 1)))
  have hsingle : ∀ s : ℝ, |smoothSqPosD4 ε s| ≤ 310800 / ε ^ 2 := by
    intro s
    unfold smoothSqPosD4
    split_ifs with h1 h2
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ε⁻¹)]
      have hu0 : 0 ≤ s / ε := div_nonneg (le_of_lt (lt_of_not_ge h1)) (le_of_lt hε)
      have hu1 : s / ε ≤ 1 := (div_le_one hε).mpr h2
      have hb := abs_phi9d4_le hu0 hu1
      calc
        ε⁻¹ ^ 2 * |phi9d4 (s / ε)| ≤ ε⁻¹ ^ 2 * 310800 :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = 310800 / ε ^ 2 := by rw [inv_pow]; ring
    · rw [abs_zero]; positivity
  refine hasTaylorBound4_of_hasDerivAt hd1 hd2 hd3 hd4 fun t => ?_
  unfold smoothClipDistSqD4
  calc
    |smoothSqPosD4 ε (-t) + smoothSqPosD4 ε (t - 1)|
        ≤ |smoothSqPosD4 ε (-t)| + |smoothSqPosD4 ε (t - 1)| := abs_add_le _ _
    _ ≤ 310800 / ε ^ 2 + 310800 / ε ^ 2 := add_le_add (hsingle (-t)) (hsingle (t - 1))
    _ = 621600 / ε ^ 2 := by ring

end

end PNP.MOO10HypercontractivityInvarianceCore
