/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DS07LinearTwoQueryLDCCore

/-!
# Dvir–Shpilka (2007): Depth-3 `ΣΠΣ(k)` Circuit Rank Bounds via 2-Query Linear LDCs

This module formalizes the algebraic circuit complexity core of Zeev Dvir and Amir Shpilka,
*Locally Decodable Codes with Two Queries and Polynomial Identity Testing for Depth 3 Circuits*,
*SIAM Journal on Computing* **36**(5):1404–1434 (January 2007), `doi:10.1137/05063605x`
(preliminary version in *STOC '05*, pp. 592–601, `doi:10.1145/1060590.1060678`).

## Mathematical Architecture

1. **Linear Forms, Hyperplane Elimination, & Unique Factorization (Section 1):**
   For any field `𝔽` and `n : ℕ`, a homogeneous linear form `L : Fin n → 𝔽` induces
   `linPoly L := ∑ i, C (L i) * X i : MvPolynomial (Fin n) 𝔽`. Whenever `L i₀ ≠ 0` (`n = m + 1`),
   hyperplane elimination `elimHom L i₀ : MvPolynomial (Fin (m + 1)) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽`
   substitutes `X i₀ ↦ -∑ j, (L (otherIdx i₀ j) / L i₀) * X j`. Via `MvPolynomial.finSuccEquiv`
   and `Polynomial.dvd_iff_isRoot`, we prove `linPoly L ∣ P ↔ elimHom L i₀ P = 0`, establishing
   `Prime (linPoly L)` and unique factorization of products of linear forms over every field `𝔽`.

2. **Depth-3 `ΣΠΣ(k, d)` Circuits & GCD Extraction (Section 2):**
   An `SPSCircuit 𝔽 n k d` represents `∑ i : Fin k, c_i * ∏ j : Fin d, linPoly (L i j)`. We define
   identically zero (`IsZero`), simple (`IsSimple` — no common linear factor across all `k` gates),
   minimal (`IsMinimal` — no nonempty proper subset of gates sums to `0`), and `rank`
   (`Module.finrank 𝔽 C.spanSubspace`), and prove `factorOutCommonLinearFactors` cleanly by degree
   induction.

3. **Base Case `k = 2` & Flagship `ΣΠΣ(3, d)` → `2`-LDC Reduction (Section 3):**
   - `k = 2`: any simple, minimal, zero `ΣΠΣ(2, d)` circuit satisfies `d = 0` and `rank = 0`.
   - `k = 3`: for any simple, minimal, zero `ΣΠΣ(3, d)` circuit, setting any linear factor `L` of
     one gate to `0` forces the remaining two gates to pair up completely modulo `L`, producing a
     `GenTwoSpanSystem` of length `m = 3 * d` and matching size `d` (`δ = 1/3`). Applying
     `PNP.DS07LinearTwoQueryLDCCore.ds07_gen_two_span_log_bound` yields the unconditional
     `rank ≤ 3 * (Nat.log 2 (3 * d) + 1)` bound over every field `𝔽`.

4. **General-`k` Inductive Rank Bound `ds07_sps_k_rank_bound` (Section 4):**
   Using a field-universal function-field restriction (`FractionRing (MvPolynomial (Fin w) 𝔽)`)
   paired with degree homogenization, we prove the coupled inductive rank bound `ds07RankBound k d`
   and linear-divisor bound `ds07DivisorBound s d` for every `k ≥ 2` and every field `𝔽`,
   recovering Dvir–Shpilka's `2^{O(k²)} · (log d + 1)^{k-2}` bound without field-size restrictions.
-/

set_option autoImplicit false

namespace PNP.DS07Depth3RankBoundCore

open Finset Submodule MvPolynomial
open PNP.DS07LinearTwoQueryLDCCore

/-! ## Section 1: Linear Forms, Hyperplane Elimination, and Unique Factorization -/

/-- The homogeneous linear polynomial `∑ i, C (L i) * X i` associated with a vector
`L : Fin n → 𝔽`. -/
noncomputable def linPoly {𝔽 : Type*} [Field 𝔽] {n : ℕ} (L : Fin n → 𝔽) :
    MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin n, MvPolynomial.C (L i) * MvPolynomial.X i

/-- `linPoly` sends the zero vector to `0`. -/
@[simp]
theorem linPoly_zero {𝔽 : Type*} [Field 𝔽] {n : ℕ} :
    linPoly (0 : Fin n → 𝔽) = 0 := by
  simp [linPoly]

/-- `linPoly` is additive. -/
theorem linPoly_add {𝔽 : Type*} [Field 𝔽] {n : ℕ} (A B : Fin n → 𝔽) :
    linPoly (A + B) = linPoly A + linPoly B := by
  simp only [linPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `linPoly` respects scalar multiplication. -/
theorem linPoly_smul {𝔽 : Type*} [Field 𝔽] {n : ℕ} (c : 𝔽) (A : Fin n → 𝔽) :
    linPoly (c • A) = MvPolynomial.C c * linPoly A := by
  simp only [linPoly, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

/-- `linPoly` respects subtraction. -/
theorem linPoly_sub {𝔽 : Type*} [Field 𝔽] {n : ℕ} (A B : Fin n → 𝔽) :
    linPoly (A - B) = linPoly A - linPoly B := by
  simp only [linPoly, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- Evaluating `linPoly L` at `x : Fin n → 𝔽` computes the dot product `∑ i, L i * x i`. -/
theorem eval_linPoly {𝔽 : Type*} [Field 𝔽] {n : ℕ} (L x : Fin n → 𝔽) :
    MvPolynomial.eval x (linPoly L) = ∑ i : Fin n, L i * x i := by
  simp [linPoly, map_sum]

/-- Evaluating `linPoly L` at the `i`-th standard basis vector recovers `L i`. -/
theorem eval_single_linPoly {𝔽 : Type*} [Field 𝔽] {n : ℕ} (L : Fin n → 𝔽) (i : Fin n) :
    MvPolynomial.eval (Pi.single i (1 : 𝔽)) (linPoly L) = L i := by
  rw [eval_linPoly]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `linPoly` is injective: two linear forms give the same polynomial iff they are equal. -/
theorem linPoly_injective {𝔽 : Type*} [Field 𝔽] {n : ℕ} :
    Function.Injective (linPoly (𝔽 := 𝔽) (n := n)) := by
  intro A B hAB
  funext i
  have h := congrArg (MvPolynomial.eval (Pi.single i (1 : 𝔽))) hAB
  rwa [eval_single_linPoly, eval_single_linPoly] at h

/-- `linPoly L = 0` iff `L = 0`. -/
theorem linPoly_eq_zero_iff {𝔽 : Type*} [Field 𝔽] {n : ℕ} (L : Fin n → 𝔽) :
    linPoly L = 0 ↔ L = 0 := by
  constructor
  · intro h
    exact linPoly_injective (by simpa using h)
  · rintro rfl
    simp

/-- The constant coefficient of any homogeneous linear polynomial `linPoly L` is `0`. -/
@[simp]
theorem constantCoeff_linPoly {𝔽 : Type*} [Field 𝔽] {n : ℕ} (L : Fin n → 𝔽) :
    MvPolynomial.constantCoeff (linPoly L) = 0 := by
  simp [linPoly, map_sum]

/-- A homogeneous linear polynomial `linPoly L` is never a unit in `MvPolynomial (Fin n) 𝔽`. -/
theorem linPoly_not_isUnit {𝔽 : Type*} [Field 𝔽] {n : ℕ} (L : Fin n → 𝔽) :
    ¬ IsUnit (linPoly L) := by
  intro hu
  rcases hu.exists_right_inv with ⟨Q, hQ⟩
  have h0 := congrArg MvPolynomial.constantCoeff hQ
  simp at h0

/-- The `j`-th non-pivot coordinate index under swapping `0` and `i₀`. -/
def otherIdx {m : ℕ} (i₀ : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  Equiv.swap (0 : Fin (m + 1)) i₀ j.succ

/-- Every `otherIdx i₀ j` is distinct from `i₀`. -/
theorem otherIdx_ne {m : ℕ} (i₀ : Fin (m + 1)) (j : Fin m) : otherIdx i₀ j ≠ i₀ := by
  intro h
  have h2 := congrArg (Equiv.swap (0 : Fin (m + 1)) i₀) h
  simp [otherIdx] at h2

/-- Re-indexing `MvPolynomial (Fin (m + 1)) 𝔽` as a univariate polynomial in `X i₀` over
`MvPolynomial (Fin m) 𝔽`. -/
noncomputable def toPolyAt (𝔽 : Type*) [Field 𝔽] {m : ℕ} (i₀ : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) 𝔽 ≃ₐ[𝔽] Polynomial (MvPolynomial (Fin m) 𝔽) :=
  (MvPolynomial.renameEquiv 𝔽 (Equiv.swap (0 : Fin (m + 1)) i₀)).trans
    (MvPolynomial.finSuccEquiv 𝔽 m)

/-- `toPolyAt` maps the pivot variable `X i₀` to `Polynomial.X`. -/
@[simp]
theorem toPolyAt_X_pivot {𝔽 : Type*} [Field 𝔽] {m : ℕ} (i₀ : Fin (m + 1)) :
    toPolyAt 𝔽 i₀ (MvPolynomial.X i₀) = Polynomial.X := by
  simp [toPolyAt, MvPolynomial.finSuccEquiv_X_zero]

/-- `toPolyAt` maps each non-pivot variable `X (otherIdx i₀ j)` to `Polynomial.C (X j)`. -/
@[simp]
theorem toPolyAt_X_other {𝔽 : Type*} [Field 𝔽] {m : ℕ} (i₀ : Fin (m + 1)) (j : Fin m) :
    toPolyAt 𝔽 i₀ (MvPolynomial.X (otherIdx i₀ j)) = Polynomial.C (MvPolynomial.X j) := by
  simp [toPolyAt, otherIdx, MvPolynomial.finSuccEquiv_X_succ]

/-- `toPolyAt` maps scalar constants `C a` to `Polynomial.C (C a)`. -/
@[simp]
theorem toPolyAt_C {𝔽 : Type*} [Field 𝔽] {m : ℕ} (i₀ : Fin (m + 1)) (a : 𝔽) :
    toPolyAt 𝔽 i₀ (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  have hc := (toPolyAt 𝔽 i₀).commutes a
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hc

/-- The substitution value for `X i₀` solving `linPoly L = 0` when `L i₀ ≠ 0`. -/
noncomputable def elimRoot {𝔽 : Type*} [Field 𝔽] {m : ℕ} (L : Fin (m + 1) → 𝔽)
    (i₀ : Fin (m + 1)) : MvPolynomial (Fin m) 𝔽 :=
  -∑ j : Fin m, MvPolynomial.C (L (otherIdx i₀ j) / L i₀) * MvPolynomial.X j

/-- Hyperplane elimination homomorphism modulo `linPoly L = 0` at pivot `i₀`. -/
noncomputable def elimHom {𝔽 : Type*} [Field 𝔽] {m : ℕ} (L : Fin (m + 1) → 𝔽)
    (i₀ : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) 𝔽 →ₐ[𝔽] MvPolynomial (Fin m) 𝔽 :=
  { (Polynomial.evalRingHom (elimRoot L i₀)).comp (toPolyAt 𝔽 i₀).toRingHom with
    commutes' := fun a => by
      simp [MvPolynomial.algebraMap_eq] }

/-- Induced linear projection `elimForm L i₀ : (Fin (m + 1) → 𝔽) → (Fin m → 𝔽)` on linear forms. -/
def elimForm {𝔽 : Type*} [Field 𝔽] {m : ℕ} (L : Fin (m + 1) → 𝔽) (i₀ : Fin (m + 1))
    (A : Fin (m + 1) → 𝔽) : Fin m → 𝔽 :=
  fun j => A (otherIdx i₀ j) - (A i₀ / L i₀) * L (otherIdx i₀ j)

/-- `elimForm L i₀` packaged as an `𝔽`-linear map. -/
def elimFormLM {𝔽 : Type*} [Field 𝔽] {m : ℕ} (L : Fin (m + 1) → 𝔽) (i₀ : Fin (m + 1)) :
    (Fin (m + 1) → 𝔽) →ₗ[𝔽] (Fin m → 𝔽) where
  toFun := elimForm L i₀
  map_add' A B := by
    funext j
    simp only [elimForm, Pi.add_apply]
    ring
  map_smul' c A := by
    funext j
    simp only [elimForm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Splitting a sum over `Fin (m + 1)` into the pivot `i₀` and the `otherIdx i₀ j` indices. -/
theorem sum_fin_eq_pivot_add_other {α : Type*} [AddCommMonoid α] {m : ℕ}
    (i₀ : Fin (m + 1)) (f : Fin (m + 1) → α) :
    ∑ k : Fin (m + 1), f k = f i₀ + ∑ j : Fin m, f (otherIdx i₀ j) := by
  have h1 : ∑ k : Fin (m + 1), f k =
      ∑ k : Fin (m + 1), f (Equiv.swap (0 : Fin (m + 1)) i₀ k) :=
    (Equiv.sum_comp (Equiv.swap (0 : Fin (m + 1)) i₀) f).symm
  rw [h1, Fin.sum_univ_succ]
  simp [otherIdx]

/-- Explicit univariate representation of `toPolyAt 𝔽 i₀ (linPoly A)`. -/
theorem toPolyAt_linPoly {𝔽 : Type*} [Field 𝔽] {m : ℕ} (i₀ : Fin (m + 1))
    (A : Fin (m + 1) → 𝔽) :
    toPolyAt 𝔽 i₀ (linPoly A) =
      Polynomial.C (MvPolynomial.C (A i₀)) * Polynomial.X +
      Polynomial.C (∑ j : Fin m, MvPolynomial.C (A (otherIdx i₀ j)) * MvPolynomial.X j) := by
  rw [linPoly, sum_fin_eq_pivot_add_other i₀]
  simp only [map_add, map_mul, map_sum, toPolyAt_C, toPolyAt_X_pivot, toPolyAt_X_other]

/-- `elimHom L i₀` maps `linPoly A` to `linPoly (elimForm L i₀ A)`. -/
theorem elimHom_linPoly {𝔽 : Type*} [Field 𝔽] {m : ℕ} (L : Fin (m + 1) → 𝔽)
    (i₀ : Fin (m + 1)) (A : Fin (m + 1) → 𝔽) :
    elimHom L i₀ (linPoly A) = linPoly (elimForm L i₀ A) := by
  change Polynomial.eval (elimRoot L i₀) (toPolyAt 𝔽 i₀ (linPoly A)) = _
  rw [toPolyAt_linPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [elimRoot, mul_neg, Finset.mul_sum, linPoly]
  rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [elimForm, div_eq_mul_inv, map_sub, map_mul]
  ring

/-- On the pivot form `L` itself (with `L i₀ ≠ 0`), `toPolyAt 𝔽 i₀ (linPoly L)` factors as
`C (C (L i₀)) * (X - C (elimRoot L i₀))`. -/
theorem toPolyAt_linPoly_pivot {𝔽 : Type*} [Field 𝔽] {m : ℕ} {L : Fin (m + 1) → 𝔽}
    {i₀ : Fin (m + 1)} (hL : L i₀ ≠ 0) :
    toPolyAt 𝔽 i₀ (linPoly L) =
      Polynomial.C (MvPolynomial.C (L i₀)) * (Polynomial.X - Polynomial.C (elimRoot L i₀)) := by
  rw [toPolyAt_linPoly, mul_sub, ← map_mul]
  congr 1
  rw [← map_neg]
  congr 1
  rw [elimRoot, mul_neg, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hL]

/-- **Hyperplane Divisibility Characterization (`linPoly_dvd_iff_elimHom_eq_zero`):**
Whenever `L i₀ ≠ 0`, `linPoly L ∣ P` in `MvPolynomial (Fin (m + 1)) 𝔽` iff `elimHom L i₀ P = 0`. -/
theorem linPoly_dvd_iff_elimHom_eq_zero {𝔽 : Type*} [Field 𝔽] {m : ℕ} {L : Fin (m + 1) → 𝔽}
    {i₀ : Fin (m + 1)} (hL : L i₀ ≠ 0) (P : MvPolynomial (Fin (m + 1)) 𝔽) :
    linPoly L ∣ P ↔ elimHom L i₀ P = 0 := by
  have hunit : IsUnit (Polynomial.C (MvPolynomial.C (L i₀)) :
      Polynomial (MvPolynomial (Fin m) 𝔽)) := by
    refine ⟨⟨Polynomial.C (MvPolynomial.C (L i₀)), Polynomial.C (MvPolynomial.C (L i₀)⁻¹),
      ?_, ?_⟩, rfl⟩
    · rw [← map_mul, ← map_mul, mul_inv_cancel₀ hL, map_one, map_one]
    · rw [← map_mul, ← map_mul, inv_mul_cancel₀ hL, map_one, map_one]
  constructor
  · rintro ⟨Q, rfl⟩
    have hkill : elimHom L i₀ (linPoly L) = 0 := by
      change Polynomial.eval (elimRoot L i₀) (toPolyAt 𝔽 i₀ (linPoly L)) = 0
      rw [toPolyAt_linPoly_pivot hL]
      simp
    rw [map_mul, hkill, zero_mul]
  · intro heval
    have hroot : Polynomial.IsRoot (toPolyAt 𝔽 i₀ P) (elimRoot L i₀) := heval
    rcases Polynomial.dvd_iff_isRoot.2 hroot with ⟨Q, hQ⟩
    rcases hunit.exists_left_inv with ⟨uinv, huinv⟩
    refine ⟨(toPolyAt 𝔽 i₀).symm (uinv * Q), ?_⟩
    apply (toPolyAt 𝔽 i₀).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, toPolyAt_linPoly_pivot hL]
    calc toPolyAt 𝔽 i₀ P
        = (Polynomial.X - Polynomial.C (elimRoot L i₀)) * Q := hQ
      _ = (Polynomial.C (MvPolynomial.C (L i₀)) * (Polynomial.X - Polynomial.C (elimRoot L i₀))) *
            (uinv * Q) := by
          rw [mul_assoc, ← mul_assoc (Polynomial.X - _), mul_comm (Polynomial.X - _) uinv,
            mul_assoc uinv, ← mul_assoc (Polynomial.C _), mul_comm (Polynomial.C _) uinv, huinv,
            one_mul]

/-- **Primality of Every Nonzero Linear Form (`prime_linPoly`):**
Over any field `𝔽`, every nonzero homogeneous linear form `linPoly L` is prime in
`MvPolynomial (Fin n) 𝔽`. -/
theorem prime_linPoly {𝔽 : Type*} [Field 𝔽] {n : ℕ} {L : Fin n → 𝔽} (hL : L ≠ 0) :
    Prime (linPoly L) := by
  have hex : ∃ i₀ : Fin n, L i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hL (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    refine ⟨(linPoly_eq_zero_iff L).not.2 hL, linPoly_not_isUnit L, ?_⟩
    intro P Q hPQ
    rw [linPoly_dvd_iff_elimHom_eq_zero hi₀, map_mul, mul_eq_zero] at hPQ
    rwa [linPoly_dvd_iff_elimHom_eq_zero hi₀, linPoly_dvd_iff_elimHom_eq_zero hi₀]

/-- `elimForm L i₀ A = 0` iff `A` is a scalar multiple of `L`. -/
theorem elimForm_eq_zero_iff {𝔽 : Type*} [Field 𝔽] {m : ℕ} {L : Fin (m + 1) → 𝔽}
    {i₀ : Fin (m + 1)} (hL : L i₀ ≠ 0) (A : Fin (m + 1) → 𝔽) :
    elimForm L i₀ A = 0 ↔ ∃ c : 𝔽, A = c • L := by
  constructor
  · intro h0
    refine ⟨A i₀ / L i₀, ?_⟩
    funext k
    by_cases hk : k = i₀
    · subst hk
      simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hL]
    · have hk' : Equiv.swap (0 : Fin (m + 1)) i₀ k ≠ 0 := by
        intro hswap
        apply hk
        have := congrArg (Equiv.swap (0 : Fin (m + 1)) i₀) hswap
        simpa using this
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hk'
      have hkj : k = otherIdx i₀ j := by
        have := congrArg (Equiv.swap (0 : Fin (m + 1)) i₀) hj
        simpa [otherIdx] using this
      subst hkj
      have hj0 := congrFun h0 j
      simp only [elimForm, Pi.zero_apply, sub_eq_zero] at hj0
      simpa [Pi.smul_apply, smul_eq_mul] using hj0
  · rintro ⟨c, rfl⟩
    funext j
    simp only [elimForm, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [mul_div_cancel_right₀ _ hL, sub_self]

/-- Divisibility between linear forms holds iff one is a scalar multiple of the other. -/
theorem linPoly_dvd_linPoly_iff {𝔽 : Type*} [Field 𝔽] {n : ℕ} {L : Fin n → 𝔽} (hL : L ≠ 0)
    (A : Fin n → 𝔽) :
    linPoly L ∣ linPoly A ↔ ∃ c : 𝔽, A = c • L := by
  have hex : ∃ i₀ : Fin n, L i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hL (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    rw [linPoly_dvd_iff_elimHom_eq_zero hi₀, elimHom_linPoly, linPoly_eq_zero_iff,
      elimForm_eq_zero_iff hi₀]

/-- Kernel of `elimFormLM L i₀` is spanned by `L` and has `finrank ≤ 1`. -/
theorem finrank_ker_elimFormLM_le_one {𝔽 : Type*} [Field 𝔽] {m : ℕ} {L : Fin (m + 1) → 𝔽}
    {i₀ : Fin (m + 1)} (hL : L i₀ ≠ 0) :
    Module.finrank 𝔽 (LinearMap.ker (elimFormLM L i₀)) ≤ 1 := by
  have hker : LinearMap.ker (elimFormLM L i₀) ≤ Submodule.span 𝔽 ({L} : Set (Fin (m + 1) → 𝔽)) := by
    intro A hA
    rw [LinearMap.mem_ker] at hA
    rcases (elimForm_eq_zero_iff hL A).1 hA with ⟨c, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton L))
  calc Module.finrank 𝔽 (LinearMap.ker (elimFormLM L i₀))
      ≤ Module.finrank 𝔽 (Submodule.span 𝔽 ({L} : Set (Fin (m + 1) → 𝔽))) :=
        Submodule.finrank_mono hker
    _ ≤ 1 := by
        have hle := finrank_span_le_card (R := 𝔽) ({L} : Set (Fin (m + 1) → 𝔽))
        simpa using hle

/-- Pulling back a subspace `W'` along `elimFormLM L i₀` increases `finrank` by at most `1`. -/
theorem finrank_comap_elimFormLM_le {𝔽 : Type*} [Field 𝔽] {m : ℕ} {L : Fin (m + 1) → 𝔽}
    {i₀ : Fin (m + 1)} (hL : L i₀ ≠ 0) (W' : Submodule 𝔽 (Fin m → 𝔽)) :
    Module.finrank 𝔽 (W'.comap (elimFormLM L i₀)) ≤ Module.finrank 𝔽 W' + 1 := by
  let f := (elimFormLM L i₀).domRestrict (W'.comap (elimFormLM L i₀))
  have hrn : Module.finrank 𝔽 (LinearMap.range f) + Module.finrank 𝔽 (LinearMap.ker f) =
      Module.finrank 𝔽 (W'.comap (elimFormLM L i₀)) := by
    rw [← (LinearMap.quotKerEquivRange f).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  have hrange : LinearMap.range f ≤ W' := by
    rintro y ⟨⟨x, hx⟩, rfl⟩
    exact hx
  have hker : Module.finrank 𝔽 (LinearMap.ker f) ≤
      Module.finrank 𝔽 (LinearMap.ker (elimFormLM L i₀)) := by
    let g : LinearMap.ker f →ₗ[𝔽] LinearMap.ker (elimFormLM L i₀) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : Function.Injective g := by
      intro x y hxy
      have hval : x.1.1 = y.1.1 := congrArg (fun z => z.1) hxy
      exact Subtype.ext (Subtype.ext hval)
    exact LinearMap.finrank_le_finrank_of_injective hg
  have h1 : Module.finrank 𝔽 (LinearMap.range f) ≤ Module.finrank 𝔽 W' :=
    Submodule.finrank_mono hrange
  have h2 : Module.finrank 𝔽 (LinearMap.ker f) ≤ 1 :=
    le_trans hker (finrank_ker_elimFormLM_le_one hL)
  omega

/-- If a prime divides a finite product in a commutative monoid, it divides some factor. -/
theorem prime_dvd_finset_prod {R : Type*} [CommMonoidWithZero R] {ι : Type*} {s : Finset ι}
    {p : R} (hp : Prime p) {f : ι → R} (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    simp at h
    exact hp.not_isUnit (isUnit_of_dvd_one h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · rcases ih hs' with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

/-- If `linPoly L` divides a product `C c * ∏ j, linPoly (A j)` with `c ≠ 0` and `L ≠ 0`, then
`L` is proportional to one of the factors `A j`. -/
theorem linPoly_dvd_prod_exists {𝔽 : Type*} [Field 𝔽] {n d : ℕ} {L : Fin n → 𝔽} (hL : L ≠ 0)
    {c : 𝔽} (hc : c ≠ 0) (A : Fin d → (Fin n → 𝔽))
    (hdvd : linPoly L ∣ MvPolynomial.C c * ∏ j : Fin d, linPoly (A j)) :
    ∃ (j : Fin d) (α : 𝔽), A j = α • L := by
  have hp := prime_linPoly hL
  have hdvd_prod : linPoly L ∣ ∏ j : Fin d, linPoly (A j) := by
    rcases hp.dvd_or_dvd hdvd with hC | hP
    · exfalso
      have hunitC : IsUnit (MvPolynomial.C c : MvPolynomial (Fin n) 𝔽) := by
        refine ⟨⟨MvPolynomial.C c, MvPolynomial.C c⁻¹, ?_, ?_⟩, rfl⟩
        · rw [← map_mul, mul_inv_cancel₀ hc, map_one]
        · rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      exact hp.not_isUnit (isUnit_of_dvd_unit hC hunitC)
    · exact hP
  rcases prime_dvd_finset_prod hp hdvd_prod with ⟨j, _, hj⟩
  rcases (linPoly_dvd_linPoly_iff hL (A j)).1 hj with ⟨α, hα⟩
  exact ⟨j, α, hα⟩

/-- Splitting a product over `Fin (m + 1)` into the pivot `i₀` and the `otherIdx i₀ j` indices. -/
theorem prod_fin_eq_pivot_mul_other {α : Type*} [CommMonoid α] {m : ℕ}
    (i₀ : Fin (m + 1)) (f : Fin (m + 1) → α) :
    ∏ k : Fin (m + 1), f k = f i₀ * ∏ j : Fin m, f (otherIdx i₀ j) := by
  have h1 : ∏ k : Fin (m + 1), f k =
      ∏ k : Fin (m + 1), f (Equiv.swap (0 : Fin (m + 1)) i₀ k) :=
    (Equiv.prod_comp (Equiv.swap (0 : Fin (m + 1)) i₀) f).symm
  rw [h1, Fin.prod_univ_succ]
  simp [otherIdx]

/-- **Unique Factorization of Products of Linear Forms (`linPoly_prod_unique_factorization`):**
If `C c₁ * ∏ j, linPoly (A j) = C c₂ * ∏ j, linPoly (B j)` with nonzero scalars `c₁, c₂` and
nonzero linear forms `A j, B j`, then there exists a bijection `σ : Fin d ≃ Fin d` pairing each
`A j` with a nonzero scalar multiple `B (σ j)`. -/
theorem linPoly_prod_unique_factorization {𝔽 : Type*} [Field 𝔽] {n : ℕ} :
    ∀ {d : ℕ} {c₁ c₂ : 𝔽}, c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ {A B : Fin d → (Fin n → 𝔽)}, (∀ j, A j ≠ 0) → (∀ j, B j ≠ 0) →
      MvPolynomial.C c₁ * ∏ j : Fin d, linPoly (A j) =
        MvPolynomial.C c₂ * ∏ j : Fin d, linPoly (B j) →
      ∃ σ : Fin d ≃ Fin d, ∀ j : Fin d, ∃ α : 𝔽, α ≠ 0 ∧ B (σ j) = α • A j := by
  intro d
  induction d with
  | zero =>
    intro c₁ c₂ _ _ A B _ _ _
    exact ⟨Equiv.refl _, fun j => Fin.elim0 j⟩
  | succ d ih =>
    intro c₁ c₂ hc₁ hc₂ A B hA hB heq
    have hdvd : linPoly (A 0) ∣ MvPolynomial.C c₂ * ∏ j : Fin (d + 1), linPoly (B j) := by
      rw [← heq, Fin.prod_univ_succ]
      exact ⟨MvPolynomial.C c₁ * ∏ j : Fin d, linPoly (A j.succ), by ring⟩
    rcases linPoly_dvd_prod_exists (hA 0) hc₂ B hdvd with ⟨j₀, α, hα⟩
    have hα0 : α ≠ 0 := by
      intro h0
      apply hB j₀
      rw [hα, h0, zero_smul]
    have hsplitB : ∏ j : Fin (d + 1), linPoly (B j) =
        linPoly (B j₀) * ∏ j : Fin d, linPoly (B (otherIdx j₀ j)) :=
      prod_fin_eq_pivot_mul_other j₀ (fun j => linPoly (B j))
    rw [Fin.prod_univ_succ, hsplitB, hα, linPoly_smul] at heq
    have hfactor : linPoly (A 0) * (MvPolynomial.C c₁ * ∏ j : Fin d, linPoly (A j.succ)) =
        linPoly (A 0) * (MvPolynomial.C (c₂ * α) * ∏ j : Fin d, linPoly (B (otherIdx j₀ j))) := by
      rw [map_mul]
      linear_combination heq
    have hcancel := mul_left_cancel₀ ((linPoly_eq_zero_iff (A 0)).not.2 (hA 0)) hfactor
    obtain ⟨σ', hσ'⟩ := ih hc₁ (mul_ne_zero hc₂ hα0)
      (fun j => hA j.succ) (fun j => hB (otherIdx j₀ j)) hcancel
    let e0 : Fin (d + 1) ≃ Option (Fin d) :=
      { toFun := Fin.cases none some
        invFun := Option.elim' 0 Fin.succ
        left_inv := fun x => by refine Fin.cases rfl (fun _ => rfl) x
        right_inv := fun x => by cases x <;> rfl }
    let e1 : Option (Fin d) ≃ Fin (d + 1) :=
      e0.symm.trans (Equiv.swap (0 : Fin (d + 1)) j₀)
    let σ : Fin (d + 1) ≃ Fin (d + 1) := (e0.trans (Equiv.optionCongr σ')).trans e1
    refine ⟨σ, ?_⟩
    intro j
    refine Fin.cases ?_ ?_ j
    · refine ⟨α, hα0, ?_⟩
      simpa [σ, e0, e1] using hα
    · intro j'
      rcases hσ' j' with ⟨β, hβ0, hβ⟩
      refine ⟨β, hβ0, ?_⟩
      simpa [σ, e0, e1, otherIdx] using hβ

/-! ## Section 2: Depth-3 `ΣΠΣ(k, d)` Circuits, Simplicity, Minimality, & GCD Extraction -/

/-- A homogeneous depth-3 `ΣΠΣ(k, d)` arithmetic circuit over a field `𝔽` in `n` variables,
representing `∑ i : Fin k, coeff i * ∏ j : Fin d, linPoly (forms i j)`. -/
structure SPSCircuit (𝔽 : Type*) [Field 𝔽] (n k d : ℕ) where
  -- Top-level scalar multiplier of each multiplication gate.
  coeff : Fin k → 𝔽
  -- Linear forms appearing as factors inside each multiplication gate.
  forms : Fin k → Fin d → (Fin n → 𝔽)

/-- The polynomial computed by the `i`-th multiplication gate of a `ΣΠΣ(k, d)` circuit. -/
noncomputable def SPSCircuit.gatePoly {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) (i : Fin k) : MvPolynomial (Fin n) 𝔽 :=
  MvPolynomial.C (C.coeff i) * ∏ j : Fin d, linPoly (C.forms i j)

/-- The multivariate polynomial computed by the `ΣΠΣ(k, d)` circuit `C`. -/
noncomputable def SPSCircuit.toMvPoly {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) : MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin k, C.gatePoly i

/-- Direct point evaluation of `C` at `x : Fin n → 𝔽`. -/
def SPSCircuit.eval {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) (x : Fin n → 𝔽) : 𝔽 :=
  ∑ i : Fin k, C.coeff i * ∏ j : Fin d, ∑ r : Fin n, C.forms i j r * x r

/-- Direct point evaluation agrees with `MvPolynomial.eval x C.toMvPoly`. -/
theorem SPSCircuit.eval_eq_mvPoly_eval {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) (x : Fin n → 𝔽) :
    C.eval x = MvPolynomial.eval x C.toMvPoly := by
  simp [SPSCircuit.eval, SPSCircuit.toMvPoly, SPSCircuit.gatePoly, map_sum, map_mul, map_prod,
    eval_linPoly]

/-- A `ΣΠΣ(k, d)` circuit is **identically zero** if its formal polynomial is `0`. -/
def SPSCircuit.IsZero {𝔽 : Type*} [Field 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d) : Prop :=
  C.toMvPoly = 0

/-- A `ΣΠΣ(k, d)` circuit is **simple** if no nonzero linear form divides all `k` gates. -/
def SPSCircuit.IsSimple {𝔽 : Type*} [Field 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d) : Prop :=
  ∀ L : Fin n → 𝔽, L ≠ 0 → ¬ (∀ i : Fin k, linPoly L ∣ C.gatePoly i)

/-- A `ΣΠΣ(k, d)` circuit is **minimal** if no nonempty proper subset of its `k` multiplication
gates sums identically to `0`. -/
def SPSCircuit.IsMinimal {𝔽 : Type*} [Field 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, C.gatePoly i ≠ 0

/-- The linear span of all linear forms appearing anywhere in `C`. -/
noncomputable def SPSCircuit.spanSubspace {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) : Submodule 𝔽 (Fin n → 𝔽) :=
  Submodule.span 𝔽 { v : Fin n → 𝔽 | ∃ (i : Fin k) (j : Fin d), C.forms i j = v }

/-- The **rank** of a `ΣΠΣ(k, d)` circuit: the dimension of the span of its linear forms. -/
noncomputable def SPSCircuit.rank {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) : ℕ :=
  Module.finrank 𝔽 C.spanSubspace

/-- Every gate of a minimal circuit with `2 ≤ k` has nonzero gate polynomial. -/
theorem SPSCircuit.gatePoly_ne_zero_of_minimal {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    {C : SPSCircuit 𝔽 n k d} (hk : 2 ≤ k) (hmin : C.IsMinimal) (i : Fin k) :
    C.gatePoly i ≠ 0 := by
  have hne : ({i} : Finset (Fin k)) ≠ Finset.univ := by
    intro hEq
    have hcard := congrArg Finset.card hEq
    simp at hcard
    omega
  simpa using hmin {i} (Finset.singleton_nonempty i) hne

/-- A nonzero gate has nonzero scalar coefficient and all linear forms nonzero. -/
theorem SPSCircuit.coeff_and_forms_ne_zero {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    {C : SPSCircuit 𝔽 n k d} {i : Fin k} (hgate : C.gatePoly i ≠ 0) :
    C.coeff i ≠ 0 ∧ ∀ j : Fin d, C.forms i j ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro hc
    apply hgate
    simp [SPSCircuit.gatePoly, hc]
  · intro j hf
    apply hgate
    rw [SPSCircuit.gatePoly]
    have hprod : ∏ r : Fin d, linPoly (C.forms i r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hf])
    simp [hprod]

/-- A circuit of degree `0` has `rank = 0`. -/
theorem SPSCircuit.rank_eq_zero_of_deg_zero {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    (C : SPSCircuit 𝔽 n k 0) : C.rank = 0 := by
  have hbot : C.spanSubspace = ⊥ := by
    rw [SPSCircuit.spanSubspace, Submodule.span_eq_bot]
    rintro v ⟨_, j, _⟩
    exact Fin.elim0 j
  simp [SPSCircuit.rank, hbot]

/-- Extracting a maximal common product of linear forms from any `ΣΠΣ(k, d)` circuit (`0 < k`)
with all gates nonzero leaves a simple circuit `C'` of degree `d - c` with exact index partitions. -/
theorem factorOutCommonLinearFactors {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : 0 < k) :
    ∀ {d : ℕ} (C : SPSCircuit 𝔽 n k d), (∀ i : Fin k, C.gatePoly i ≠ 0) →
      ∃ (c : ℕ) (_ : c ≤ d) (G : Fin c → (Fin n → 𝔽))
        (C' : SPSCircuit 𝔽 n k (d - c))
        (ι : Fin k → Fin c ↪ Fin d) (κ : Fin k → Fin (d - c) ↪ Fin d),
        C'.IsSimple ∧
        (∀ t : Fin c, G t ≠ 0) ∧
        (∀ i : Fin k, C.gatePoly i = (∏ t : Fin c, linPoly (G t)) * C'.gatePoly i) ∧
        (∀ i : Fin k, Disjoint (Finset.univ.map (ι i)) (Finset.univ.map (κ i))) ∧
        (∀ i : Fin k, ∀ t : Fin c, ∃ α : 𝔽, α ≠ 0 ∧ C.forms i (ι i t) = α • G t) ∧
        (∀ i : Fin k, ∀ j : Fin (d - c), C'.forms i j = C.forms i (κ i j)) := by
  intro d
  induction d with
  | zero =>
    intro C hnz
    refine ⟨0, le_rfl, Fin.elim0, C, fun _ => Function.Embedding.refl _,
      fun _ => Function.Embedding.refl _, ?_, fun t => Fin.elim0 t, ?_, ?_,
      fun _ t => Fin.elim0 t, fun _ j => Fin.elim0 j⟩
    · intro L hL hall
      let i₀ : Fin k := ⟨0, hk⟩
      have hdvd := hall i₀
      have hc0 : C.coeff i₀ ≠ 0 := (C.coeff_and_forms_ne_zero (hnz i₀)).1
      rw [SPSCircuit.gatePoly] at hdvd
      have hprod : (∏ j : Fin 0, linPoly (C.forms i₀ j)) = 1 := rfl
      change linPoly L ∣ MvPolynomial.C (C.coeff i₀) * ∏ j : Fin 0, linPoly (C.forms i₀ j) at hdvd
      rw [hprod, mul_one] at hdvd
      have hunitC : IsUnit (MvPolynomial.C (C.coeff i₀) : MvPolynomial (Fin n) 𝔽) := by
        refine ⟨⟨MvPolynomial.C (C.coeff i₀), MvPolynomial.C (C.coeff i₀)⁻¹, ?_, ?_⟩, rfl⟩
        · rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
        · rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      exact (prime_linPoly hL).not_isUnit (isUnit_of_dvd_unit hdvd hunitC)
    · intro i
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    · intro i
      rw [Finset.disjoint_left]
      intro x
      exact Fin.elim0 x
  | succ d ih =>
    intro C hnz
    by_cases hsimp : C.IsSimple
    · refine ⟨0, Nat.zero_le _, Fin.elim0, C,
        fun _ => ⟨Fin.elim0, fun a => Fin.elim0 a⟩,
        fun _ => Function.Embedding.refl _, hsimp, fun t => Fin.elim0 t, ?_, ?_,
        fun _ t => Fin.elim0 t, fun _ _ => rfl⟩
      · intro i; simp
      · intro i
        rw [Finset.disjoint_left]
        intro x hx
        rcases Finset.mem_map.1 hx with ⟨t, _, _⟩
        exact Fin.elim0 t
    · unfold SPSCircuit.IsSimple at hsimp
      push Not at hsimp
      rcases hsimp with ⟨L, hL, hall⟩
      have hpick : ∀ i : Fin k, ∃ (j : Fin (d + 1)) (α : 𝔽), α ≠ 0 ∧ C.forms i j = α • L := by
        intro i
        have hcf := C.coeff_and_forms_ne_zero (hnz i)
        rcases linPoly_dvd_prod_exists hL hcf.1 (C.forms i) (hall i) with ⟨j, α, hα⟩
        have hα0 : α ≠ 0 := by
          intro h0
          apply hcf.2 j
          rw [hα, h0, zero_smul]
        exact ⟨j, α, hα0, hα⟩
      choose jIdx αVal hα0 hforms using hpick
      let C₁ : SPSCircuit 𝔽 n k d :=
        { coeff := fun i => C.coeff i * αVal i
          forms := fun i r => C.forms i ((jIdx i).succAbove r) }
      have hgateEq : ∀ i : Fin k, C.gatePoly i = linPoly L * C₁.gatePoly i := by
        intro i
        rw [SPSCircuit.gatePoly, SPSCircuit.gatePoly, Fin.prod_univ_succAbove _ (jIdx i),
          hforms i, linPoly_smul, map_mul]
        ring
      have hnz₁ : ∀ i : Fin k, C₁.gatePoly i ≠ 0 := by
        intro i h0
        apply hnz i
        rw [hgateEq i, h0, mul_zero]
      obtain ⟨c', hc', G', C', ι', κ', hC's, hG'nz, hG'eq, hdisj', hι', hκ'⟩ := ih C₁ hnz₁
      let ι : Fin k → Fin (c' + 1) ↪ Fin (d + 1) := fun i =>
        ⟨Fin.cases (jIdx i) (fun t => (jIdx i).succAbove (ι' i t)), by
          intro a b
          refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
          · intro _; rfl
          · intro t h
            exact absurd h.symm (Fin.succAbove_ne (jIdx i) (ι' i t))
          · intro t h
            exact absurd h (Fin.succAbove_ne (jIdx i) (ι' i t))
          · intro t₁ t₂ h
            congr 1
            exact (ι' i).injective ((jIdx i).succAbove_right_injective h)⟩
      let κ : Fin k → Fin (d + 1 - (c' + 1)) ↪ Fin (d + 1) := fun i =>
        ⟨fun r => (jIdx i).succAbove (κ' i (r.cast (Nat.succ_sub_succ d c'))),
          fun r₁ r₂ h => by
            have h1 := (κ' i).injective ((jIdx i).succAbove_right_injective h)
            exact Fin.ext (by simpa using congrArg Fin.val h1)⟩
      let C'cast : SPSCircuit 𝔽 n k (d + 1 - (c' + 1)) :=
        { coeff := C'.coeff
          forms := fun i r => C'.forms i (r.cast (Nat.succ_sub_succ d c')) }
      have hC'cast_gate : ∀ i : Fin k, C'cast.gatePoly i = C'.gatePoly i := by
        intro i
        simp only [SPSCircuit.gatePoly, C'cast]
        congr 1
        exact Fintype.prod_equiv (finCongr (Nat.succ_sub_succ d c')) _ _ (fun _ => rfl)
      have hC'cast_simp : C'cast.IsSimple := by
        intro u hu hall
        apply hC's u hu
        intro i
        rw [← hC'cast_gate i]
        exact hall i
      refine ⟨c' + 1, Nat.succ_le_succ hc', Fin.cons L G', C'cast, ι, κ, hC'cast_simp, ?_, ?_, ?_,
        ?_, ?_⟩
      · intro t
        exact Fin.cases hL hG'nz t
      · intro i
        rw [hC'cast_gate i, hgateEq i, hG'eq i, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, mul_assoc]
      · intro i
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.1 hx₁ with ⟨t, _, rfl⟩
        rcases Finset.mem_map.1 hx₂ with ⟨r, _, hr⟩
        refine Fin.cases ?_ ?_ t hr
        · intro h
          exact Fin.succAbove_ne (jIdx i) (κ' i (r.cast (Nat.succ_sub_succ d c'))) h
        · intro t' h
          have heq : κ' i (r.cast (Nat.succ_sub_succ d c')) = ι' i t' :=
            (jIdx i).succAbove_right_injective h
          exact Finset.disjoint_left.1 (hdisj' i)
            (Finset.mem_map.2 ⟨t', Finset.mem_univ _, rfl⟩)
            (Finset.mem_map.2 ⟨r.cast (Nat.succ_sub_succ d c'), Finset.mem_univ _, heq⟩)
      · intro i t
        refine Fin.cases ?_ ?_ t
        · exact ⟨αVal i, hα0 i, hforms i⟩
        · intro t'
          exact hι' i t'
      · intro i r
        exact hκ' i (r.cast (Nat.succ_sub_succ d c'))

/-! ## Section 3: Base Case `k = 2` and Flagship `ΣΠΣ(3, d)` → `2`-LDC Rank Bound -/

/-- **Two-Gate Hyperplane Matching Lemma (`two_gate_matching_of_dvd_sum`):**
Suppose two nonzero products `P₁ = C c₁ * ∏ j, linPoly (A j)` and
`P₂ = C c₂ * ∏ j, linPoly (B j)` of degree `d` share no common linear factor
(`∀ u ≠ 0, ¬ (linPoly u ∣ P₁ ∧ linPoly u ∣ P₂)`), and `L ≠ 0` satisfies `linPoly L ∣ P₁ + P₂`.
Then there exists a bijection `σ : Fin d ≃ Fin d` such that for every `j : Fin d`,
`L ∈ span {A j, B (σ j)}`. -/
theorem two_gate_matching_of_dvd_sum {𝔽 : Type*} [Field 𝔽] {n d : ℕ}
    {c₁ c₂ : 𝔽} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {A B : Fin d → (Fin n → 𝔽)} (hA : ∀ j, A j ≠ 0) (hB : ∀ j, B j ≠ 0)
    (hcoprime : ∀ u : Fin n → 𝔽, u ≠ 0 →
      ¬ (linPoly u ∣ MvPolynomial.C c₁ * ∏ j : Fin d, linPoly (A j) ∧
         linPoly u ∣ MvPolynomial.C c₂ * ∏ j : Fin d, linPoly (B j)))
    {L : Fin n → 𝔽} (hL : L ≠ 0)
    (hdvd : linPoly L ∣
      MvPolynomial.C c₁ * ∏ j : Fin d, linPoly (A j) +
      MvPolynomial.C c₂ * ∏ j : Fin d, linPoly (B j)) :
    ∃ σ : Fin d ≃ Fin d, ∀ j : Fin d, ∃ α β : 𝔽, α • A j + β • B (σ j) = L := by
  have hex : ∃ i₀ : Fin n, L i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hL (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have hnotA : ∀ j : Fin d, elimForm L i₀ (A j) ≠ 0 := by
      intro j h0
      have hdA : linPoly L ∣ linPoly (A j) := by
        rw [linPoly_dvd_iff_elimHom_eq_zero hi₀, elimHom_linPoly, h0, linPoly_zero]
      have hdP1 : linPoly L ∣ MvPolynomial.C c₁ * ∏ r : Fin d, linPoly (A r) :=
        dvd_trans hdA (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun r : Fin d => linPoly (A r)) (Finset.mem_univ j)) _)
      have hdP2 : linPoly L ∣ MvPolynomial.C c₂ * ∏ r : Fin d, linPoly (B r) := by
        have hsub := dvd_sub hdvd hdP1
        simpa using hsub
      exact hcoprime L hL ⟨hdP1, hdP2⟩
    have hnotB : ∀ j : Fin d, elimForm L i₀ (B j) ≠ 0 := by
      intro j h0
      have hdB : linPoly L ∣ linPoly (B j) := by
        rw [linPoly_dvd_iff_elimHom_eq_zero hi₀, elimHom_linPoly, h0, linPoly_zero]
      have hdP2 : linPoly L ∣ MvPolynomial.C c₂ * ∏ r : Fin d, linPoly (B r) :=
        dvd_trans hdB (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun r : Fin d => linPoly (B r)) (Finset.mem_univ j)) _)
      have hdP1 : linPoly L ∣ MvPolynomial.C c₁ * ∏ r : Fin d, linPoly (A r) := by
        have hsub := dvd_sub hdvd hdP2
        simpa using hsub
      exact hcoprime L hL ⟨hdP1, hdP2⟩
    have helim : elimHom L i₀ (MvPolynomial.C c₁ * ∏ j : Fin d, linPoly (A j) +
        MvPolynomial.C c₂ * ∏ j : Fin d, linPoly (B j)) = 0 :=
      (linPoly_dvd_iff_elimHom_eq_zero hi₀ _).1 hdvd
    have heq : MvPolynomial.C c₁ * ∏ j : Fin d, linPoly (elimForm L i₀ (A j)) =
        MvPolynomial.C (-c₂) * ∏ j : Fin d, linPoly (elimForm L i₀ (B j)) := by
      simp only [map_add, map_mul, map_prod, elimHom_linPoly] at helim
      have hC1 : elimHom L i₀ (MvPolynomial.C c₁) = MvPolynomial.C c₁ := by
        simp [elimHom]
      have hC2 : elimHom L i₀ (MvPolynomial.C c₂) = MvPolynomial.C c₂ := by
        simp [elimHom]
      rw [hC1, hC2] at helim
      rw [map_neg]
      linear_combination helim
    obtain ⟨σ, hσ⟩ := linPoly_prod_unique_factorization hc₁ (neg_ne_zero.2 hc₂) hnotA hnotB heq
    refine ⟨σ, ?_⟩
    intro j
    rcases hσ j with ⟨α, hα0, hα⟩
    have hzero : elimForm L i₀ (B (σ j) - α • A j) = 0 := by
      have hlin := (elimFormLM L i₀).map_sub (B (σ j)) (α • A j)
      have hsmul := (elimFormLM L i₀).map_smul α (A j)
      change elimFormLM L i₀ (B (σ j) - α • A j) = 0
      rw [hlin, hsmul]
      change elimForm L i₀ (B (σ j)) - α • elimForm L i₀ (A j) = 0
      rw [hα, sub_self]
    rcases (elimForm_eq_zero_iff hi₀ _).1 hzero with ⟨γ, hγ⟩
    have hγ0 : γ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, sub_eq_zero] at hγ
      have hdA : linPoly (A j) ∣ MvPolynomial.C c₁ * ∏ r : Fin d, linPoly (A r) :=
        dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun r : Fin d => linPoly (A r)) (Finset.mem_univ j)) _
      have hdB : linPoly (A j) ∣ MvPolynomial.C c₂ * ∏ r : Fin d, linPoly (B r) := by
        have hd1 : linPoly (A j) ∣ linPoly (B (σ j)) :=
          (linPoly_dvd_linPoly_iff (hA j) _).2 ⟨α, hγ⟩
        exact dvd_trans hd1 (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun r : Fin d => linPoly (B r)) (Finset.mem_univ (σ j))) _)
      exact hcoprime (A j) (hA j) ⟨hdA, hdB⟩
    refine ⟨-(γ⁻¹ * α), γ⁻¹, ?_⟩
    calc -(γ⁻¹ * α) • A j + γ⁻¹ • B (σ j)
        = γ⁻¹ • (B (σ j) - α • A j) := by
          rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
          abel
      _ = γ⁻¹ • (γ • L) := by rw [hγ]
      _ = L := inv_smul_smul₀ hγ0 L

/-- **Base Case `k = 2` (`ds07_sps2_zero_deg_zero`):**
Any simple, minimal, identically-zero `ΣΠΣ(2, d)` circuit over any field `𝔽` must have `d = 0`. -/
theorem ds07_sps2_zero_deg_zero {𝔽 : Type*} [Field 𝔽] {n d : ℕ}
    (C : SPSCircuit 𝔽 n 2 d) (hzero : C.IsZero) (hsimp : C.IsSimple) (hmin : C.IsMinimal) :
    d = 0 := by
  cases d with
  | zero => rfl
  | succ d' =>
    exfalso
    have hnz0 := C.gatePoly_ne_zero_of_minimal (by omega) hmin 0
    have hA0 : C.forms 0 0 ≠ 0 := (C.coeff_and_forms_ne_zero hnz0).2 0
    have hsum : C.gatePoly 0 + C.gatePoly 1 = 0 := by
      simpa [SPSCircuit.IsZero, SPSCircuit.toMvPoly, Fin.sum_univ_two] using hzero
    have hd0 : linPoly (C.forms 0 0) ∣ C.gatePoly 0 :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)) _
    have hd1 : linPoly (C.forms 0 0) ∣ C.gatePoly 1 := by
      have hneg : C.gatePoly 1 = -C.gatePoly 0 := eq_neg_of_add_eq_zero_right hsum
      rw [hneg]
      exact dvd_neg.2 hd0
    apply hsimp (C.forms 0 0) hA0
    intro i
    fin_cases i
    · exact hd0
    · exact hd1

/-- **Base Case `k = 2` Rank Theorem (`ds07_sps2_zero_rank_eq_zero`):**
Any simple, minimal, identically-zero `ΣΠΣ(2, d)` circuit over any field `𝔽` has `rank = 0`. -/
theorem ds07_sps2_zero_rank_eq_zero {𝔽 : Type*} [Field 𝔽] {n d : ℕ}
    (C : SPSCircuit 𝔽 n 2 d) (hzero : C.IsZero) (hsimp : C.IsSimple) (hmin : C.IsMinimal) :
    C.rank = 0 := by
  have hd : d = 0 := ds07_sps2_zero_deg_zero C hzero hsimp hmin
  subst hd
  exact C.rank_eq_zero_of_deg_zero

/-- **Linear Divisors of a Simple Nonzero `ΣΠΣ(2, d)` Circuit (`ds07_sps2_linear_divisors_bound`):**
If `C : SPSCircuit 𝔽 n 2 d` is simple, nonzero (`C.toMvPoly ≠ 0`), and has nonzero gates, then any
`q` linearly independent linear forms dividing `C.toMvPoly` satisfy `q = 0` when `d = 0` and
`q ≤ 2 * (Nat.log 2 (2 * d) + 1)` when `0 < d`. -/
theorem ds07_sps2_linear_divisors_bound {𝔽 : Type*} [Field 𝔽] {n d q : ℕ}
    (C : SPSCircuit 𝔽 n 2 d) (hsimp : C.IsSimple) (hCnz : C.toMvPoly ≠ 0)
    (hgates : ∀ i : Fin 2, C.gatePoly i ≠ 0)
    (L : Fin q → (Fin n → 𝔽)) (hindep : LinearIndependent 𝔽 L)
    (hdvd : ∀ t : Fin q, linPoly (L t) ∣ C.toMvPoly) :
    q ≤ if d = 0 then 0 else 2 * (Nat.log 2 (2 * d) + 1) := by
  cases d with
  | zero =>
    simp only [↓reduceIte, Nat.le_zero]
    by_contra hq
    let t₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
    have hL0 : L t₀ ≠ 0 := hindep.ne_zero t₀
    have hd0 := hdvd t₀
    have hconst : C.toMvPoly = MvPolynomial.C (C.coeff 0 + C.coeff 1) := by
      rw [SPSCircuit.toMvPoly, Fin.sum_univ_two, SPSCircuit.gatePoly, SPSCircuit.gatePoly]
      simp [map_add]
    have hsum_ne : C.coeff 0 + C.coeff 1 ≠ 0 := by
      intro h0
      apply hCnz
      rw [hconst, h0, map_zero]
    rw [hconst] at hd0
    have hunit : IsUnit (MvPolynomial.C (C.coeff 0 + C.coeff 1) : MvPolynomial (Fin n) 𝔽) := by
      refine ⟨⟨MvPolynomial.C _, MvPolynomial.C (C.coeff 0 + C.coeff 1)⁻¹, ?_, ?_⟩, rfl⟩
      · rw [← map_mul, mul_inv_cancel₀ hsum_ne, map_one]
      · rw [← map_mul, inv_mul_cancel₀ hsum_ne, map_one]
    exact (prime_linPoly hL0).not_isUnit (isUnit_of_dvd_unit hd0 hunit)
  | succ d' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hcf0 := C.coeff_and_forms_ne_zero (hgates 0)
    have hcf1 := C.coeff_and_forms_ne_zero (hgates 1)
    have hcoprime : ∀ u : Fin n → 𝔽, u ≠ 0 →
        ¬ (linPoly u ∣ MvPolynomial.C (C.coeff 0) * ∏ j : Fin (d' + 1), linPoly (C.forms 0 j) ∧
           linPoly u ∣ MvPolynomial.C (C.coeff 1) * ∏ j : Fin (d' + 1), linPoly (C.forms 1 j)) := by
      intro u hu ⟨h0, h1⟩
      apply hsimp u hu
      intro i
      fin_cases i
      · exact h0
      · exact h1
    have hmatch : ∀ t : Fin q,
        ∃ σ : Fin (d' + 1) ≃ Fin (d' + 1),
          ∀ j : Fin (d' + 1), ∃ α β : 𝔽, α • C.forms 0 j + β • C.forms 1 (σ j) = L t := by
      intro t
      have hsum : C.toMvPoly =
          MvPolynomial.C (C.coeff 0) * ∏ j : Fin (d' + 1), linPoly (C.forms 0 j) +
          MvPolynomial.C (C.coeff 1) * ∏ j : Fin (d' + 1), linPoly (C.forms 1 j) := by
        rw [SPSCircuit.toMvPoly, Fin.sum_univ_two, SPSCircuit.gatePoly, SPSCircuit.gatePoly]
      exact two_gate_matching_of_dvd_sum hcf0.1 hcf1.1 hcf0.2 hcf1.2 hcoprime
        (hindep.ne_zero t) (hsum ▸ hdvd t)
    choose σ hσ using hmatch
    let e : Fin 2 × Fin (d' + 1) ≃ Fin (2 * (d' + 1)) := finProdFinEquiv
    let mkEdge : Fin q → Fin (d' + 1) → Fin (2 * (d' + 1)) × Fin (2 * (d' + 1)) :=
      fun t j => (e (0, j), e (1, σ t j))
    have hmk_inj : ∀ t : Fin q, Function.Injective (mkEdge t) := by
      intro t j₁ j₂ h
      have h1 := congrArg Prod.fst h
      have h2 := e.injective h1
      exact congrArg Prod.snd h2
    let sys : GenTwoSpanSystem 𝔽 (Fin n → 𝔽) q (2 * (d' + 1)) :=
      { vec := fun u => C.forms (e.symm u).1 (e.symm u).2
        target := L
        target_indep := hindep
        matching := fun t => Finset.univ.image (mkEdge t)
        isMatching := fun t => by
          refine ⟨?_, ?_⟩
          · intro edge hedge
            rcases Finset.mem_image.1 hedge with ⟨j, _, rfl⟩
            intro heq
            have h01 : (0 : Fin 2) ≠ 1 := by decide
            exact h01 (congrArg Prod.fst (e.injective heq))
          · intro e₁ he₁ e₂ he₂ hne
            rcases Finset.mem_image.1 he₁ with ⟨j₁, _, rfl⟩
            rcases Finset.mem_image.1 he₂ with ⟨j₂, _, rfl⟩
            have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
            have h01 : (0 : Fin 2) ≠ 1 := by decide
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h; exact hjne (congrArg Prod.snd (e.injective h))
            · intro h; exact h01 (congrArg Prod.fst (e.injective h))
            · intro h; exact h01.symm (congrArg Prod.fst (e.injective h))
            · intro h; exact hjne ((σ t).injective (congrArg Prod.snd (e.injective h)))
        edge_spans := fun t edge hedge => by
          rcases Finset.mem_image.1 hedge with ⟨j, _, rfl⟩
          simpa [mkEdge] using hσ t j }
    have hdens : sys.HasDensity 1 2 := by
      refine ⟨by norm_num, fun t => ?_⟩
      have hcard : (sys.matching t).card = d' + 1 := by
        change (Finset.univ.image (mkEdge t)).card = d' + 1
        rw [Finset.card_image_of_injective _ (hmk_inj t), Finset.card_univ, Fintype.card_fin]
      rw [hcard, one_mul]
    have hbound := ds07_gen_two_span_log_bound sys (by positivity) hdens
    simpa [one_mul] using hbound

/-- Every finite-dimensional subspace spanned by a set `S` admits a linearly independent family of
`finrank` vectors drawn directly from `S`. -/
theorem exists_linearIndependent_in_spanning_set {𝔽 : Type*} [Field 𝔽] {V : Type*}
    [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V] (S : Set V) :
    ∃ (f : Fin (Module.finrank 𝔽 (Submodule.span 𝔽 S)) → V),
      LinearIndependent 𝔽 f ∧ ∀ t, f t ∈ S := by
  classical
  obtain ⟨I, hIS, hspanEq, hIind⟩ := exists_linearIndependent 𝔽 S
  let b := Module.Basis.span hIind
  have hfin : Finite I := by
    have : Module.Finite 𝔽 (Submodule.span 𝔽 (Set.range ((↑) : I → V))) := inferInstance
    exact Module.Finite.finite_basis b
  let ft : Fintype I := Fintype.ofFinite I
  have hrange : Set.range ((↑) : I → V) = I := Subtype.range_coe
  have hcard : @Fintype.card I ft = Module.finrank 𝔽 (Submodule.span 𝔽 S) := by
    rw [← hspanEq]
    have h1 := @Module.finrank_eq_card_basis _ _ _ _ _ _ I ft b
    rw [hrange] at h1
    exact h1.symm
  let eqv : Fin (Module.finrank 𝔽 (Submodule.span 𝔽 S)) ≃ I :=
    (@Fintype.equivFinOfCardEq I ft _ hcard).symm
  refine ⟨fun t => (eqv t).1, ?_, fun t => hIS (eqv t).2⟩
  exact hIind.comp eqv eqv.injective

/-- **Flagship Dvir–Shpilka `ΣΠΣ(3, d)` Rank Bound (`ds07_sps3_rank_bound`):**
Over **any** field `𝔽`, every simple, minimal, identically-zero `ΣΠΣ(3, d)` circuit satisfies
`C.rank = 0` when `d = 0` and `C.rank ≤ 3 * (Nat.log 2 (3 * d) + 1)` for all `d`. -/
theorem ds07_sps3_rank_bound {𝔽 : Type*} [Field 𝔽] {n d : ℕ}
    (C : SPSCircuit 𝔽 n 3 d) (hzero : C.IsZero) (hsimp : C.IsSimple) (hmin : C.IsMinimal) :
    C.rank ≤ if d = 0 then 0 else 3 * (Nat.log 2 (3 * d) + 1) := by
  cases d with
  | zero =>
    simp [C.rank_eq_zero_of_deg_zero]
  | succ d' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hgates : ∀ i : Fin 3, C.gatePoly i ≠ 0 :=
      fun i => SPSCircuit.gatePoly_ne_zero_of_minimal (C := C) (Nat.le_succ 2) hmin i
    have hcf : ∀ i : Fin 3, C.coeff i ≠ 0 ∧ ∀ j : Fin (d' + 1), C.forms i j ≠ 0 :=
      fun i => C.coeff_and_forms_ne_zero (hgates i)
    obtain ⟨target, htIndep, htMem⟩ := exists_linearIndependent_in_spanning_set
      (𝔽 := 𝔽) { v : Fin n → 𝔽 | ∃ (i : Fin 3) (j : Fin (d' + 1)), C.forms i j = v }
    have hsum3 : C.gatePoly 0 + C.gatePoly 1 + C.gatePoly 2 = 0 := by
      simpa [SPSCircuit.IsZero, SPSCircuit.toMvPoly, Fin.sum_univ_three, add_assoc] using hzero
    have hpair_match : ∀ t : Fin C.rank,
        ∃ (i₁ i₂ : Fin 3) (σ : Fin (d' + 1) ≃ Fin (d' + 1)),
          i₁ ≠ i₂ ∧ ∀ j : Fin (d' + 1),
            ∃ α β : 𝔽, α • C.forms i₁ j + β • C.forms i₂ (σ j) = target t := by
      intro t
      rcases htMem t with ⟨i₀, j₀, hform⟩
      have hdvd_i₀ : linPoly (target t) ∣ C.gatePoly i₀ := by
        rw [← hform]
        exact dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun r : Fin (d' + 1) => linPoly (C.forms i₀ r))
            (Finset.mem_univ j₀)) _
      have hother : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧
          C.gatePoly i₁ + C.gatePoly i₂ = -C.gatePoly i₀ := by
        fin_cases i₀
        · exact ⟨1, 2, by decide, by decide, by decide, by
            change C.gatePoly 1 + C.gatePoly 2 = -C.gatePoly 0
            linear_combination hsum3⟩
        · exact ⟨0, 2, by decide, by decide, by decide, by
            change C.gatePoly 0 + C.gatePoly 2 = -C.gatePoly 1
            linear_combination hsum3⟩
        · exact ⟨0, 1, by decide, by decide, by decide, by
            change C.gatePoly 0 + C.gatePoly 1 = -C.gatePoly 2
            linear_combination hsum3⟩
      rcases hother with ⟨i₁, i₂, h12, h10, h20, hsum_eq⟩
      have hcoprime : ∀ u : Fin n → 𝔽, u ≠ 0 →
          ¬ (linPoly u ∣ C.gatePoly i₁ ∧ linPoly u ∣ C.gatePoly i₂) := by
        intro u hu ⟨hd1, hd2⟩
        have hd0 : linPoly u ∣ C.gatePoly i₀ := by
          have hneg : C.gatePoly i₀ = -(C.gatePoly i₁ + C.gatePoly i₂) := by
            linear_combination hsum_eq
          rw [hneg]
          exact dvd_neg.2 (dvd_add hd1 hd2)
        apply hsimp u hu
        intro i
        have hi : i = i₀ ∨ i = i₁ ∨ i = i₂ := by omega
        rcases hi with rfl | rfl | rfl
        · exact hd0
        · exact hd1
        · exact hd2
      have hdvd_sum : linPoly (target t) ∣ C.gatePoly i₁ + C.gatePoly i₂ := by
        rw [hsum_eq]
        exact dvd_neg.2 hdvd_i₀
      obtain ⟨σ, hσ⟩ := two_gate_matching_of_dvd_sum (hcf i₁).1 (hcf i₂).1 (hcf i₁).2 (hcf i₂).2
        hcoprime (htIndep.ne_zero t) hdvd_sum
      exact ⟨i₁, i₂, σ, h12, hσ⟩
    choose i₁ i₂ σ h12 hσ using hpair_match
    let e : Fin 3 × Fin (d' + 1) ≃ Fin (3 * (d' + 1)) := finProdFinEquiv
    let mkEdge : Fin C.rank → Fin (d' + 1) → Fin (3 * (d' + 1)) × Fin (3 * (d' + 1)) :=
      fun t j => (e (i₁ t, j), e (i₂ t, σ t j))
    have hmk_inj : ∀ t : Fin C.rank, Function.Injective (mkEdge t) := by
      intro t j₁ j₂ h
      exact congrArg Prod.snd (e.injective (congrArg Prod.fst h))
    let sys : GenTwoSpanSystem 𝔽 (Fin n → 𝔽) C.rank (3 * (d' + 1)) :=
      { vec := fun u => C.forms (e.symm u).1 (e.symm u).2
        target := target
        target_indep := htIndep
        matching := fun t => Finset.univ.image (mkEdge t)
        isMatching := fun t => by
          refine ⟨?_, ?_⟩
          · intro edge hedge
            rcases Finset.mem_image.1 hedge with ⟨j, _, rfl⟩
            intro heq
            exact h12 t (congrArg Prod.fst (e.injective heq))
          · intro e₁ he₁ e₂ he₂ hne
            rcases Finset.mem_image.1 he₁ with ⟨j₁, _, rfl⟩
            rcases Finset.mem_image.1 he₂ with ⟨j₂, _, rfl⟩
            have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro h; exact hjne (congrArg Prod.snd (e.injective h))
            · intro h; exact h12 t (congrArg Prod.fst (e.injective h))
            · intro h; exact (h12 t).symm (congrArg Prod.fst (e.injective h))
            · intro h; exact hjne ((σ t).injective (congrArg Prod.snd (e.injective h)))
        edge_spans := fun t edge hedge => by
          rcases Finset.mem_image.1 hedge with ⟨j, _, rfl⟩
          simpa [mkEdge] using hσ t j }
    have hdens : sys.HasDensity 1 3 := by
      refine ⟨by norm_num, fun t => ?_⟩
      have hcard : (sys.matching t).card = d' + 1 := by
        change (Finset.univ.image (mkEdge t)).card = d' + 1
        rw [Finset.card_image_of_injective _ (hmk_inj t), Finset.card_univ, Fintype.card_fin]
      rw [hcard, one_mul]
    have hbound := ds07_gen_two_span_log_bound sys (by positivity) hdens
    simpa [one_mul] using hbound

/-! ## Section 4: General-`k` Inductive Rank Bound via Function-Field Restriction -/

/-- Coupled Dvir–Shpilka rank bound `R(k, d)` (first component) and linear-divisor bound `F(k, d)`
(second component) for `ΣΠΣ(k, d)` circuits, defined by structural recursion on `k`. -/
def ds07Bounds : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | 1, _ => (0, 0)
  | 2, d => (0, if d = 0 then 0 else 2 * (Nat.log 2 (2 * d) + 1))
  | 3, d =>
    let r3 := if d = 0 then 0 else 3 * (Nat.log 2 (3 * d) + 1)
    let f2 := (ds07Bounds 2 d).2
    let f3 := if d = 0 then 0 else
      (Nat.log 2 d + 1) * (r3 + 1) + 2 ^ 3 * f2 + 2 * 3 * (Nat.log 2 (3 * d) + 1)
    (r3, f3)
  | k + 4, d =>
    let fk := (ds07Bounds (k + 3) d).2
    let rk1 := (k + 4) * 2 ^ (k + 3) * fk
    let fk1 := if d = 0 then 0 else
      (Nat.log 2 d + 1) * (rk1 + 1) + 2 ^ (k + 4) * fk +
        2 * (k + 4) * (Nat.log 2 ((k + 4) * d) + 1)
    (rk1, fk1)

/-- The Dvir–Shpilka rank bound `R(k, d)` for simple, minimal, zero `ΣΠΣ(k, d)` circuits. -/
def ds07RankBound (k d : ℕ) : ℕ := (ds07Bounds k d).1

/-- The Dvir–Shpilka linear-divisor bound `F(k, d)` for simple, minimal, nonzero `ΣΠΣ(k, d)`
circuits. -/
def ds07DivisorBound (k d : ℕ) : ℕ := (ds07Bounds k d).2

/-- At degree `d = 0`, `ds07DivisorBound k 0 = 0` for every `k`. -/
theorem ds07DivisorBound_zero (k : ℕ) : ds07DivisorBound k 0 = 0 := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

/-- Both `ds07RankBound k d` and `ds07DivisorBound k d` are monotone in `d`. -/
theorem ds07Bounds_mono_d (k : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    ds07RankBound k d₁ ≤ ds07RankBound k d₂ ∧ ds07DivisorBound k d₁ ≤ ds07DivisorBound k d₂ := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    match k with
    | 0 => exact ⟨le_rfl, le_rfl⟩
    | 1 =>
      refine ⟨le_rfl, ?_⟩
      simp only [ds07DivisorBound, ds07Bounds]
      split_ifs with h1 h2
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · have hlog : Nat.log 2 (2 * d₁) ≤ Nat.log 2 (2 * d₂) :=
          Nat.log_mono_right (Nat.mul_le_mul_left 2 hd)
        omega
    | 2 =>
      have hf2 : ds07DivisorBound 2 d₁ ≤ ds07DivisorBound 2 d₂ := ih.2
      simp only [ds07RankBound, ds07DivisorBound, ds07Bounds] at hf2 ⊢
      refine ⟨?_, ?_⟩
      · split_ifs with h1 h2
        · exact le_rfl
        · exact Nat.zero_le _
        · omega
        · have hlog : Nat.log 2 (3 * d₁) ≤ Nat.log 2 (3 * d₂) :=
            Nat.log_mono_right (Nat.mul_le_mul_left 3 hd)
          omega
      · split_ifs with h1 h2
        · exact le_rfl
        · exact Nat.zero_le _
        · omega
        · have hlog1 : Nat.log 2 d₁ ≤ Nat.log 2 d₂ := Nat.log_mono_right hd
          have hlog2 : Nat.log 2 (2 * d₁) ≤ Nat.log 2 (2 * d₂) :=
            Nat.log_mono_right (Nat.mul_le_mul_left 2 hd)
          have hlog3 : Nat.log 2 (3 * d₁) ≤ Nat.log 2 (3 * d₂) :=
            Nat.log_mono_right (Nat.mul_le_mul_left 3 hd)
          have hr3 : 3 * (Nat.log 2 (3 * d₁) + 1) ≤ 3 * (Nat.log 2 (3 * d₂) + 1) := by omega
          have hmul : (Nat.log 2 d₁ + 1) * (3 * (Nat.log 2 (3 * d₁) + 1) + 1) ≤
              (Nat.log 2 d₂ + 1) * (3 * (Nat.log 2 (3 * d₂) + 1) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
    | k' + 3 =>
      have hfk : ds07DivisorBound (k' + 3) d₁ ≤ ds07DivisorBound (k' + 3) d₂ := ih.2
      simp only [ds07RankBound, ds07DivisorBound, ds07Bounds] at hfk ⊢
      have hr : (k' + 4) * 2 ^ (k' + 3) * (ds07Bounds (k' + 3) d₁).2 ≤
          (k' + 4) * 2 ^ (k' + 3) * (ds07Bounds (k' + 3) d₂).2 :=
        Nat.mul_le_mul_left _ hfk
      refine ⟨hr, ?_⟩
      split_ifs with h1 h2
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · have hlog1 : Nat.log 2 d₁ ≤ Nat.log 2 d₂ := Nat.log_mono_right hd
        have hlogk : Nat.log 2 ((k' + 4) * d₁) ≤ Nat.log 2 ((k' + 4) * d₂) :=
          Nat.log_mono_right (Nat.mul_le_mul_left _ hd)
        have hmul1 : (Nat.log 2 d₁ + 1) * ((k' + 4) * 2 ^ (k' + 3) * (ds07Bounds (k' + 3) d₁).2 + 1) ≤
            (Nat.log 2 d₂ + 1) * ((k' + 4) * 2 ^ (k' + 3) * (ds07Bounds (k' + 3) d₂).2 + 1) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_right hr 1)
        have hmul2 : 2 ^ (k' + 4) * (ds07Bounds (k' + 3) d₁).2 ≤
            2 ^ (k' + 4) * (ds07Bounds (k' + 3) d₂).2 :=
          Nat.mul_le_mul_left _ hfk
        have hmul3 : 2 * (k' + 4) * (Nat.log 2 ((k' + 4) * d₁) + 1) ≤
            2 * (k' + 4) * (Nat.log 2 ((k' + 4) * d₂) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega

/-- `ds07DivisorBound k d` is monotone in `k`. -/
theorem ds07DivisorBound_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (d : ℕ) :
    ds07DivisorBound k₁ d ≤ ds07DivisorBound k₂ d := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    match m with
    | 0 => exact Nat.zero_le _
    | 1 => exact Nat.zero_le _
    | 2 =>
      cases d with
      | zero => simp [ds07DivisorBound_zero]
      | succ d' =>
        simp only [ds07DivisorBound, ds07Bounds, Nat.succ_ne_zero, ↓reduceIte]
        have : 1 ≤ 2 ^ 3 := by norm_num
        nlinarith
    | m' + 3 =>
      cases d with
      | zero => simp [ds07DivisorBound_zero]
      | succ d' =>
        simp only [ds07DivisorBound, ds07Bounds, Nat.succ_ne_zero, ↓reduceIte]
        have hpow : 1 ≤ 2 ^ (m' + 4) := Nat.one_le_pow _ _ (by norm_num)
        have hle : (ds07Bounds (m' + 3) (d' + 1)).2 ≤
            2 ^ (m' + 4) * (ds07Bounds (m' + 3) (d' + 1)).2 :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega

/-- Unfolding formula for `ds07DivisorBound s d` when `3 ≤ s` and `0 < d`. -/
theorem ds07DivisorBound_eq_of_ge_three {s d : ℕ} (hs : 3 ≤ s) (hd : 0 < d) :
    ds07DivisorBound s d =
      (Nat.log 2 d + 1) * (ds07RankBound s d + 1) +
      2 ^ s * ds07DivisorBound (s - 1) d +
      2 * s * (Nat.log 2 (s * d) + 1) := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  match s with
  | 3 =>
    simp [ds07DivisorBound, ds07RankBound, ds07Bounds, hd0]
  | k + 4 =>
    simp [ds07DivisorBound, ds07RankBound, ds07Bounds, hd0]

/-- Unfolding formula for `ds07RankBound k d` when `4 ≤ k`. -/
theorem ds07RankBound_eq_of_ge_four {k d : ℕ} (hk : 4 ≤ k) :
    ds07RankBound k d = k * 2 ^ (k - 1) * ds07DivisorBound (k - 1) d := by
  match k with
  | k' + 4 =>
    simp [ds07RankBound, ds07DivisorBound, ds07Bounds]

/-- Degree-halving step inequality: if `3 ≤ s`, `0 < d`, and `2 * d' < d`, then
`(ds07RankBound s d + 1) + ds07DivisorBound s d' ≤ ds07DivisorBound s d`. -/
theorem ds07DivisorBound_halving {s d d' : ℕ} (hs : 3 ≤ s) (hd : 0 < d) (hhalf : 2 * d' < d) :
    (ds07RankBound s d + 1) + ds07DivisorBound s d' ≤ ds07DivisorBound s d := by
  rw [ds07DivisorBound_eq_of_ge_three hs hd]
  cases d' with
  | zero =>
    rw [ds07DivisorBound_zero, add_zero]
    have h1 : ds07RankBound s d + 1 ≤ (Nat.log 2 d + 1) * (ds07RankBound s d + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  | succ d'' =>
    have hd'pos : 0 < d'' + 1 := Nat.succ_pos _
    have hle : d'' + 1 ≤ d := by omega
    rw [ds07DivisorBound_eq_of_ge_three hs hd'pos]
    have hpow : 2 ^ (Nat.log 2 (d'' + 1) + 1) ≤ d := by
      rw [pow_succ']
      have hself : 2 ^ Nat.log 2 (d'' + 1) ≤ d'' + 1 :=
        Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
      omega
    have hlog_lt : Nat.log 2 (d'' + 1) + 1 ≤ Nat.log 2 d :=
      Nat.le_log_of_pow_le (by norm_num) hpow
    have hR : ds07RankBound s (d'' + 1) ≤ ds07RankBound s d :=
      (ds07Bounds_mono_d s hle).1
    have hF : ds07DivisorBound (s - 1) (d'' + 1) ≤ ds07DivisorBound (s - 1) d :=
      (ds07Bounds_mono_d (s - 1) hle).2
    have hlogS : Nat.log 2 (s * (d'' + 1)) ≤ Nat.log 2 (s * d) :=
      Nat.log_mono_right (Nat.mul_le_mul_left s hle)
    have hmul1 : (Nat.log 2 (d'' + 1) + 1) * (ds07RankBound s (d'' + 1) + 1) ≤
        Nat.log 2 d * (ds07RankBound s d + 1) :=
      Nat.mul_le_mul hlog_lt (by omega)
    have hmul2 : 2 ^ s * ds07DivisorBound (s - 1) (d'' + 1) ≤
        2 ^ s * ds07DivisorBound (s - 1) d :=
      Nat.mul_le_mul_left _ hF
    have hmul3 : 2 * s * (Nat.log 2 (s * (d'' + 1)) + 1) ≤
        2 * s * (Nat.log 2 (s * d) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hdist : (Nat.log 2 d + 1) * (ds07RankBound s d + 1) =
        (ds07RankBound s d + 1) + Nat.log 2 d * (ds07RankBound s d + 1) := by ring
    omega

/-- **Minimal Zero Subset Containing a Target Element (`exists_minimal_zero_subset_mem`):**
If `∑ i ∈ S, f i = 0` and `a ∈ S`, then there exists `T ⊆ S` with `a ∈ T` such that
`∑ i ∈ T, f i = 0` and no nonempty proper subset of `T` sums to `0`. -/
theorem exists_minimal_zero_subset_mem {α R : Type*} [DecidableEq α] [AddCommGroup R] :
    ∀ {S : Finset α} {f : α → R} {a : α},
      a ∈ S → ∑ i ∈ S, f i = 0 →
      ∃ T : Finset α, T ⊆ S ∧ a ∈ T ∧ ∑ i ∈ T, f i = 0 ∧
        ∀ U : Finset α, U ⊆ T → U.Nonempty → U ≠ T → ∑ i ∈ U, f i ≠ 0 := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro f a ha hsum
    by_cases hmin : ∀ U : Finset α, U ⊆ S → U.Nonempty → U ≠ S → ∑ i ∈ U, f i ≠ 0
    · exact ⟨S, Subset.rfl, ha, hsum, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨U, hUS, hUne, hUneS, hUsum⟩
      by_cases haU : a ∈ U
      · have hlt : U.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hUS, hUneS⟩)
        obtain ⟨T, hTU, haT, hTsum, hTmin⟩ := ih U.card hlt rfl haU hUsum
        exact ⟨T, Subset.trans hTU hUS, haT, hTsum, hTmin⟩
      · have haDiff : a ∈ S \ U := Finset.mem_sdiff.2 ⟨ha, haU⟩
        have hDiffSub : S \ U ⊆ S := Finset.sdiff_subset
        have hDiffLt : (S \ U).card < n := by
          rw [← hcard]
          have hcardU : 0 < U.card := Finset.card_pos.2 hUne
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hUS]
          have hle : U.card ≤ S.card := Finset.card_le_card hUS
          omega
        have hDiffSum : ∑ i ∈ S \ U, f i = 0 := by
          have hadd := Finset.sum_sdiff hUS (f := f)
          rw [hUsum, add_zero] at hadd
          rw [hadd, hsum]
        obtain ⟨T, hTD, haT, hTsum, hTmin⟩ := ih (S \ U).card hDiffLt rfl haDiff hDiffSum
        exact ⟨T, Subset.trans hTD hDiffSub, haT, hTsum, hTmin⟩

/-- **Field Extension Preserves Linear Independence (`linearIndependent_map_fieldHom`):**
If `φ : 𝔽 →+* K` is a ring homomorphism between fields and `v : Fin r → (Fin m → 𝔽)` is
`𝔽`-linearly independent, then `fun t j => φ (v t j)` is `K`-linearly independent. -/
theorem linearIndependent_map_fieldHom {𝔽 K : Type*} [Field 𝔽] [Field K] (φ : 𝔽 →+* K) {m : ℕ} :
    ∀ {r : ℕ} (v : Fin r → (Fin m → 𝔽)), LinearIndependent 𝔽 v →
      LinearIndependent K (fun t : Fin r => fun j : Fin m => φ (v t j)) := by
  intro r
  induction r with
  | zero =>
    intro v _
    exact linearIndependent_empty_type
  | succ r ih =>
    intro v hv
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv0 : v 0 ≠ 0 := hv.ne_zero 0
    have hex : ∃ j₀ : Fin m, v 0 j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    let w : Fin r → (Fin m → 𝔽) := fun t => v t.succ - (v t.succ j₀ / v 0 j₀) • v 0
    have hw_ind : LinearIndependent 𝔽 w := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      let a' : Fin (r + 1) → 𝔽 :=
        Fin.cons (-∑ t : Fin r, a t * (v t.succ j₀ / v 0 j₀)) a
      have ha' : ∑ i : Fin (r + 1), a' i • v i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [a', Fin.cons_zero, Fin.cons_succ]
        funext j
        have haj := congrFun ha j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, w] at haj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply]
        have hrew : ∑ t : Fin r, (a t * v t.succ j - a t * (v t.succ j₀ / v 0 j₀ * v 0 j)) = 0 := by
          simpa [mul_sub] using haj
        rw [Finset.sum_sub_distrib] at hrew
        have hfac : ∑ t : Fin r, a t * (v t.succ j₀ / v 0 j₀ * v 0 j) =
            (∑ t : Fin r, a t * (v t.succ j₀ / v 0 j₀)) * v 0 j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro t _
          ring
        rw [hfac] at hrew
        linear_combination hrew
      have ha'0 := (Fintype.linearIndependent_iff.1 hv) a' ha'
      intro t
      simpa [a'] using ha'0 t.succ
    have hcj0 : c 0 * φ (v 0 j₀) + ∑ t : Fin r, c t.succ * φ (v t.succ j₀) = 0 := by
      have h0 := congrFun hc j₀
      rw [Fin.sum_univ_succ] at h0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hc0_eq : c 0 = -∑ t : Fin r, c t.succ * φ (v t.succ j₀ / v 0 j₀) := by
      have hφj0 : φ (v 0 j₀) ≠ 0 := (map_ne_zero φ).2 hj₀
      apply mul_right_cancel₀ hφj0
      calc c 0 * φ (v 0 j₀)
          = -∑ t : Fin r, c t.succ * φ (v t.succ j₀) := eq_neg_of_add_eq_zero_left hcj0
        _ = (-∑ t : Fin r, c t.succ * φ (v t.succ j₀ / v 0 j₀)) * φ (v 0 j₀) := by
            rw [neg_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro t _
            rw [mul_assoc, ← map_mul, div_mul_cancel₀ _ hj₀]
    have hcw : ∑ t : Fin r, c t.succ • (fun j : Fin m => φ (w t j)) = 0 := by
      funext j
      have hcj := congrFun hc j
      rw [Fin.sum_univ_succ] at hcj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hcj ⊢
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, mul_sub]
      rw [Finset.sum_sub_distrib]
      have hfac : ∑ t : Fin r, c t.succ * (φ (v t.succ j₀ / v 0 j₀) * φ (v 0 j)) =
          (∑ t : Fin r, c t.succ * φ (v t.succ j₀ / v 0 j₀)) * φ (v 0 j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro t _
        ring
      rw [hfac]
      rw [hc0_eq] at hcj
      linear_combination hcj
    have hcs : ∀ t : Fin r, c t.succ = 0 := (Fintype.linearIndependent_iff.1 (ih w hw_ind))
      (fun t => c t.succ) hcw
    intro i
    refine Fin.cases ?_ hcs i
    rw [hc0_eq]
    simp [hcs]

/-- Any subspace `W ≤ (Fin n → 𝔽)` of dimension `w := Module.finrank 𝔽 W` admits a coordinate
splitting `B : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin w → 𝔽) × (Fin (n - w) → 𝔽)` with `v ∈ W ↔ (B v).2 = 0`. -/
theorem exists_subspace_splitting {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (W : Submodule 𝔽 (Fin n → 𝔽)) :
    ∃ B : (Fin n → 𝔽) ≃ₗ[𝔽]
        (Fin (Module.finrank 𝔽 W) → 𝔽) × (Fin (n - Module.finrank 𝔽 W) → 𝔽),
      ∀ v : Fin n → 𝔽, v ∈ W ↔ (B v).2 = 0 := by
  let w := Module.finrank 𝔽 W
  let m := n - w
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
  have hdim : Module.finrank 𝔽 W + Module.finrank 𝔽 U = Module.finrank 𝔽 (Fin n → 𝔽) := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl W U hcompl).finrank_eq]
  have hfn : Module.finrank 𝔽 (Fin n → 𝔽) = n := Module.finrank_fin_fun 𝔽
  have hU : Module.finrank 𝔽 U = m := by omega
  let bW : Module.Basis (Fin w) 𝔽 W := Module.finBasisOfFinrankEq 𝔽 W rfl
  let bU : Module.Basis (Fin m) 𝔽 U := Module.finBasisOfFinrankEq 𝔽 U hU
  let eWU : (Fin n → 𝔽) ≃ₗ[𝔽] W × U := (Submodule.prodEquivOfIsCompl W U hcompl).symm
  let B : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin w → 𝔽) × (Fin m → 𝔽) :=
    eWU.trans (bW.equivFun.prodCongr bU.equivFun)
  refine ⟨B, fun v => ?_⟩
  constructor
  · intro hv
    have he : eWU v = (⟨v, hv⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl W U hcompl).injective
      rw [LinearEquiv.apply_symm_apply]
      change v = v + 0
      rw [add_zero]
    simp [B, he]
  · intro h2
    have hU0 : (eWU v).2 = 0 := bU.equivFun.injective (by simpa [B] using h2)
    have hv : v = (Submodule.prodEquivOfIsCompl W U hcompl) (eWU v) :=
      ((Submodule.prodEquivOfIsCompl W U hcompl).apply_symm_apply v).symm
    have hsum : (Submodule.prodEquivOfIsCompl W U hcompl) (eWU v) =
        ((eWU v).1 : Fin n → 𝔽) + ((eWU v).2 : Fin n → 𝔽) := rfl
    rw [hv, hsum, hU0, Submodule.coe_zero, add_zero]
    exact (eWU v).1.2

/-- Given a coordinate splitting `B` for `W` (`dim W = w`) and `q` linearly independent vectors
`L : Fin q → (Fin n → 𝔽)`, at least `q - w` of them have `𝔽`-linearly independent projections
onto the complement `Fin (n - w) → 𝔽`. -/
theorem exists_quotient_indep_subset {𝔽 : Type*} [Field 𝔽] {n q : ℕ}
    (W : Submodule 𝔽 (Fin n → 𝔽))
    (B : (Fin n → 𝔽) ≃ₗ[𝔽]
      (Fin (Module.finrank 𝔽 W) → 𝔽) × (Fin (n - Module.finrank 𝔽 W) → 𝔽))
    (hmemW : ∀ v : Fin n → 𝔽, v ∈ W ↔ (B v).2 = 0)
    (L : Fin q → (Fin n → 𝔽)) (hindep : LinearIndependent 𝔽 L) :
    ∃ I : Finset (Fin q), q ≤ I.card + Module.finrank 𝔽 W ∧
      (∀ t ∈ I, L t ∉ W) ∧
      LinearIndependent 𝔽 (fun t : I => (B (L t.1)).2) := by
  classical
  let w := Module.finrank 𝔽 W
  let m := n - w
  let g : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽) :=
    (LinearMap.snd 𝔽 (Fin w → 𝔽) (Fin m → 𝔽)).comp B.toLinearMap
  let S : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 (Set.range L)
  let f := g.domRestrict S
  have hker_le : Module.finrank 𝔽 (LinearMap.ker f) ≤ w := by
    let jMap : LinearMap.ker f →ₗ[𝔽] W :=
      { toFun := fun x => ⟨x.1.1, (hmemW x.1.1).2 x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hj_inj : Function.Injective jMap := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hj_inj
  have hfinS : Module.finrank 𝔽 S = q := by
    rw [finrank_span_eq_card hindep, Fintype.card_fin]
  have hrn : Module.finrank 𝔽 (LinearMap.range f) + Module.finrank 𝔽 (LinearMap.ker f) = q := by
    rw [← hfinS, ← (LinearMap.quotKerEquivRange f).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  have hrange_eq : LinearMap.range f = Submodule.span 𝔽 (Set.range (fun t : Fin q => g (L t))) := by
    have h1 : LinearMap.range f = Submodule.map g S := by
      ext y
      simp [f, S]
    rw [h1, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨vInd, hvInd, hvMem⟩ := exists_linearIndependent_in_spanning_set (𝔽 := 𝔽)
    (Set.range (fun t : Fin q => g (L t)))
  have hpick : ∀ s : Fin (Module.finrank 𝔽 (LinearMap.range f)),
      ∃ t : Fin q, g (L t) = vInd (s.cast (by rw [hrange_eq])) := by
    intro s
    exact hvMem (s.cast (by rw [hrange_eq]))
  choose idx hidx using hpick
  have hidx_inj : Function.Injective idx := by
    intro s₁ s₂ hs
    have hv_eq : vInd (s₁.cast (by rw [hrange_eq])) = vInd (s₂.cast (by rw [hrange_eq])) := by
      rw [← hidx s₁, ← hidx s₂, hs]
    have hcast := hvInd.injective hv_eq
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  let I : Finset (Fin q) := Finset.univ.image idx
  have hIcard : I.card = Module.finrank 𝔽 (LinearMap.range f) := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  let eFwd : Fin (Module.finrank 𝔽 (LinearMap.range f)) ≃ I :=
    Equiv.ofBijective (fun s => ⟨idx s, Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun s₁ s₂ h => hidx_inj (congrArg Subtype.val h), fun y => by
        rcases Finset.mem_image.1 y.2 with ⟨s, _, hs⟩
        exact ⟨s, Subtype.ext hs⟩⟩
  have hIind_g : LinearIndependent 𝔽 (fun t : I => g (L t.1)) := by
    have hcomp : (fun t : I => g (L t.1)) =
        (fun s : Fin (Module.finrank 𝔽 (LinearMap.range f)) =>
          vInd (s.cast (by rw [hrange_eq]))) ∘ eFwd.symm := by
      funext t
      have hte : idx (eFwd.symm t) = t.1 := congrArg Subtype.val (eFwd.apply_symm_apply t)
      simp only [Function.comp_apply, ← hidx (eFwd.symm t), hte]
    rw [hcomp]
    have hvcast : LinearIndependent 𝔽 (fun s : Fin (Module.finrank 𝔽 (LinearMap.range f)) =>
        vInd (s.cast (by rw [hrange_eq]))) :=
      hvInd.comp (finCongr (by rw [hrange_eq])) (finCongr _).injective
    exact hvcast.comp eFwd.symm eFwd.symm.injective
  refine ⟨I, by omega, ?_, hIind_g⟩
  intro t ht htW
  exact hIind_g.ne_zero (⟨t, ht⟩ : I) ((hmemW (L t)).1 htW)

/-- **Field-Universal Function-Field Restriction (`exists_function_field_restriction`):**
Given any subspace `W ≤ (Fin n → 𝔽)` of dimension `w := Module.finrank 𝔽 W`, let `m := n - w`
and `K := FractionRing (MvPolynomial (Fin w) 𝔽)`. There exist a field embedding `ιK : 𝔽 →+* K`,
an injective ring homomorphism `Ψ : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin (m + 1)) K`,
and a linear-form map `proj : (Fin n → 𝔽) → (Fin (m + 1) → K)` such that:
1. `Ψ (C a) = C (ιK a)` and `Ψ (linPoly v) = linPoly (proj v)` for all `v`;
2. every nonzero `v ∈ W` satisfies `Ψ (linPoly v) = C c * X 0` for some `c ≠ 0`;
3. every `v ∉ W` has `proj v` with nonzero tail (`∃ q : Fin m, proj v q.succ ≠ 0`);
4. if `v₁, v₂ ∉ W` and `proj v₂ = lam • proj v₁` over `K`, then `∃ μ : 𝔽, v₂ = μ • v₁`;
5. for any `q` linearly independent vectors `L : Fin q → (Fin n → 𝔽)` over `𝔽`, there exists a
   subset `I : Finset (Fin q)` with `q ≤ I.card + w` such that every `t ∈ I` has `L t ∉ W` and
   `fun t : I => proj (L t.1)` is `K`-linearly independent. -/
theorem exists_function_field_restriction {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (W : Submodule 𝔽 (Fin n → 𝔽)) :
    let w := Module.finrank 𝔽 W
    let m := n - w
    let K := FractionRing (MvPolynomial (Fin w) 𝔽)
    ∃ (ιK : 𝔽 →+* K)
      (Ψ : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin (m + 1)) K)
      (proj : (Fin n → 𝔽) → (Fin (m + 1) → K)),
      Function.Injective Ψ ∧
      (∀ a : 𝔽, Ψ (MvPolynomial.C a) = MvPolynomial.C (ιK a)) ∧
      (∀ v : Fin n → 𝔽, Ψ (linPoly v) = linPoly (proj v)) ∧
      (∀ v : Fin n → 𝔽, v ∈ W → v ≠ 0 →
        ∃ c : K, c ≠ 0 ∧ Ψ (linPoly v) = MvPolynomial.C c * MvPolynomial.X 0) ∧
      (∀ v : Fin n → 𝔽, v ∉ W → ∃ q : Fin m, proj v q.succ ≠ 0) ∧
      (∀ v₁ v₂ : Fin n → 𝔽, v₁ ∉ W → v₂ ∉ W → ∀ lam : K,
        proj v₂ = lam • proj v₁ → ∃ μ : 𝔽, v₂ = μ • v₁) ∧
      (∀ {q : ℕ} (L : Fin q → (Fin n → 𝔽)), LinearIndependent 𝔽 L →
        ∃ I : Finset (Fin q), q ≤ I.card + w ∧
          (∀ t ∈ I, L t ∉ W) ∧
          LinearIndependent K (fun t : I => proj (L t.1))) := by
  intro w m K
  obtain ⟨B, hmemW⟩ := exists_subspace_splitting W
  let algFrac : MvPolynomial (Fin w) 𝔽 →+* K := algebraMap (MvPolynomial (Fin w) 𝔽) K
  have halgFrac_inj : Function.Injective algFrac :=
    IsFractionRing.injective (MvPolynomial (Fin w) 𝔽) K
  let ιK : 𝔽 →+* K := algFrac.comp MvPolynomial.C
  let proj : (Fin n → 𝔽) → (Fin (m + 1) → K) := fun v =>
    Fin.cons (algFrac (linPoly (B v).1)) (fun q => ιK ((B v).2 q))
  have hproj_add : ∀ u v, proj (u + v) = proj u + proj v := by
    intro u v
    funext idx
    refine Fin.cases ?_ ?_ idx
    · simp [proj, map_add, linPoly_add]
    · intro q
      simp [proj, map_add]
  have hproj_smul : ∀ (a : 𝔽) (v : Fin n → 𝔽), proj (a • v) = ιK a • proj v := by
    intro a v
    funext idx
    refine Fin.cases ?_ ?_ idx
    · simp [proj, ιK, linPoly_smul, map_mul]
    · intro q
      simp [proj, map_mul]
  let Ψ : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin (m + 1)) K :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp ιK) (fun i => linPoly (proj (Pi.single i 1)))
  have hΨ_C : ∀ a : 𝔽, Ψ (MvPolynomial.C a) = MvPolynomial.C (ιK a) := by
    intro a; simp [Ψ]
  have hΨ_linPoly : ∀ v : Fin n → 𝔽, Ψ (linPoly v) = linPoly (proj v) := by
    intro v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : 𝔽) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hproj_sum : proj v = ∑ i : Fin n, ιK (v i) • proj (Pi.single i (1 : 𝔽)) := by
      conv_lhs => rw [hv]
      clear hv
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        funext idx
        refine Fin.cases ?_ ?_ idx <;> simp [proj]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, hproj_smul, ih]
    rw [hproj_sum, linPoly, map_sum]
    have hlin_sum : linPoly (∑ i : Fin n, ιK (v i) • proj (Pi.single i (1 : 𝔽))) =
        ∑ i : Fin n, MvPolynomial.C (ιK (v i)) * linPoly (proj (Pi.single i (1 : 𝔽))) := by
      clear hproj_sum hv
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, linPoly_add, linPoly_smul, ih]
    rw [hlin_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [Ψ]
  -- Prove injectivity of `Ψ` by factoring `dehomog ∘ Ψ` through `MvPolynomial.sumToIter`.
  have hΨ_inj : Function.Injective Ψ := by
    let dehomog : MvPolynomial (Fin (m + 1)) K →+* MvPolynomial (Fin m) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons 1 (fun q => MvPolynomial.X q))
    let chgB : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin m ⊕ Fin w) 𝔽 :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
        (∑ q : Fin m, MvPolynomial.C ((B (Pi.single i 1)).2 q) * MvPolynomial.X (Sum.inl q)) +
        (∑ p : Fin w, MvPolynomial.C ((B (Pi.single i 1)).1 p) * MvPolynomial.X (Sum.inr p)))
    let chgBInv : MvPolynomial (Fin m ⊕ Fin w) 𝔽 →+* MvPolynomial (Fin n) 𝔽 :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun s => match s with
        | Sum.inl q => linPoly (B.symm (0, Pi.single q 1))
        | Sum.inr p => linPoly (B.symm (Pi.single p 1, 0)))
    have hchg_lin : ∀ v : Fin n → 𝔽,
        chgBInv ((∑ q : Fin m, MvPolynomial.C ((B v).2 q) * MvPolynomial.X (Sum.inl q)) +
          (∑ p : Fin w, MvPolynomial.C ((B v).1 p) * MvPolynomial.X (Sum.inr p))) = linPoly v := by
      intro v
      have hv_eq : v = (∑ q : Fin m, (B v).2 q • B.symm (0, Pi.single q 1)) +
          (∑ p : Fin w, (B v).1 p • B.symm (Pi.single p 1, 0)) := by
        apply B.injective
        rw [map_add, map_sum, map_sum]
        simp only [map_smul, LinearEquiv.apply_symm_apply]
        apply Prod.ext
        · funext p
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · funext q
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      have hlin_sum_fn : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → 𝔽)
          (f : ι → (Fin n → 𝔽)),
          linPoly (∑ r ∈ s, c r • f r) = ∑ r ∈ s, MvPolynomial.C (c r) * linPoly (f r) := by
        intro ι _ s c f
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, linPoly_add, linPoly_smul, ih]
      have h1 := hlin_sum_fn (Finset.univ : Finset (Fin m)) (fun q => (B v).2 q)
        (fun q => B.symm (0, Pi.single q 1))
      have h2 := hlin_sum_fn (Finset.univ : Finset (Fin w)) (fun p => (B v).1 p)
        (fun p => B.symm (Pi.single p 1, 0))
      conv_rhs => rw [hv_eq, linPoly_add, h1, h2]
      simp [chgBInv, map_add, map_sum, map_mul]
    have hchg_inj : Function.Injective chgB := by
      refine Function.LeftInverse.injective (g := chgBInv) ?_
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [chgB, chgBInv]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp]
        congr 1
        have hlin1 := hchg_lin (Pi.single i (1 : 𝔽))
        have hX : linPoly (Pi.single i (1 : 𝔽)) = MvPolynomial.X i := by
          rw [linPoly, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Pi.single_eq_of_ne hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hX] at hlin1
        simpa [chgB] using hlin1
    let sumEquivHom := (MvPolynomial.sumRingEquiv 𝔽 (Fin m) (Fin w)).toRingHom
    let liftMap : MvPolynomial (Fin m) (MvPolynomial (Fin w) 𝔽) →+* MvPolynomial (Fin m) K :=
      MvPolynomial.map algFrac
    have hsumEquiv_inj : Function.Injective sumEquivHom :=
      (MvPolynomial.sumRingEquiv 𝔽 (Fin m) (Fin w)).injective
    have hcomp_eq : dehomog.comp Ψ = liftMap.comp (sumEquivHom.comp chgB) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [dehomog, Ψ, liftMap, sumEquivHom, chgB, ιK, algFrac, MvPolynomial.sumRingEquiv_C]
      · intro i
        simp only [RingHom.comp_apply, Ψ, MvPolynomial.eval₂Hom_X', linPoly, Fin.sum_univ_succ,
          proj, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_mul, dehomog,
          MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', mul_one, chgB, sumEquivHom,
          liftMap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          MvPolynomial.sumRingEquiv_C, MvPolynomial.sumRingEquiv_X_inl,
          MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.map_X, ιK, algFrac]
        rw [add_comm]
    have hcomp_inj : Function.Injective (dehomog ∘ Ψ) := by
      change Function.Injective (dehomog.comp Ψ)
      rw [hcomp_eq]
      exact (MvPolynomial.map_injective algFrac halgFrac_inj).comp
        (hsumEquiv_inj.comp hchg_inj)
    exact Function.Injective.of_comp hcomp_inj
  refine ⟨ιK, Ψ, proj, hΨ_inj, hΨ_C, hΨ_linPoly, ?_, ?_, ?_, ?_⟩
  · intro v hvW hv0
    have h2 : (B v).2 = 0 := (hmemW v).1 hvW
    have h1 : (B v).1 ≠ 0 := by
      intro h0
      apply hv0
      apply B.injective
      apply Prod.ext
      · funext p; simpa using congrFun h0 p
      · funext q; simpa using congrFun h2 q
    have hc0 : algFrac (linPoly (B v).1) ≠ 0 :=
      (map_ne_zero_iff algFrac halgFrac_inj).2 ((linPoly_eq_zero_iff _).not.2 h1)
    refine ⟨algFrac (linPoly (B v).1), hc0, ?_⟩
    rw [hΨ_linPoly, linPoly, Fin.sum_univ_succ]
    simp [proj, h2]
  · intro v hvW
    have h2 : (B v).2 ≠ 0 := mt (hmemW v).2 hvW
    have hex : ∃ q : Fin m, (B v).2 q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h2 (funext hall)
    rcases hex with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only [proj, Fin.cons_succ]
    exact (map_ne_zero ιK).2 hq
  · intro v₁ v₂ hv₁ _ lam hlam
    have h2 : (B v₁).2 ≠ 0 := mt (hmemW v₁).2 hv₁
    have hex : ∃ q : Fin m, (B v₁).2 q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h2 (funext hall)
    rcases hex with ⟨q, hq⟩
    have hq_eq : ιK ((B v₂).2 q) = lam * ιK ((B v₁).2 q) := by
      simpa [proj] using congrFun hlam q.succ
    let μ : 𝔽 := (B v₂).2 q / (B v₁).2 q
    have hlam_eq : lam = ιK μ := by
      apply mul_right_cancel₀ ((map_ne_zero ιK).2 hq)
      rw [← hq_eq, ← map_mul, div_mul_cancel₀ _ hq]
    have hproj_eq : proj v₂ = proj (μ • v₁) := by
      rw [hproj_smul, ← hlam_eq, hlam]
    have hΨ_eq : Ψ (linPoly v₂) = Ψ (linPoly (μ • v₁)) := by
      rw [hΨ_linPoly, hΨ_linPoly, hproj_eq]
    exact ⟨μ, linPoly_injective (hΨ_inj hΨ_eq)⟩
  · intro q L hindep
    obtain ⟨I, hIcard, hInotW, hIind⟩ := exists_quotient_indep_subset W B hmemW L hindep
    refine ⟨I, hIcard, hInotW, ?_⟩
    let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    have hIind_fin : LinearIndependent 𝔽 (fun s : Fin I.card => (B (L (eI s).1)).2) :=
      hIind.comp eI eI.injective
    have hK_tail : LinearIndependent K
        (fun s : Fin I.card => fun r : Fin m => ιK ((B (L (eI s).1)).2 r)) :=
      linearIndependent_map_fieldHom ιK (fun s : Fin I.card => (B (L (eI s).1)).2) hIind_fin
    have hK_full : LinearIndependent K (fun s : Fin I.card => proj (L (eI s).1)) := by
      rw [Fintype.linearIndependent_iff] at hK_tail ⊢
      intro c hc
      apply hK_tail c
      funext r
      have hcr := congrFun hc r.succ
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, proj] using hcr
    have hback : (fun t : I => proj (L t.1)) =
        (fun s : Fin I.card => proj (L (eI s).1)) ∘ eI.symm := by
      funext t
      simp [Function.comp_apply]
    rw [hback]
    exact hK_full.comp eI.symm eI.symm.injective

/-- Restricting a `ΣΠΣ(k, d)` circuit to a nonempty proper subset `T ⊂ Finset.univ` and factoring
out its common linear factors yields a simple, minimal, nonzero `ΣΠΣ(T.card, d')` circuit (`d' ≤ d`)
that inherits every linear divisor `L` of `∑ i ∈ T, C.gatePoly i` not dividing all gates in `T`. -/
theorem sps_restrict_proper_subcircuit {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (C : SPSCircuit 𝔽 n k d) (hmin : C.IsMinimal)
    (T : Finset (Fin k)) (hTne : T.Nonempty) (hTprop : T ≠ Finset.univ) :
    ∃ (d' : ℕ) (_ : d' ≤ d) (Q : SPSCircuit 𝔽 n T.card d'),
      Q.IsSimple ∧ Q.IsMinimal ∧ Q.toMvPoly ≠ 0 ∧
      (∀ L : Fin n → 𝔽, L ≠ 0 →
        linPoly L ∣ ∑ i ∈ T, C.gatePoly i →
        (∃ a ∈ T, ¬ (linPoly L ∣ C.gatePoly a)) →
        linPoly L ∣ Q.toMvPoly ∧ 2 ≤ T.card) := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hcardT : 1 ≤ T.card := Finset.card_pos.2 hTne
    have hle : T.card ≤ k := by simpa using Finset.card_le_univ T
    have hkeq : T.card = k := by omega
    apply hTprop
    exact Finset.eq_univ_of_card T (by simpa using hkeq)
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let CT : SPSCircuit 𝔽 n T.card d :=
    { coeff := fun i => C.coeff (eT i).1
      forms := fun i j => C.forms (eT i).1 j }
  have hCT_gate : ∀ i : Fin T.card, CT.gatePoly i = C.gatePoly (eT i).1 := fun _ => rfl
  have hCT_nz : ∀ i : Fin T.card, CT.gatePoly i ≠ 0 :=
    fun i => C.gatePoly_ne_zero_of_minimal hk2 hmin (eT i).1
  obtain ⟨c, hc, G, Q, _, _, hQsimp, hGnz, hGeq, _, _, _⟩ :=
    factorOutCommonLinearFactors (Finset.card_pos.2 hTne) CT hCT_nz
  let D : MvPolynomial (Fin n) 𝔽 := ∏ t : Fin c, linPoly (G t)
  have hDnz : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro t _
    exact (linPoly_eq_zero_iff (G t)).not.2 (hGnz t)
  have hsum_eq : ∑ i ∈ T, C.gatePoly i = D * Q.toMvPoly := by
    have h1 : ∑ i ∈ T, C.gatePoly i = ∑ i : Fin T.card, CT.gatePoly i := by
      rw [← Finset.sum_coe_sort T (fun x => C.gatePoly x)]
      exact (Fintype.sum_equiv eT _ _ (fun i => rfl)).symm
    rw [h1, SPSCircuit.toMvPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact hGeq i
  have hQmin : Q.IsMinimal := by
    intro S hSne hSuniv hS0
    let S' : Finset (Fin k) := S.image (fun i => (eT i).1)
    have hS'sub : S' ⊆ T := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      exact (eT i).2
    have hS'ne : S'.Nonempty := hSne.image _
    have hS'prop : S' ≠ Finset.univ := fun heq => hTprop (Finset.eq_univ_iff_forall.2
      fun x => hS'sub (heq ▸ Finset.mem_univ x))
    have hsumS' : ∑ x ∈ S', C.gatePoly x = 0 := by
      have hinj : Function.Injective (fun i : Fin T.card => (eT i).1) :=
        fun a b hab => eT.injective (Subtype.ext hab)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have hfac : ∑ i ∈ S, C.gatePoly (eT i).1 = D * ∑ i ∈ S, Q.gatePoly i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        exact hGeq i
      rw [hfac, hS0, mul_zero]
    exact hmin S' hS'ne hS'prop hsumS'
  have hQnz : Q.toMvPoly ≠ 0 := by
    intro h0
    apply hmin T hTne hTprop
    rw [hsum_eq, h0, mul_zero]
  refine ⟨d - c, Nat.sub_le d c, Q, hQsimp, hQmin, hQnz, ?_⟩
  intro L hL hdvd ⟨a, haT, hnot⟩
  have hnotD : ¬ (linPoly L ∣ D) := by
    intro hLD
    apply hnot
    let ia : Fin T.card := eT.symm ⟨a, haT⟩
    have hia : (eT ia).1 = a := congrArg Subtype.val (eT.apply_symm_apply ⟨a, haT⟩)
    have hgate_a : C.gatePoly a = D * Q.gatePoly ia := by
      rw [← hia, ← hCT_gate ia, hGeq ia]
    rw [hgate_a]
    exact dvd_mul_of_dvd_left hLD _
  have hdvdQ : linPoly L ∣ Q.toMvPoly := by
    rw [hsum_eq] at hdvd
    rcases (prime_linPoly hL).dvd_or_dvd hdvd with hD' | hQ'
    · exact absurd hD' hnotD
    · exact hQ'
  refine ⟨hdvdQ, ?_⟩
  by_contra hlt2
  have hcard1 : T.card = 1 := by
    have := Finset.card_pos.2 hTne
    omega
  have hT_eq : T = {a} := by
    rcases Finset.card_eq_one.1 hcard1 with ⟨b, rfl⟩
    have hab : a = b := Finset.mem_singleton.1 haT
    subst hab
    rfl
  rw [hT_eq, Finset.sum_singleton] at hdvd
  exact hnot hdvd

/-- **High-GCD `2`-LDC Matching Bound (`sps_high_gcd_2ldc_bound`):**
Given a simple `ΣΠΣ(k, d)` circuit `C` (`0 < k`, `0 < d`, all gates nonzero) and `r` linearly
independent forms `L : Fin r → (Fin n → 𝔽)` such that for every `t : Fin r`, reducing modulo `L t`
produces at least `c_t` common factors across all `k` gates with `d ≤ 2 * c_t`, we obtain
`r ≤ 2 * k * (Nat.log 2 (k * d) + 1)`. -/
theorem sps_high_gcd_2ldc_bound {𝔽 : Type*} [Field 𝔽] {n k d r : ℕ}
    (hk : 0 < k) (hd : 0 < d) (C : SPSCircuit 𝔽 n k d)
    (hsimp : C.IsSimple) (hgates : ∀ i : Fin k, C.gatePoly i ≠ 0)
    (L : Fin r → (Fin n → 𝔽)) (hindep : LinearIndependent 𝔽 L)
    (hmatch_data : ∀ t : Fin r,
      ∃ (c : ℕ) (ι : Fin k → Fin c ↪ Fin d),
        d ≤ 2 * c ∧
        ∀ (u : Fin c) (i : Fin k),
          ∃ α β : 𝔽, α ≠ 0 ∧ C.forms i (ι i u) - α • C.forms ⟨0, hk⟩ (ι ⟨0, hk⟩ u) = β • L t) :
    r ≤ 2 * k * (Nat.log 2 (k * d) + 1) := by
  let i0 : Fin k := ⟨0, hk⟩
  have hcf : ∀ i : Fin k, C.coeff i ≠ 0 ∧ ∀ j : Fin d, C.forms i j ≠ 0 :=
    fun i => C.coeff_and_forms_ne_zero (hgates i)
  have hpair : ∀ t : Fin r,
      ∃ (c : ℕ) (ι : Fin k → Fin c ↪ Fin d) (partner : Fin c → Fin k),
        d ≤ 2 * c ∧
        (∀ u : Fin c, partner u ≠ i0) ∧
        (∀ u : Fin c, ∃ a b : 𝔽,
          a • C.forms i0 (ι i0 u) + b • C.forms (partner u) (ι (partner u) u) = L t) := by
    intro t
    rcases hmatch_data t with ⟨c, ι, h2c, hrel⟩
    have hex_partner : ∀ u : Fin c,
        ∃ i : Fin k, i ≠ i0 ∧ ∃ a b : 𝔽,
          a • C.forms i0 (ι i0 u) + b • C.forms i (ι i u) = L t := by
      intro u
      have hnot_all : ∃ i : Fin k, ¬ (linPoly (C.forms i0 (ι i0 u)) ∣ C.gatePoly i) := by
        by_contra hall
        push Not at hall
        exact hsimp (C.forms i0 (ι i0 u)) ((hcf i0).2 (ι i0 u)) hall
      rcases hnot_all with ⟨i, hi_not⟩
      have hi_ne : i ≠ i0 := by
        intro heq
        subst heq
        exact hi_not (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun j : Fin d => linPoly (C.forms i0 j))
            (Finset.mem_univ (ι i0 u))) _)
      rcases hrel u i with ⟨α, β, _, hβ⟩
      have hβ0 : β ≠ 0 := by
        intro h0
        rw [h0, zero_smul, sub_eq_zero] at hβ
        apply hi_not
        have hd1 : linPoly (C.forms i0 (ι i0 u)) ∣ linPoly (C.forms i (ι i u)) :=
          (linPoly_dvd_linPoly_iff ((hcf i0).2 (ι i0 u)) _).2 ⟨α, hβ⟩
        exact dvd_trans hd1 (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem (fun j : Fin d => linPoly (C.forms i j))
            (Finset.mem_univ (ι i u))) _)
      refine ⟨i, hi_ne, -(β⁻¹ * α), β⁻¹, ?_⟩
      calc -(β⁻¹ * α) • C.forms i0 (ι i0 u) + β⁻¹ • C.forms i (ι i u)
          = β⁻¹ • (C.forms i (ι i u) - α • C.forms i0 (ι i0 u)) := by
            rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
            abel
        _ = β⁻¹ • (β • L t) := by rw [hβ]
        _ = L t := inv_smul_smul₀ hβ0 (L t)
    choose partner hne hspan using hex_partner
    exact ⟨c, ι, partner, h2c, hne, hspan⟩
  choose c ι partner h2c hne hspan using hpair
  let e : Fin k × Fin d ≃ Fin (k * d) := finProdFinEquiv
  let mkEdge : ∀ t : Fin r, Fin (c t) → Fin (k * d) × Fin (k * d) :=
    fun t u => (e (i0, ι t i0 u), e (partner t u, ι t (partner t u) u))
  have hmk_inj : ∀ t : Fin r, Function.Injective (mkEdge t) := by
    intro t u₁ u₂ h
    have h1 := congrArg Prod.snd (e.injective (congrArg Prod.fst h))
    exact (ι t i0).injective h1
  let sys : GenTwoSpanSystem 𝔽 (Fin n → 𝔽) r (k * d) :=
    { vec := fun v => C.forms (e.symm v).1 (e.symm v).2
      target := L
      target_indep := hindep
      matching := fun t => Finset.univ.image (mkEdge t)
      isMatching := fun t => by
        refine ⟨?_, ?_⟩
        · intro edge hedge
          rcases Finset.mem_image.1 hedge with ⟨u, _, rfl⟩
          intro heq
          exact (hne t u).symm (congrArg Prod.fst (e.injective heq))
        · intro e₁ he₁ e₂ he₂ hdiff
          rcases Finset.mem_image.1 he₁ with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.1 he₂ with ⟨u₂, _, rfl⟩
          have hune : u₁ ≠ u₂ := fun h => hdiff (by rw [h])
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h
            exact hune ((ι t i0).injective (congrArg Prod.snd (e.injective h)))
          · intro h
            exact (hne t u₂).symm (congrArg Prod.fst (e.injective h))
          · intro h
            exact hne t u₁ (congrArg Prod.fst (e.injective h))
          · intro h
            have heq := e.injective h
            have hp : partner t u₁ = partner t u₂ := congrArg Prod.fst heq
            have hj : ι t (partner t u₁) u₁ = ι t (partner t u₂) u₂ := congrArg Prod.snd heq
            rw [hp] at hj
            exact hune ((ι t (partner t u₂)).injective hj)
      edge_spans := fun t edge hedge => by
        rcases Finset.mem_image.1 hedge with ⟨u, _, rfl⟩
        simpa [mkEdge] using hspan t u }
  have hdens : sys.HasDensity 1 (2 * k) := by
    refine ⟨by omega, fun t => ?_⟩
    have hcard : (sys.matching t).card = c t := by
      change (Finset.univ.image (mkEdge t)).card = c t
      rw [Finset.card_image_of_injective _ (hmk_inj t), Finset.card_univ, Fintype.card_fin]
    rw [hcard, one_mul]
    calc k * d ≤ k * (2 * c t) := Nat.mul_le_mul_left k (h2c t)
      _ = 2 * k * c t := by ring
  have hbound := ds07_gen_two_span_log_bound sys (Nat.mul_pos hk hd) hdens
  simpa [one_mul] using hbound

/-- **Low-GCD Function-Field Degree-Reduction Step (`sps_low_gcd_function_field_step`):**
If `C : SPSCircuit 𝔽 n k d` is simple, minimal, and nonzero (`2 ≤ k`), and there is a subspace
`W ≤ (Fin n → 𝔽)` of dimension `w := Module.finrank 𝔽 W` containing at least `rW` linear factors
of every gate `i : Fin k`, then over `K := FractionRing (MvPolynomial (Fin w) 𝔽)` there exist
`d'' ≤ d - rW` and a simple, minimal, nonzero circuit `C_red : SPSCircuit K (n - w + 1) k d''`
such that any `q` linearly independent linear divisors of `C.toMvPoly` yield at least `q - w`
linearly independent linear divisors of `C_red.toMvPoly` over `K`. -/
theorem sps_low_gcd_function_field_step {𝔽 : Type*} [Field 𝔽] {n k d rW q : ℕ}
    (hk : 2 ≤ k) (C : SPSCircuit 𝔽 n k d)
    (hsimp : C.IsSimple) (hmin : C.IsMinimal) (hCnz : C.toMvPoly ≠ 0)
    (W : Submodule 𝔽 (Fin n → 𝔽))
    (hW_cover : ∀ i : Fin k, ∃ S : Finset (Fin d), rW ≤ S.card ∧ ∀ j ∈ S, C.forms i j ∈ W)
    (L : Fin q → (Fin n → 𝔽)) (hindep : LinearIndependent 𝔽 L)
    (hdvd : ∀ t : Fin q, linPoly (L t) ∣ C.toMvPoly) :
    let w := Module.finrank 𝔽 W
    let K := FractionRing (MvPolynomial (Fin w) 𝔽)
    ∃ (d'' : ℕ) (_ : d'' ≤ d - rW) (q' : ℕ) (_ : q ≤ q' + w)
      (C_red : SPSCircuit K (n - w + 1) k d'')
      (L' : Fin q' → (Fin (n - w + 1) → K)),
      C_red.IsSimple ∧ C_red.IsMinimal ∧ C_red.toMvPoly ≠ 0 ∧
      LinearIndependent K L' ∧
      ∀ t : Fin q', linPoly (L' t) ∣ C_red.toMvPoly := by
  classical
  intro w K
  set m := n - w
  obtain ⟨ιK, Ψ, proj, hΨ_inj, hΨ_C, hΨ_linPoly, hΨ_inW, hΨ_outW, hΨ_prop, hΨ_indep⟩ :=
    exists_function_field_restriction W
  have hkpos : 0 < k := by omega
  have hgates : ∀ i : Fin k, C.gatePoly i ≠ 0 :=
    fun i => C.gatePoly_ne_zero_of_minimal hk hmin i
  have hcf : ∀ i : Fin k, C.coeff i ≠ 0 ∧ ∀ j : Fin d, C.forms i j ≠ 0 :=
    fun i => C.coeff_and_forms_ne_zero (hgates i)
  let inW : Fin k → Finset (Fin d) :=
    fun i => Finset.univ.filter (fun j : Fin d => C.forms i j ∈ W)
  have hne_img : (Finset.univ.image (fun i : Fin k => (inW i).card)).Nonempty :=
    ⟨(inW ⟨0, hkpos⟩).card, Finset.mem_image.2 ⟨⟨0, hkpos⟩, Finset.mem_univ _, rfl⟩⟩
  let kMin : ℕ := (Finset.univ.image (fun i : Fin k => (inW i).card)).min' hne_img
  have hkMin_le : ∀ i : Fin k, kMin ≤ (inW i).card := fun i =>
    Finset.min'_le _ _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have hkMin_mem : kMin ∈ Finset.univ.image (fun i : Fin k => (inW i).card) :=
    Finset.min'_mem _ hne_img
  rcases Finset.mem_image.1 hkMin_mem with ⟨iMin, _, hiMin_eq⟩
  have hrW_le_kMin : rW ≤ kMin := by
    rw [← hiMin_eq]
    rcases hW_cover iMin with ⟨S, hScard, hSW⟩
    refine le_trans hScard (Finset.card_le_card ?_)
    intro j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hSW j hj⟩
  have hkMin_le_d : kMin ≤ d :=
    le_trans (hkMin_le ⟨0, hkpos⟩) (by simpa using Finset.card_le_univ (inW ⟨0, hkpos⟩))
  have hexA : ∀ i : Fin k, ∃ A : Finset (Fin d), A ⊆ inW i ∧ A.card = kMin :=
    fun i => Finset.exists_subset_card_eq (hkMin_le i)
  choose A hAsub hAcard using hexA
  let Bset : Fin k → Finset (Fin d) := fun i => Finset.univ \ A i
  have hBcard : ∀ i : Fin k, (Bset i).card = d - kMin := by
    intro i
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hAcard i]
  have hBiMin_out : ∀ j ∈ Bset iMin, C.forms iMin j ∉ W := by
    intro j hj hjW
    have hAeq : A iMin = inW iMin :=
      Finset.eq_of_subset_of_card_le (hAsub iMin) (by rw [hAcard iMin, hiMin_eq])
    have hjIn : j ∈ inW iMin := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjW⟩
    rw [← hAeq] at hjIn
    exact (Finset.mem_sdiff.1 hj).2 hjIn
  have hpick_c : ∀ (i : Fin k) (j : Fin d), C.forms i j ∈ W →
      ∃ c : K, c ≠ 0 ∧ Ψ (linPoly (C.forms i j)) = MvPolynomial.C c * MvPolynomial.X 0 :=
    fun i j hjW => hΨ_inW (C.forms i j) hjW ((hcf i).2 j)
  let cFactor : ∀ (i : Fin k) (j : Fin d), K := fun i j =>
    if h : C.forms i j ∈ W then (hpick_c i j h).choose else 1
  have hcFactor_spec : ∀ (i : Fin k) (j : Fin d) (hjW : C.forms i j ∈ W),
      cFactor i j ≠ 0 ∧ Ψ (linPoly (C.forms i j)) = MvPolynomial.C (cFactor i j) * MvPolynomial.X 0 := by
    intro i j hjW
    simpa [cFactor, hjW] using (hpick_c i j hjW).choose_spec
  let eB : ∀ i : Fin k, Fin (d - kMin) ≃ Bset i :=
    fun i => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard i])).symm
  let C_red : SPSCircuit K (m + 1) k (d - kMin) :=
    { coeff := fun i => ιK (C.coeff i) * ∏ j ∈ A i, cFactor i j
      forms := fun i r => proj (C.forms i (eB i r).1) }
  have hgate_eq : ∀ i : Fin k,
      Ψ (C.gatePoly i) = (MvPolynomial.X (0 : Fin (m + 1))) ^ kMin * C_red.gatePoly i := by
    intro i
    rw [SPSCircuit.gatePoly, SPSCircuit.gatePoly, map_mul, hΨ_C, map_prod]
    have hsplit : (∏ j : Fin d, Ψ (linPoly (C.forms i j))) =
        (∏ j ∈ A i, Ψ (linPoly (C.forms i j))) * (∏ j ∈ Bset i, Ψ (linPoly (C.forms i j))) := by
      have hdisj : Disjoint (A i) (Bset i) := Finset.disjoint_sdiff
      have hunion : A i ∪ Bset i = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.prod_union hdisj, hunion]
    have hAprod : (∏ j ∈ A i, Ψ (linPoly (C.forms i j))) =
        MvPolynomial.C (∏ j ∈ A i, cFactor i j) * (MvPolynomial.X (0 : Fin (m + 1))) ^ kMin := by
      have hcongr : (∏ j ∈ A i, Ψ (linPoly (C.forms i j))) =
          ∏ j ∈ A i, (MvPolynomial.C (cFactor i j) * MvPolynomial.X (0 : Fin (m + 1))) := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hjW : C.forms i j ∈ W := (Finset.mem_filter.1 (hAsub i hj)).2
        exact (hcFactor_spec i j hjW).2
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, hAcard i, map_prod]
    have hBprod : (∏ j ∈ Bset i, Ψ (linPoly (C.forms i j))) =
        ∏ r : Fin (d - kMin), linPoly (C_red.forms i r) := by
      rw [← Finset.prod_coe_sort (Bset i)]
      refine (Fintype.prod_equiv (eB i) _ _ (fun r => ?_)).symm
      exact (hΨ_linPoly (C.forms i (eB i r).1)).symm
    rw [hsplit, hAprod, hBprod]
    simp only [C_red, map_mul]
    ring
  have hX0_nz : (MvPolynomial.X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) ^ kMin ≠ 0 :=
    pow_ne_zero kMin (MvPolynomial.X_ne_zero 0)
  have hsum_eq : ∀ S : Finset (Fin k),
      Ψ (∑ i ∈ S, C.gatePoly i) =
        (MvPolynomial.X (0 : Fin (m + 1))) ^ kMin * ∑ i ∈ S, C_red.gatePoly i := by
    intro S
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact hgate_eq i
  have hCred_min : C_red.IsMinimal := by
    intro S hSne hSprop h0
    apply hmin S hSne hSprop
    apply hΨ_inj
    rw [hsum_eq S, h0, mul_zero, map_zero]
  have hCred_nz : C_red.toMvPoly ≠ 0 := by
    intro h0
    apply hCnz
    apply hΨ_inj
    rw [SPSCircuit.toMvPoly, hsum_eq Finset.univ, ← SPSCircuit.toMvPoly, h0, mul_zero, map_zero]
  have hCred_coeff_nz : ∀ i : Fin k, C_red.coeff i ≠ 0 := by
    intro i
    apply mul_ne_zero ((map_ne_zero ιK).2 (hcf i).1)
    apply Finset.prod_ne_zero_iff.2
    intro j hj
    exact (hcFactor_spec i j (Finset.mem_filter.1 (hAsub i hj)).2).1
  have hCred_simp : C_red.IsSimple := by
    intro H hH hall
    by_cases htail : ∃ q : Fin m, H q.succ ≠ 0
    · rcases htail with ⟨q0, hq0⟩
      have hpick_j : ∀ i : Fin k, ∃ (j : Fin d) (α : K),
          α ≠ 0 ∧ C.forms i j ∉ W ∧ proj (C.forms i j) = α • H := by
        intro i
        rcases linPoly_dvd_prod_exists hH (hCred_coeff_nz i) (C_red.forms i) (hall i) with ⟨r, α, hα⟩
        have hα0 : α ≠ 0 := by
          intro h0
          have hform0 : C_red.forms i r = 0 := by rw [hα, h0, zero_smul]
          have hzero_lin : Ψ (linPoly (C.forms i (eB i r).1)) = 0 := by
            rw [hΨ_linPoly]
            change linPoly (C_red.forms i r) = 0
            rw [hform0, linPoly_zero]
          have hC0 : C.forms i (eB i r).1 = 0 :=
            (linPoly_eq_zero_iff _).1 (hΨ_inj (by rwa [map_zero]))
          exact (hcf i).2 (eB i r).1 hC0
        have houtW : C.forms i (eB i r).1 ∉ W := by
          intro hinW
          rcases hΨ_inW _ hinW ((hcf i).2 (eB i r).1) with ⟨c, _, hcEq⟩
          have hlinEq : linPoly (proj (C.forms i (eB i r).1)) =
              linPoly (Pi.single 0 c) := by
            rw [← hΨ_linPoly, hcEq, linPoly, Finset.sum_eq_single 0]
            · simp
            · intro idx _ hidx0
              simp [Pi.single_eq_of_ne hidx0]
            · intro hmem
              exact absurd (Finset.mem_univ 0) hmem
          have hproj_eq := linPoly_injective hlinEq
          have hq_zero : proj (C.forms i (eB i r).1) q0.succ = 0 := by
            rw [hproj_eq]
            simp
          have hq_nz : proj (C.forms i (eB i r).1) q0.succ ≠ 0 := by
            change (C_red.forms i r) q0.succ ≠ 0
            rw [hα, Pi.smul_apply, smul_eq_mul]
            exact mul_ne_zero hα0 hq0
          exact hq_nz hq_zero
        exact ⟨(eB i r).1, α, hα0, houtW, hα⟩
      choose jIdx αVal hα0 hjOut hprojEq using hpick_j
      let i0 : Fin k := ⟨0, hkpos⟩
      apply hsimp (C.forms i0 (jIdx i0)) ((hcf i0).2 (jIdx i0))
      intro i
      have hpropK : proj (C.forms i (jIdx i)) = (αVal i * (αVal i0)⁻¹) • proj (C.forms i0 (jIdx i0)) := by
        rw [hprojEq i, hprojEq i0, smul_smul, mul_assoc, inv_mul_cancel₀ (hα0 i0), mul_one]
      rcases hΨ_prop _ _ (hjOut i0) (hjOut i) _ hpropK with ⟨μ, hμ⟩
      have hd1 : linPoly (C.forms i0 (jIdx i0)) ∣ linPoly (C.forms i (jIdx i)) :=
        (linPoly_dvd_linPoly_iff ((hcf i0).2 (jIdx i0)) _).2 ⟨μ, hμ⟩
      exact dvd_trans hd1 (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun j : Fin d => linPoly (C.forms i j)) (Finset.mem_univ (jIdx i))) _)
    · push Not at htail
      have hH0 : H 0 ≠ 0 := by
        intro h0
        apply hH
        funext idx
        exact Fin.cases h0 htail idx
      rcases linPoly_dvd_prod_exists hH (hCred_coeff_nz iMin) (C_red.forms iMin) (hall iMin) with
        ⟨r, α, hα⟩
      rcases hΨ_outW _ (hBiMin_out (eB iMin r).1 (eB iMin r).2) with ⟨q0, hq0⟩
      have hq_zero : (C_red.forms iMin r) q0.succ = 0 := by
        rw [hα, Pi.smul_apply, smul_eq_mul, htail q0, mul_zero]
      exact hq0 hq_zero
  obtain ⟨I, hIcard, hInotW, hIindep⟩ := hΨ_indep L hindep
  let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let L' : Fin I.card → (Fin (m + 1) → K) := fun s => proj (L (eI s).1)
  have hL'_indep : LinearIndependent K L' := hIindep.comp eI eI.injective
  have hL'_dvd : ∀ s : Fin I.card, linPoly (L' s) ∣ C_red.toMvPoly := by
    intro s
    have htI : (eI s).1 ∈ I := (eI s).2
    have hnotW : L (eI s).1 ∉ W := hInotW _ htI
    have hdvd_Ψ : linPoly (L' s) ∣ (MvPolynomial.X (0 : Fin (m + 1))) ^ kMin * C_red.toMvPoly := by
      rw [SPSCircuit.toMvPoly, ← hsum_eq Finset.univ]
      change linPoly (proj (L (eI s).1)) ∣ Ψ C.toMvPoly
      rw [← hΨ_linPoly]
      exact map_dvd Ψ (hdvd (eI s).1)
    have hprime := prime_linPoly (hL'_indep.ne_zero s)
    have hnot_X0 : ¬ (linPoly (L' s) ∣ MvPolynomial.X (0 : Fin (m + 1))) := by
      intro hdX
      have hXeq : MvPolynomial.X (0 : Fin (m + 1)) = linPoly (Pi.single 0 (1 : K)) := by
        rw [linPoly, Finset.sum_eq_single 0]
        · simp
        · intro idx _ hidx0
          simp [Pi.single_eq_of_ne hidx0]
        · intro hm
          exact absurd (Finset.mem_univ 0) hm
      rw [hXeq] at hdX
      rcases (linPoly_dvd_linPoly_iff (hL'_indep.ne_zero s) _).1 hdX with ⟨α, hα⟩
      rcases hΨ_outW _ hnotW with ⟨q0, hq0⟩
      have h0 : (Pi.single 0 (1 : K) : Fin (m + 1) → K) q0.succ = 0 :=
        Pi.single_eq_of_ne (Fin.succ_ne_zero q0) _
      have h1 : α * L' s q0.succ = 0 := by
        have := congrFun hα q0.succ
        simpa [Pi.smul_apply, smul_eq_mul, h0] using this.symm
      rcases mul_eq_zero.1 h1 with rfl | hL0
      · have := congrFun hα 0
        simp at this
      · exact hq0 hL0
    have hnot_pow : ∀ p : ℕ, ¬ (linPoly (L' s) ∣ (MvPolynomial.X (0 : Fin (m + 1))) ^ p) := by
      intro p
      induction p with
      | zero =>
        rw [pow_zero]
        intro h1
        exact hprime.not_isUnit (isUnit_of_dvd_one h1)
      | succ p ih =>
        rw [pow_succ]
        intro hmul
        rcases hprime.dvd_or_dvd hmul with hp | hX
        · exact ih hp
        · exact hnot_X0 hX
    rcases hprime.dvd_or_dvd hdvd_Ψ with hpow | hC
    · exact absurd hpow (hnot_pow kMin)
    · exact hC
  exact ⟨d - kMin, Nat.sub_le_sub_left hrW_le_kMin d, I.card, hIcard, C_red, L',
    hCred_simp, hCred_min, hCred_nz, hL'_indep, hL'_dvd⟩

/-- Reducing a `ΣΠΣ(k, d)` circuit modulo a nonzero linear form `L` (`L i₀ ≠ 0`) produces a
`ΣΠΣ(k, d)` circuit in `m` variables whose gate polynomials equal `elimHom L i₀ (C.gatePoly i)`. -/
def SPSCircuit.elimMod {𝔽 : Type*} [Field 𝔽] {m k d : ℕ}
    (C : SPSCircuit 𝔽 (m + 1) k d) (L : Fin (m + 1) → 𝔽) (i₀ : Fin (m + 1)) :
    SPSCircuit 𝔽 m k d where
  coeff := C.coeff
  forms := fun i j => elimForm L i₀ (C.forms i j)

/-- Each gate of `C.elimMod L i₀` computes `elimHom L i₀ (C.gatePoly i)`. -/
theorem SPSCircuit.elimMod_gatePoly {𝔽 : Type*} [Field 𝔽] {m k d : ℕ}
    (C : SPSCircuit 𝔽 (m + 1) k d) (L : Fin (m + 1) → 𝔽) (i₀ : Fin (m + 1)) (i : Fin k) :
    (C.elimMod L i₀).gatePoly i = elimHom L i₀ (C.gatePoly i) := by
  simp only [SPSCircuit.gatePoly, SPSCircuit.elimMod, map_mul, map_prod, elimHom_linPoly]
  have hC : elimHom L i₀ (MvPolynomial.C (C.coeff i)) = MvPolynomial.C (C.coeff i) := by
    simp [elimHom]
  rw [hC]

/-- The total polynomial of `C.elimMod L i₀` equals `elimHom L i₀ C.toMvPoly`. -/
theorem SPSCircuit.elimMod_toMvPoly {𝔽 : Type*} [Field 𝔽] {m k d : ℕ}
    (C : SPSCircuit 𝔽 (m + 1) k d) (L : Fin (m + 1) → 𝔽) (i₀ : Fin (m + 1)) :
    (C.elimMod L i₀).toMvPoly = elimHom L i₀ C.toMvPoly := by
  rw [SPSCircuit.toMvPoly, SPSCircuit.toMvPoly, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact C.elimMod_gatePoly L i₀ i

/-- **Coupled Dvir–Shpilka Inductive Rank & Linear-Divisor Bounds
(`ds07_sps_rank_and_divisor_bounds`):**
Over every field `𝔽` (arbitrary characteristic, finite or infinite) and every `k ≥ 2`:
1. Every simple, minimal, identically-zero `ΣΠΣ(k, d)` circuit satisfies `C.rank ≤ ds07RankBound k d`.
2. Every simple, minimal, nonzero `ΣΠΣ(k, d)` circuit admits at most `ds07DivisorBound k d`
   linearly independent homogeneous linear divisors. -/
theorem ds07_sps_rank_and_divisor_bounds.{u} :
    ∀ k : ℕ,
      (∀ {𝔽 : Type u} [Field 𝔽] {n d : ℕ} (C : SPSCircuit 𝔽 n k d),
        2 ≤ k → C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ ds07RankBound k d) ∧
      (∀ {𝔽 : Type u} [Field 𝔽] {n d q : ℕ} (C : SPSCircuit 𝔽 n k d),
        2 ≤ k → C.IsSimple → C.IsMinimal → C.toMvPoly ≠ 0 →
        ∀ (L : Fin q → (Fin n → 𝔽)), LinearIndependent 𝔽 L →
        (∀ t : Fin q, linPoly (L t) ∣ C.toMvPoly) →
        q ≤ ds07DivisorBound k d) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk2 : k < 2
    · exact ⟨fun _ h => by omega, fun _ h => by omega⟩
    · have hge2 : 2 ≤ k := by omega
      by_cases heq2 : k = 2
      · subst heq2
        refine ⟨fun C _ hzero hsimp hmin => ?_, fun C _ hsimp hmin hnz L hindep hdvd => ?_⟩
        · rw [ds07_sps2_zero_rank_eq_zero C hzero hsimp hmin]
          exact Nat.zero_le _
        · have hgates : ∀ i : Fin 2, C.gatePoly i ≠ 0 :=
            fun i => C.gatePoly_ne_zero_of_minimal le_rfl hmin i
          exact ds07_sps2_linear_divisors_bound C hsimp hnz hgates L hindep hdvd
      · have hk3 : 3 ≤ k := by omega
        -- Part 1: Rank bound `R(k, d)` for simple, minimal, zero `ΣΠΣ(k, d)` circuits.
        have hRank : ∀ {𝔽 : Type u} [Field 𝔽] {n d : ℕ} (C : SPSCircuit 𝔽 n k d),
            C.IsZero → C.IsSimple → C.IsMinimal → C.rank ≤ ds07RankBound k d := by
          intro 𝔽 _ n d C hzero hsimp hmin
          by_cases heq3 : k = 3
          · subst heq3
            exact ds07_sps3_rank_bound C hzero hsimp hmin
          · have hk4 : 4 ≤ k := by omega
            classical
            rw [ds07RankBound_eq_of_ge_four hk4]
            let gateSpan : Fin k → Submodule 𝔽 (Fin n → 𝔽) :=
              fun i => Submodule.span 𝔽 (Set.range (C.forms i))
            have hspan_le : C.spanSubspace ≤ (Finset.univ : Finset (Fin k)).sup gateSpan := by
              rw [SPSCircuit.spanSubspace, Submodule.span_le]
              rintro v ⟨i, j, rfl⟩
              exact Finset.le_sup (f := gateSpan) (Finset.mem_univ i)
                (Submodule.subset_span ⟨j, rfl⟩)
            have hrank_sum : C.rank ≤ ∑ i : Fin k, Module.finrank 𝔽 (gateSpan i) := by
              have hfin_sup : ∀ s : Finset (Fin k),
                  Module.finrank 𝔽 (s.sup gateSpan : Submodule 𝔽 (Fin n → 𝔽)) ≤
                    ∑ i ∈ s, Module.finrank 𝔽 (gateSpan i) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ihs =>
                  rw [Finset.sup_insert, Finset.sum_insert ha]
                  let A := gateSpan a
                  let B := s.sup gateSpan
                  let addMap : (A × B) →ₗ[𝔽] (A ⊔ B : Submodule 𝔽 (Fin n → 𝔽)) :=
                    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
                      map_add' := fun p q => by apply Subtype.ext; simp [add_assoc, add_left_comm]
                      map_smul' := fun c p => by apply Subtype.ext; simp }
                  have hsurj : Function.Surjective addMap := by
                    rintro ⟨v, hv⟩
                    rcases Submodule.mem_sup.1 hv with ⟨x, hx, y, hy, rfl⟩
                    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
                  have hle : Module.finrank 𝔽 (A ⊔ B : Submodule 𝔽 (Fin n → 𝔽)) ≤
                      Module.finrank 𝔽 (A × B) :=
                    LinearMap.finrank_le_finrank_of_surjective hsurj
                  rw [Module.finrank_prod] at hle
                  exact le_trans hle (Nat.add_le_add_left ihs _)
              calc C.rank
                  ≤ Module.finrank 𝔽 (((Finset.univ : Finset (Fin k)).sup gateSpan :
                      Submodule 𝔽 (Fin n → 𝔽))) :=
                    Submodule.finrank_mono hspan_le
                _ ≤ ∑ i : Fin k, Module.finrank 𝔽 (gateSpan i) := hfin_sup Finset.univ
            have hkpos : 0 < k := by omega
            have hmax_ex : ∃ i₀ : Fin k, C.rank ≤ k * Module.finrank 𝔽 (gateSpan i₀) := by
              have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
              obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image Finset.univ
                (fun i : Fin k => Module.finrank 𝔽 (gateSpan i)) hne
              refine ⟨i₀, le_trans hrank_sum ?_⟩
              calc ∑ i : Fin k, Module.finrank 𝔽 (gateSpan i)
                  ≤ ∑ _i : Fin k, Module.finrank 𝔽 (gateSpan i₀) :=
                    Finset.sum_le_sum (fun i _ => hi₀max i (Finset.mem_univ i))
                _ = k * Module.finrank 𝔽 (gateSpan i₀) := by
                    simp [Finset.sum_const, Fintype.card_fin]
            rcases hmax_ex with ⟨i₀, hrank_i₀⟩
            let r0 := Module.finrank 𝔽 (gateSpan i₀)
            obtain ⟨L, hLindep, hLmem⟩ :=
              exists_linearIndependent_in_spanning_set (𝔽 := 𝔽) (Set.range (C.forms i₀))
            -- For each subset `T ⊆ univ.erase i₀` with `2 ≤ T.card`, construct `Q_T` once.
            let properSubsets : Finset (Finset (Fin k)) :=
              (Finset.univ.erase i₀).powerset.filter (fun T => 2 ≤ T.card)
            have hT_props : ∀ T ∈ properSubsets, T.Nonempty ∧ T ≠ Finset.univ ∧ T.card ≤ k - 1 := by
              intro T hT
              simp only [properSubsets, Finset.mem_filter, Finset.mem_powerset] at hT
              have hcard2 : 2 ≤ T.card := hT.2
              have hnot_i0 : i₀ ∉ T := fun h => (Finset.mem_erase.1 (hT.1 h)).1 rfl
              refine ⟨Finset.card_pos.1 (by omega), fun hu => hnot_i0 (hu ▸ Finset.mem_univ i₀), ?_⟩
              have hle := Finset.card_le_card hT.1
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hle
              exact hle
            have hexQ : ∀ T : { T // T ∈ properSubsets },
                ∃ (d' : ℕ) (_ : d' ≤ d) (Q : SPSCircuit 𝔽 n T.1.card d'),
                  Q.IsSimple ∧ Q.IsMinimal ∧ Q.toMvPoly ≠ 0 ∧
                  (∀ v : Fin n → 𝔽, v ≠ 0 →
                    linPoly v ∣ ∑ i ∈ T.1, C.gatePoly i →
                    (∃ a ∈ T.1, ¬ (linPoly v ∣ C.gatePoly a)) →
                    linPoly v ∣ Q.toMvPoly ∧ 2 ≤ T.1.card) := by
              intro T
              have hp := hT_props T.1 T.2
              exact sps_restrict_proper_subcircuit C hmin T.1 hp.1 hp.2.1
            choose dT hdT QT hQTsimp hQTmin hQTnz hQTdvd using hexQ
            have hcover : ∀ t : Fin r0, ∃ T : { T // T ∈ properSubsets },
                linPoly (L t) ∣ (QT T).toMvPoly := by
              intro t
              have hLt_nz : L t ≠ 0 := hLindep.ne_zero t
              have hdvd_i0 : linPoly (L t) ∣ C.gatePoly i₀ := by
                rcases hLmem t with ⟨j₀, hj₀⟩
                rw [← hj₀]
                exact dvd_mul_of_dvd_right
                  (Finset.dvd_prod_of_mem (fun j : Fin d => linPoly (C.forms i₀ j))
                    (Finset.mem_univ j₀)) _
              have hnot_all : ∃ i₁ : Fin k, ¬ (linPoly (L t) ∣ C.gatePoly i₁) := by
                by_contra hall
                push Not at hall
                exact hsimp (L t) hLt_nz hall
              rcases hnot_all with ⟨i₁, hi₁_not⟩
              have hi₁_ne : i₁ ≠ i₀ := fun heq => hi₁_not (heq ▸ hdvd_i0)
              have hex_coord : ∃ p₀ : Fin n, L t p₀ ≠ 0 := by
                by_contra hall
                push Not at hall
                exact hLt_nz (funext hall)
              rcases hex_coord with ⟨p₀, hp₀⟩
              cases n with
              | zero => exact Fin.elim0 p₀
              | succ m' =>
                have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, elimHom (L t) p₀ (C.gatePoly i) = 0 := by
                  have hsum_all : ∑ i : Fin k, elimHom (L t) p₀ (C.gatePoly i) = 0 := by
                    rw [← map_sum, ← SPSCircuit.toMvPoly, hzero, map_zero]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_all
                  have hkill : elimHom (L t) p₀ (C.gatePoly i₀) = 0 :=
                    (linPoly_dvd_iff_elimHom_eq_zero hp₀ _).1 hdvd_i0
                  rwa [hkill, zero_add] at hsum_all
                obtain ⟨T, hTsub, hi₁T, hTsum, _⟩ := exists_minimal_zero_subset_mem
                  (Finset.mem_erase.2 ⟨hi₁_ne, Finset.mem_univ i₁⟩) hsum_erase
                have hdvd_T : linPoly (L t) ∣ ∑ i ∈ T, C.gatePoly i := by
                  rw [linPoly_dvd_iff_elimHom_eq_zero hp₀, map_sum]
                  exact hTsum
                have hTcard2 : 2 ≤ T.card := by
                  by_contra hlt2
                  have hpos : 0 < T.card := Finset.card_pos.2 ⟨i₁, hi₁T⟩
                  have h1 : T.card = 1 := by omega
                  rcases Finset.card_eq_one.1 h1 with ⟨b, rfl⟩
                  have heq : i₁ = b := Finset.mem_singleton.1 hi₁T
                  subst heq
                  rw [Finset.sum_singleton] at hdvd_T
                  exact hi₁_not hdvd_T
                have hTmem : T ∈ properSubsets :=
                  Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTsub, hTcard2⟩
                refine ⟨⟨T, hTmem⟩, ?_⟩
                exact (hQTdvd ⟨T, hTmem⟩ (L t) hLt_nz hdvd_T ⟨i₁, hi₁T, hi₁_not⟩).1
            have hT_bound : ∀ T : { T // T ∈ properSubsets },
                (Finset.univ.filter (fun t : Fin r0 => linPoly (L t) ∣ (QT T).toMvPoly)).card ≤
                  ds07DivisorBound (k - 1) d := by
              intro T
              let S := Finset.univ.filter (fun t : Fin r0 => linPoly (L t) ∣ (QT T).toMvPoly)
              let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
              let LS : Fin S.card → (Fin n → 𝔽) := fun u => L (eS u).1
              have hLS_indep : LinearIndependent 𝔽 LS :=
                hLindep.comp (fun u => (eS u).1) (fun a b h => eS.injective (Subtype.ext h))
              have hLS_dvd : ∀ u : Fin S.card, linPoly (LS u) ∣ (QT T).toMvPoly :=
                fun u => (Finset.mem_filter.1 (eS u).2).2
              have hp := hT_props T.1 T.2
              have hcard_ge2 : 2 ≤ T.1.card := (Finset.mem_filter.1 T.2).2
              have hcard_lt : T.1.card < k := by omega
              have hbound1 := (ih T.1.card hcard_lt).2 (QT T) hcard_ge2
                (hQTsimp T) (hQTmin T) (hQTnz T) LS hLS_indep hLS_dvd
              have hbound2 : ds07DivisorBound T.1.card (dT T) ≤ ds07DivisorBound T.1.card d :=
                (ds07Bounds_mono_d T.1.card (hdT T)).2
              have hbound3 : ds07DivisorBound T.1.card d ≤ ds07DivisorBound (k - 1) d :=
                ds07DivisorBound_mono_k hp.2.2 d
              exact le_trans hbound1 (le_trans hbound2 hbound3)
            have hr0_le : r0 ≤ 2 ^ (k - 1) * ds07DivisorBound (k - 1) d := by
              have hsub_union : (Finset.univ : Finset (Fin r0)) ⊆
                  properSubsets.attach.biUnion
                    (fun T => Finset.univ.filter (fun t : Fin r0 => linPoly (L t) ∣ (QT T).toMvPoly)) := by
                intro t _
                rcases hcover t with ⟨T, hT⟩
                exact Finset.mem_biUnion.2 ⟨T, Finset.mem_attach _ T,
                  Finset.mem_filter.2 ⟨Finset.mem_univ t, hT⟩⟩
              calc r0 = (Finset.univ : Finset (Fin r0)).card := by simp
                _ ≤ (properSubsets.attach.biUnion (fun T =>
                      Finset.univ.filter (fun t : Fin r0 => linPoly (L t) ∣ (QT T).toMvPoly))).card :=
                    Finset.card_le_card hsub_union
                _ ≤ ∑ T ∈ properSubsets.attach,
                      (Finset.univ.filter (fun t : Fin r0 => linPoly (L t) ∣ (QT T).toMvPoly)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _T ∈ properSubsets.attach, ds07DivisorBound (k - 1) d :=
                    Finset.sum_le_sum (fun T _ => hT_bound T)
                _ = properSubsets.card * ds07DivisorBound (k - 1) d := by
                    simp [Finset.sum_const]
                _ ≤ 2 ^ (k - 1) * ds07DivisorBound (k - 1) d := by
                    have hps_le : properSubsets.card ≤ 2 ^ (k - 1) := by
                      calc properSubsets.card
                          ≤ (Finset.univ.erase i₀).powerset.card :=
                            Finset.card_le_card (Finset.filter_subset _ _)
                        _ = 2 ^ (Finset.univ.erase i₀).card := Finset.card_powerset _
                        _ = 2 ^ (k - 1) := by
                            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                              Fintype.card_fin]
                    exact Nat.mul_le_mul_right _ hps_le
            calc C.rank ≤ k * r0 := hrank_i₀
              _ ≤ k * (2 ^ (k - 1) * ds07DivisorBound (k - 1) d) := Nat.mul_le_mul_left k hr0_le
              _ = k * 2 ^ (k - 1) * ds07DivisorBound (k - 1) d := by ring
        -- Part 2: Linear-divisor bound `F(k, d)` via strong induction on `d`.
        have hDiv : ∀ d : ℕ, ∀ {𝔽 : Type u} [Field 𝔽] {n q : ℕ} (C : SPSCircuit 𝔽 n k d),
            C.IsSimple → C.IsMinimal → C.toMvPoly ≠ 0 →
            ∀ (L : Fin q → (Fin n → 𝔽)), LinearIndependent 𝔽 L →
            (∀ t : Fin q, linPoly (L t) ∣ C.toMvPoly) →
            q ≤ ds07DivisorBound k d := by
          intro d
          induction d using Nat.strong_induction_on with
          | _ d ihd =>
            intro 𝔽 _ n q C hsimp hmin hCnz L hindep hdvd
            cases d with
            | zero =>
              rw [ds07DivisorBound_zero, Nat.le_zero]
              by_contra hq0
              let t₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq0⟩
              have hconst : C.toMvPoly = MvPolynomial.C (∑ i : Fin k, C.coeff i) := by
                rw [SPSCircuit.toMvPoly, map_sum]
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [SPSCircuit.gatePoly]
                have hprod : (∏ j : Fin 0, linPoly (C.forms i j)) = 1 := rfl
                rw [hprod, mul_one]
              have hsum_ne : (∑ i : Fin k, C.coeff i) ≠ 0 := by
                intro h0
                apply hCnz
                rw [hconst, h0, map_zero]
              have hd0 := hdvd t₀
              rw [hconst] at hd0
              have hunit : IsUnit (MvPolynomial.C (∑ i : Fin k, C.coeff i) :
                  MvPolynomial (Fin n) 𝔽) := by
                refine ⟨⟨MvPolynomial.C _, MvPolynomial.C (∑ i : Fin k, C.coeff i)⁻¹, ?_, ?_⟩, rfl⟩
                · rw [← map_mul, mul_inv_cancel₀ hsum_ne, map_one]
                · rw [← map_mul, inv_mul_cancel₀ hsum_ne, map_one]
              exact (prime_linPoly (hindep.ne_zero t₀)).not_isUnit (isUnit_of_dvd_unit hd0 hunit)
            | succ d' =>
              classical
              have hdpos : 0 < d' + 1 := Nat.succ_pos d'
              have hkpos : 0 < k := by omega
              have hgates : ∀ i : Fin k, C.gatePoly i ≠ 0 :=
                fun i => C.gatePoly_ne_zero_of_minimal hge2 hmin i
              -- Split `Fin q` into `S1` (proper zero subcircuit mod `L t`) and `S2` (minimal mod `L t`).
              let isNonMin : Fin q → Prop := fun t =>
                ∃ U : Finset (Fin k), U.Nonempty ∧ U ≠ Finset.univ ∧
                  linPoly (L t) ∣ ∑ i ∈ U, C.gatePoly i
              let S1 : Finset (Fin q) := Finset.univ.filter (fun t => isNonMin t)
              let S2 : Finset (Fin q) := Finset.univ.filter (fun t => ¬ isNonMin t)
              have hq_split : q = S1.card + S2.card := by
                have hdisj : Disjoint S1 S2 := by
                  rw [Finset.disjoint_left]
                  intro t h1 h2
                  exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
                have hunion : S1 ∪ S2 = Finset.univ := by
                  ext t
                  simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                    iff_true]
                  exact em (isNonMin t)
                rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
                  Fintype.card_fin]
              -- Bound `S1.card ≤ 2 ^ k * ds07DivisorBound (k - 1) (d' + 1)`.
              let properSubsets : Finset (Finset (Fin k)) :=
                Finset.univ.powerset.filter (fun T => 2 ≤ T.card ∧ T ≠ Finset.univ)
              have hexQ : ∀ T : { T // T ∈ properSubsets },
                  ∃ (dT : ℕ) (_ : dT ≤ d' + 1) (QT : SPSCircuit 𝔽 n T.1.card dT),
                    QT.IsSimple ∧ QT.IsMinimal ∧ QT.toMvPoly ≠ 0 ∧
                    (∀ v : Fin n → 𝔽, v ≠ 0 →
                      linPoly v ∣ ∑ i ∈ T.1, C.gatePoly i →
                      (∃ a ∈ T.1, ¬ (linPoly v ∣ C.gatePoly a)) →
                      linPoly v ∣ QT.toMvPoly ∧ 2 ≤ T.1.card) := by
                intro T
                have hmem := Finset.mem_filter.1 T.2
                exact sps_restrict_proper_subcircuit C hmin T.1
                  (Finset.card_pos.1 (by omega)) hmem.2.2
              choose dT hdT QT hQTsimp hQTmin hQTnz hQTdvd using hexQ
              have hS1_cover : ∀ t ∈ S1, ∃ T : { T // T ∈ properSubsets },
                  linPoly (L t) ∣ (QT T).toMvPoly := by
                intro t ht
                rcases (Finset.mem_filter.1 ht).2 with ⟨U, hUne, hUprop, hUdvd⟩
                have hLt_nz : L t ≠ 0 := hindep.ne_zero t
                have hnot_all : ∃ a : Fin k, ¬ (linPoly (L t) ∣ C.gatePoly a) := by
                  by_contra hall
                  push Not at hall
                  exact hsimp (L t) hLt_nz hall
                rcases hnot_all with ⟨a, ha_not⟩
                let T : Finset (Fin k) := if a ∈ U then U else Finset.univ \ U
                have haT : a ∈ T := by
                  by_cases haU : a ∈ U
                  · simp [T, haU]
                  · simp [T, haU]
                have hTdvd : linPoly (L t) ∣ ∑ i ∈ T, C.gatePoly i := by
                  by_cases haU : a ∈ U
                  · simpa [T, haU] using hUdvd
                  · simp only [T, haU, ↓reduceIte]
                    have hsum_eq : ∑ i ∈ Finset.univ \ U, C.gatePoly i =
                        C.toMvPoly - ∑ i ∈ U, C.gatePoly i := by
                      have hadd := Finset.sum_sdiff (Finset.subset_univ U) (f := C.gatePoly)
                      rw [← SPSCircuit.toMvPoly] at hadd
                      exact eq_sub_of_add_eq hadd
                    rw [hsum_eq]
                    exact dvd_sub (hdvd t) hUdvd
                have hTprop : T ≠ Finset.univ := by
                  by_cases haU : a ∈ U
                  · simpa [T, haU] using hUprop
                  · simp only [T, haU, ↓reduceIte]
                    rcases hUne with ⟨u, huU⟩
                    intro heq
                    have huIn : u ∈ Finset.univ \ U := by rw [heq]; exact Finset.mem_univ u
                    exact (Finset.mem_sdiff.1 huIn).2 huU
                have hTcard2 : 2 ≤ T.card := by
                  by_contra hlt2
                  have hpos : 0 < T.card := Finset.card_pos.2 ⟨a, haT⟩
                  have h1 : T.card = 1 := by omega
                  rcases Finset.card_eq_one.1 h1 with ⟨b, hTb⟩
                  rw [hTb] at haT hTdvd
                  have hab : a = b := Finset.mem_singleton.1 haT
                  subst hab
                  rw [Finset.sum_singleton] at hTdvd
                  exact ha_not hTdvd
                have hTmem : T ∈ properSubsets :=
                  Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hTcard2, hTprop⟩
                exact ⟨⟨T, hTmem⟩, (hQTdvd ⟨T, hTmem⟩ (L t) hLt_nz hTdvd ⟨a, haT, ha_not⟩).1⟩
              have hS1_le : S1.card ≤ 2 ^ k * ds07DivisorBound (k - 1) (d' + 1) := by
                have hsub : S1 ⊆ properSubsets.attach.biUnion (fun T =>
                    Finset.univ.filter (fun t : Fin q => linPoly (L t) ∣ (QT T).toMvPoly)) := by
                  intro t ht
                  rcases hS1_cover t ht with ⟨T, hT⟩
                  exact Finset.mem_biUnion.2 ⟨T, Finset.mem_attach _ T,
                    Finset.mem_filter.2 ⟨Finset.mem_univ t, hT⟩⟩
                have hT_card : ∀ T : { T // T ∈ properSubsets },
                    (Finset.univ.filter (fun t : Fin q => linPoly (L t) ∣ (QT T).toMvPoly)).card ≤
                      ds07DivisorBound (k - 1) (d' + 1) := by
                  intro T
                  let F := Finset.univ.filter (fun t : Fin q => linPoly (L t) ∣ (QT T).toMvPoly)
                  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
                  let LF : Fin F.card → (Fin n → 𝔽) := fun u => L (eF u).1
                  have hLF_indep : LinearIndependent 𝔽 LF :=
                    hindep.comp (fun u => (eF u).1) (fun a b h => eF.injective (Subtype.ext h))
                  have hLF_dvd : ∀ u : Fin F.card, linPoly (LF u) ∣ (QT T).toMvPoly :=
                    fun u => (Finset.mem_filter.1 (eF u).2).2
                  have hmem := Finset.mem_filter.1 T.2
                  have hlt : T.1.card < k := by
                    have hle : T.1.card ≤ k := by simpa using Finset.card_le_univ T.1
                    by_contra hge
                    have heq : T.1.card = k := by omega
                    exact hmem.2.2 (Finset.eq_univ_of_card T.1 (by simpa using heq))
                  have hb1 := (ih T.1.card hlt).2 (QT T) hmem.2.1 (hQTsimp T) (hQTmin T)
                    (hQTnz T) LF hLF_indep hLF_dvd
                  have hb2 := (ds07Bounds_mono_d T.1.card (hdT T)).2
                  have hb3 := ds07DivisorBound_mono_k (by omega : T.1.card ≤ k - 1) (d' + 1)
                  exact le_trans hb1 (le_trans hb2 hb3)
                calc S1.card
                    ≤ (properSubsets.attach.biUnion (fun T =>
                        Finset.univ.filter (fun t : Fin q => linPoly (L t) ∣ (QT T).toMvPoly))).card :=
                      Finset.card_le_card hsub
                  _ ≤ ∑ T ∈ properSubsets.attach,
                        (Finset.univ.filter (fun t : Fin q => linPoly (L t) ∣ (QT T).toMvPoly)).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ _T ∈ properSubsets.attach, ds07DivisorBound (k - 1) (d' + 1) :=
                      Finset.sum_le_sum (fun T _ => hT_card T)
                  _ = properSubsets.card * ds07DivisorBound (k - 1) (d' + 1) := by
                      simp [Finset.sum_const]
                  _ ≤ 2 ^ k * ds07DivisorBound (k - 1) (d' + 1) := by
                      have hps : properSubsets.card ≤ 2 ^ k := by
                        calc properSubsets.card
                            ≤ (Finset.univ : Finset (Fin k)).powerset.card :=
                              Finset.card_le_card (Finset.filter_subset _ _)
                          _ = 2 ^ k := by simp
                      exact Nat.mul_le_mul_right _ hps
              -- Analyze `S2`: for each `t ∈ S2`, factor `C mod L t` into common factors `c_t` and
              -- simple minimal zero quotient `Q̃_t`.
              have hS2_factor : ∀ t ∈ S2,
                  ∃ (c : ℕ) (_ : c ≤ d' + 1),
                    (∃ ι : Fin k → Fin c ↪ Fin (d' + 1),
                      ∀ (u : Fin c) (i : Fin k), ∃ α β : 𝔽,
                        α ≠ 0 ∧ C.forms i (ι i u) - α • C.forms ⟨0, hkpos⟩ (ι ⟨0, hkpos⟩ u) =
                          β • L t) ∧
                    (∃ W : Submodule 𝔽 (Fin n → 𝔽),
                      Module.finrank 𝔽 W ≤ ds07RankBound k (d' + 1) + 1 ∧
                      ∀ i : Fin k, ∃ S : Finset (Fin (d' + 1)),
                        d' + 1 - c ≤ S.card ∧ ∀ j ∈ S, C.forms i j ∈ W) := by
                intro t ht
                have hnotMin : ¬ isNonMin t := (Finset.mem_filter.1 ht).2
                have hLt_nz : L t ≠ 0 := hindep.ne_zero t
                have hex_p : ∃ p₀ : Fin n, L t p₀ ≠ 0 := by
                  by_contra hall
                  push Not at hall
                  exact hLt_nz (funext hall)
                rcases hex_p with ⟨p₀, hp₀⟩
                cases n with
                | zero => exact Fin.elim0 p₀
                | succ m' =>
                  let Cm := C.elimMod (L t) p₀
                  have hCm_zero : Cm.IsZero := by
                    rw [SPSCircuit.IsZero, SPSCircuit.elimMod_toMvPoly]
                    exact (linPoly_dvd_iff_elimHom_eq_zero hp₀ _).1 (hdvd t)
                  have hCm_min : Cm.IsMinimal := by
                    intro U hUne hUprop hU0
                    apply hnotMin
                    refine ⟨U, hUne, hUprop, ?_⟩
                    rw [linPoly_dvd_iff_elimHom_eq_zero hp₀, map_sum]
                    have hrew : ∑ i ∈ U, elimHom (L t) p₀ (C.gatePoly i) =
                        ∑ i ∈ U, Cm.gatePoly i := by
                      refine Finset.sum_congr rfl ?_
                      intro i _
                      exact (C.elimMod_gatePoly (L t) p₀ i).symm
                    rw [hrew]
                    exact hU0
                  have hCm_gates : ∀ i : Fin k, Cm.gatePoly i ≠ 0 :=
                    fun i => Cm.gatePoly_ne_zero_of_minimal hge2 hCm_min i
                  obtain ⟨c, hc, G, Ctilde, ι, κ, hCtSimp, hGnz, hGeq, _, hι, hκ⟩ :=
                    factorOutCommonLinearFactors hkpos Cm hCm_gates
                  let D : MvPolynomial (Fin m') 𝔽 := ∏ u : Fin c, linPoly (G u)
                  have hDnz : D ≠ 0 := Finset.prod_ne_zero_iff.2
                    (fun u _ => (linPoly_eq_zero_iff (G u)).not.2 (hGnz u))
                  have hCtZero : Ctilde.IsZero := by
                    have hmul : D * Ctilde.toMvPoly = 0 := by
                      rw [SPSCircuit.toMvPoly, Finset.mul_sum]
                      have heq : ∑ i : Fin k, D * Ctilde.gatePoly i = Cm.toMvPoly := by
                        rw [SPSCircuit.toMvPoly]
                        refine Finset.sum_congr rfl ?_
                        intro i _
                        exact (hGeq i).symm
                      rw [heq]
                      exact hCm_zero
                    exact (mul_eq_zero.1 hmul).resolve_left hDnz
                  have hCtMin : Ctilde.IsMinimal := by
                    intro U hUne hUprop hU0
                    apply hCm_min U hUne hUprop
                    have heq : ∑ i ∈ U, Cm.gatePoly i = D * ∑ i ∈ U, Ctilde.gatePoly i := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl ?_
                      intro i _
                      exact hGeq i
                    rw [heq, hU0, mul_zero]
                  have hCtRank : Ctilde.rank ≤ ds07RankBound k (d' + 1) :=
                    le_trans (hRank Ctilde hCtZero hCtSimp hCtMin)
                      (ds07Bounds_mono_d k (Nat.sub_le (d' + 1) c)).1
                  refine ⟨c, hc, ⟨ι, ?_⟩, ?_⟩
                  · intro u i
                    rcases hι ⟨0, hkpos⟩ u with ⟨α0, hα0, h0eq⟩
                    rcases hι i u with ⟨αi, hαi, hieq⟩
                    have helim0 : elimForm (L t) p₀ (C.forms ⟨0, hkpos⟩ (ι ⟨0, hkpos⟩ u)) =
                        α0 • G u := h0eq
                    have helimi : elimForm (L t) p₀ (C.forms i (ι i u)) = αi • G u := hieq
                    have hzero_elim : elimForm (L t) p₀
                        (C.forms i (ι i u) - (αi * α0⁻¹) • C.forms ⟨0, hkpos⟩ (ι ⟨0, hkpos⟩ u)) = 0 := by
                      change elimFormLM (L t) p₀ _ = 0
                      rw [map_sub, map_smul]
                      change elimForm (L t) p₀ (C.forms i (ι i u)) -
                        (αi * α0⁻¹) • elimForm (L t) p₀ (C.forms ⟨0, hkpos⟩ (ι ⟨0, hkpos⟩ u)) = 0
                      rw [helimi, helim0, smul_smul, mul_assoc, inv_mul_cancel₀ hα0, mul_one, sub_self]
                    rcases (elimForm_eq_zero_iff hp₀ _).1 hzero_elim with ⟨β, hβ⟩
                    exact ⟨αi * α0⁻¹, β, mul_ne_zero hαi (inv_ne_zero hα0), hβ⟩
                  · let W : Submodule 𝔽 (Fin (m' + 1) → 𝔽) :=
                      Ctilde.spanSubspace.comap (elimFormLM (L t) p₀)
                    refine ⟨W, le_trans (finrank_comap_elimFormLM_le hp₀ Ctilde.spanSubspace)
                      (Nat.add_le_add_right hCtRank 1), ?_⟩
                    intro i
                    refine ⟨Finset.univ.map (κ i), by simp, ?_⟩
                    intro j hj
                    rcases Finset.mem_map.1 hj with ⟨r, _, rfl⟩
                    change Cm.forms i (κ i r) ∈ Ctilde.spanSubspace
                    rw [← hκ i r]
                    exact Submodule.subset_span ⟨i, r, rfl⟩
              by_cases hlow : ∃ t ∈ S2, ∃ c : ℕ, 2 * c < d' + 1 ∧
                  ∃ W : Submodule 𝔽 (Fin n → 𝔽),
                    Module.finrank 𝔽 W ≤ ds07RankBound k (d' + 1) + 1 ∧
                    ∀ i : Fin k, ∃ S : Finset (Fin (d' + 1)),
                      d' + 1 - c ≤ S.card ∧ ∀ j ∈ S, C.forms i j ∈ W
              · -- Case B: Low-GCD degree-halving via function-field restriction!
                rcases hlow with ⟨_, _, c, h2c_lt, W, hWdim, hWcover⟩
                obtain ⟨d'', hd''_le, q', hq_le, Cred, L', hCredS, hCredM, hCredNz, hL'ind, hL'dvd⟩ :=
                  sps_low_gcd_function_field_step hge2 C hsimp hmin hCnz W hWcover L hindep hdvd
                have hd''_le_c : d'' ≤ c := by omega
                have h2d''_lt : 2 * d'' < d' + 1 := by omega
                have hd''_lt : d'' < d' + 1 := by omega
                have hq'_le : q' ≤ ds07DivisorBound k d'' :=
                  ihd d'' hd''_lt Cred hCredS hCredM hCredNz L' hL'ind hL'dvd
                calc q ≤ q' + Module.finrank 𝔽 W := hq_le
                  _ ≤ ds07DivisorBound k d'' + (ds07RankBound k (d' + 1) + 1) :=
                      Nat.add_le_add hq'_le hWdim
                  _ = (ds07RankBound k (d' + 1) + 1) + ds07DivisorBound k d'' := add_comm _ _
                  _ ≤ ds07DivisorBound k (d' + 1) := ds07DivisorBound_halving hk3 hdpos h2d''_lt
              · -- Case A: Every `t ∈ S2` has `d' + 1 ≤ 2 * c_t` ⇒ `2`-LDC bound on `S2`!
                let eS2 : Fin S2.card ≃ S2 := (Fintype.equivFinOfCardEq (Fintype.card_coe S2)).symm
                let LS2 : Fin S2.card → (Fin n → 𝔽) := fun s => L (eS2 s).1
                have hLS2_indep : LinearIndependent 𝔽 LS2 :=
                  hindep.comp (fun s => (eS2 s).1) (fun a b h => eS2.injective (Subtype.ext h))
                have hmatch_data : ∀ s : Fin S2.card,
                    ∃ (c : ℕ) (ι : Fin k → Fin c ↪ Fin (d' + 1)),
                      d' + 1 ≤ 2 * c ∧
                      ∀ (u : Fin c) (i : Fin k), ∃ α β : 𝔽, α ≠ 0 ∧
                        C.forms i (ι i u) - α • C.forms ⟨0, hkpos⟩ (ι ⟨0, hkpos⟩ u) =
                          β • LS2 s := by
                  intro s
                  rcases hS2_factor (eS2 s).1 (eS2 s).2 with ⟨c, _, ⟨ι, hrel⟩, ⟨W, hWdim, hWcov⟩⟩
                  have hge : d' + 1 ≤ 2 * c := by
                    by_contra hlt
                    exact hlow ⟨(eS2 s).1, (eS2 s).2, c, by omega, W, hWdim, hWcov⟩
                  exact ⟨c, ι, hge, hrel⟩
                have hS2_le : S2.card ≤ 2 * k * (Nat.log 2 (k * (d' + 1)) + 1) :=
                  sps_high_gcd_2ldc_bound hkpos hdpos C hsimp hgates LS2 hLS2_indep hmatch_data
                rw [ds07DivisorBound_eq_of_ge_three hk3 hdpos]
                omega
        exact ⟨fun C _ hzero hsimp hmin => hRank C hzero hsimp hmin,
               fun C _ hsimp hmin hnz L hindep hdvd => hDiv _ C hsimp hmin hnz L hindep hdvd⟩

/-- **Dvir–Shpilka (2007) Theorem 1.2 / 4.1 — General-`k` Depth-3 `ΣΠΣ(k, d)` Rank Bound
(`ds07_sps_k_rank_bound`):**
Over **any** field `𝔽` (finite or infinite, arbitrary characteristic) and every `k ≥ 2`, every
simple, minimal, identically-zero `ΣΠΣ(k, d)` circuit `C` satisfies
`C.rank ≤ ds07RankBound k d`. -/
theorem ds07_sps_k_rank_bound {𝔽 : Type*} [Field 𝔽] {n k d : ℕ}
    (hk : 2 ≤ k) (C : SPSCircuit 𝔽 n k d)
    (hzero : C.IsZero) (hsimp : C.IsSimple) (hmin : C.IsMinimal) :
    C.rank ≤ ds07RankBound k d :=
  (ds07_sps_rank_and_divisor_bounds k).1 C hk hzero hsimp hmin

/-- **General-`k` Linear-Divisor Bound (`ds07_sps_k_linear_divisors_bound`):**
Over **any** field `𝔽` and every `k ≥ 2`, a simple, minimal, nonzero `ΣΠΣ(k, d)` circuit admits at
most `ds07DivisorBound k d` linearly independent homogeneous linear divisors. -/
theorem ds07_sps_k_linear_divisors_bound {𝔽 : Type*} [Field 𝔽] {n k d q : ℕ}
    (hk : 2 ≤ k) (C : SPSCircuit 𝔽 n k d)
    (hsimp : C.IsSimple) (hmin : C.IsMinimal) (hCnz : C.toMvPoly ≠ 0)
    (L : Fin q → (Fin n → 𝔽)) (hindep : LinearIndependent 𝔽 L)
    (hdvd : ∀ t : Fin q, linPoly (L t) ∣ C.toMvPoly) :
    q ≤ ds07DivisorBound k d :=
  (ds07_sps_rank_and_divisor_bounds k).2 C hk hsimp hmin hCnz L hindep hdvd

end PNP.DS07Depth3RankBoundCore
