/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PNP.Schutz61HankelMinimalRepCore
import PNP.Schutz61WeightedAutomataCore

/-!
# Analytic Combinatorics: `C`-Finite / Unary `WFA`, Algebraic, and `D`-Finite Complexity

This module develops the univariate generating-function hierarchy linking Schützenberger weighted
finite automata over a unary alphabet (`C`-finite sequences and rational formal power series) to
algebraic generating functions, holonomic / `D`-finite ODEs, `P`-recursive sequences, unary
`O(√n)` baby-step giant-step evaluation, and the binary-input complexity wall:

1. **`C`-Finite Sequences, Rational Power Series, & Unary `WFA` Equivalence (`Section 1`):**
   - Defines `IsCFiniteSeq`, `IsEventuallyCFiniteSeq`, and `IsRationalPowerSeries`, proving
     their exact equivalence (`isCFiniteSeq_iff_rationalPowerSeries`).
   - Connects directly to `PNP.Schutz61WeightedAutomataCore.WFA`: every unary `WFA Unit K d`
     realizes a `C`-finite sequence via Cayley–Hamilton (`Matrix.aeval_self_charpoly`), and every
     `C`-finite sequence is realized by an explicit companion-matrix unary `WFA`
     (`isCFiniteSeq_iff_exists_unaryWFA`, `unaryWFA_powerSeries_rational`).
2. **Algebraic ⊊ `D`-Finite ↔ `P`-Recursive Hierarchy (`Section 2`):**
   - Defines `IsAlgebraicPowerSeries`, `IsDFinitePowerSeries`, and `IsPRecursiveSeq`.
   - Proves the Abel–Tannery / Comtet / Bostan–Chyzak–Salvy–Lecerf–Schost theorem
     (`algebraic_implies_dfinite`, *ISSAC '07*, `doi:10.1145/1277548.1277553`,
     `arXiv:cs/0703121`) over every characteristic-`0` field via minimal annihilating polynomials,
     Bézout elimination in `RatFunc K[Y]`, pseudo-division, and `(K[X])^m` linear dependence.
   - Proves the exact equivalence `dfinite_iff_precursive` between `D`-finite formal power series
     and `P`-recursive coefficient sequences over `[Field K] [CharZero K]`.
   - Proves `factorial_isPRecursive_not_cfinite`, establishing `IsCFiniteSeq ⊊ IsPRecursiveSeq`
     and `IsRationalPowerSeries ⊊ IsDFinitePowerSeries`.
3. **Catalan Generating Function & Flajolet–Sedgewick Growth Bounds (`Section 3`):**
   - Proves that Mathlib's `PowerSeries.catalanSeries` lifted to `ℚ` satisfies `X * C^2 - C + 1 = 0`
     (`catalanPowerSeries_isAlgebraic`), the first-order inhomogeneous ODE
     `X * (1 - 4 * X) * C' + (1 - 2 * X) * C = 1`, the homogeneous `D`-finite ODE
     (`catalanPowerSeries_isDFinite`), the exact `P`-recurrence
     `(n + 2) * C_{n+1} = (4n + 2) * C_n` (`catalan_precursive_exact`), and the exponential
     asymptotic bounds `4^n / (n + 1)^2 ≤ C_n ≤ 4^n` (*Analytic Combinatorics*, Flajolet–Sedgewick
     2009, `doi:10.1017/CBO9780511801655`).
4. **Unary `O(√n)` Baby-Step Giant-Step Evaluation vs. Binary-Input Wall (`Section 4`):**
   - Formalizes polynomial-matrix recurrences `PolyMatrixRecurrence`, baby-step giant-step chunking
     `bsgsRecProd` (`bsgsRecProd_eq_recMatrixProd`), and the `[unary complexity bound]`
     `O(√N)` scalar-evaluation count (`bgs_unary_sqrt_ops_bound`, Bostan–Gaudry–Schost *SIAM J.
     Comput.* 2007, `doi:10.1137/S0097539704443793`).
   - Enforces the binary-input wall (`bgs_unary_sqrt_is_exp_in_binary_length` and Shamir's '79
     factoring reduction `shamir79_factorial_mod_splits_semiprime`, `doi:10.1016/0020-0190(79)90087-5`):
     `O(√N)` is `2^{Ω(log N)}` in binary input length, and a `poly(log N)` algorithm for `N! mod M`
     would split arbitrary semiprimes via binary search.
   - Packages choice-free `decide`-verified witnesses (`witness_analytic_dfinite_decide`) for
     Fibonacci `C`-finite WFA, Catalan and Motzkin `P`-recurrences, BSGS matrix chunking, and
     Shamir's `11! mod 143` semiprime splitting.
-/

namespace PNP.AnalyticDFiniteAndAlgebraicSeriesCore

open scoped BigOperators Matrix Polynomial PowerSeries
open Polynomial PowerSeries
open PNP.Schutz61WeightedAutomataCore

/-! ## Section 1: `C`-Finite Sequences, Rational Power Series, and Unary `WFA` -/

/-- A sequence `a : ℕ → K` is `C`-finite of order `d` if it satisfies a homogeneous constant-
coefficient linear recurrence `a (n + d) = ∑ i < d, c i * a (n + i)` for all `n : ℕ`. -/
def IsCFiniteSeq {K : Type*} [CommRing K] (a : ℕ → K) : Prop :=
  ∃ (d : ℕ) (c : Fin d → K), ∀ n : ℕ, a (n + d) = ∑ i : Fin d, c i * a (n + i.val)

/-- A sequence `a : ℕ → K` is eventually `C`-finite if it satisfies a constant-coefficient linear
recurrence from some index `n₀` onward. -/
def IsEventuallyCFiniteSeq {K : Type*} [CommRing K] (a : ℕ → K) : Prop :=
  ∃ (d n₀ : ℕ) (c : Fin d → K), ∀ n : ℕ, n₀ ≤ n →
    a (n + d) = ∑ i : Fin d, c i * a (n + i.val)

/-- A formal power series `f : PowerSeries K` is rational if there exist polynomials `P, Q : K[X]`
with `Q.coeff 0 ≠ 0` such that `(Q : PowerSeries K) * f = (P : PowerSeries K)`. -/
def IsRationalPowerSeries {K : Type*} [CommRing K] (f : PowerSeries K) : Prop :=
  ∃ P Q : K[X], Q.coeff 0 ≠ 0 ∧ (Q : PowerSeries K) * f = (P : PowerSeries K)

/-- Shifting an eventual `C`-finite recurrence starting at `n₀` yields a global `C`-finite
recurrence of order `n₀ + d`. -/
theorem isEventuallyCFiniteSeq_iff_isCFiniteSeq {K : Type*} [CommRing K] (a : ℕ → K) :
    IsEventuallyCFiniteSeq a ↔ IsCFiniteSeq a := by
  constructor
  · rintro ⟨d, n₀, c, hc⟩
    refine ⟨n₀ + d, fun j => if h : j.val < n₀ then 0 else c ⟨j.val - n₀, by
        have := j.isLt; omega⟩, fun n => ?_⟩
    have hrec := hc (n + n₀) (Nat.le_add_left n₀ n)
    rw [show n + (n₀ + d) = n + n₀ + d by omega, hrec]
    let e : Fin n₀ ⊕ Fin d ≃ Fin (n₀ + d) := finSumFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hleft : (∑ x : Fin n₀,
        (if h : (e (Sum.inl x)).val < n₀ then (0 : K) else c ⟨(e (Sum.inl x)).val - n₀, by
            have := (e (Sum.inl x)).isLt; omega⟩) *
          a (n + (e (Sum.inl x)).val)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hlt : (e (Sum.inl x)).val < n₀ := by simp [e, x.isLt]
      simp [hlt]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge : ¬ ((e (Sum.inr i)).val < n₀) := by simp [e]
    have hval : (e (Sum.inr i)).val = n₀ + i.val := by simp [e]
    simp only [hge, ↓reduceDIte]
    have hidx_val : (e (Sum.inr i)).val - n₀ = i.val := by rw [hval, Nat.add_sub_cancel_left]
    congr 1
    · congr 1
      ext
      exact hidx_val.symm
    · rw [hval, Nat.add_assoc]
  · rintro ⟨d, c, hc⟩
    exact ⟨d, 0, c, fun n _ => hc n⟩

private theorem coeff_coe_poly_mul {K : Type*} [CommRing K] (Q : K[X]) (f : PowerSeries K)
    (n : ℕ) :
    PowerSeries.coeff n ((Q : PowerSeries K) * f) =
      ∑ k ∈ Finset.range (n + 1), Q.coeff k * PowerSeries.coeff (n - k) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (Q : PowerSeries K) * PowerSeries.coeff j f) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_coe]

/-- Every `C`-finite sequence generates a rational formal power series `P / Q` with `Q.coeff 0 ≠ 0`. -/
theorem isCFiniteSeq_implies_rationalPowerSeries {K : Type*} [CommRing K] [Nontrivial K]
    {a : ℕ → K} (ha : IsCFiniteSeq a) :
    IsRationalPowerSeries (PowerSeries.mk a) := by
  obtain ⟨d, c, hc⟩ := ha
  let Q : K[X] := 1 - ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (d - i.val)
  have hQ0 : Q.coeff 0 = 1 := by
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    have hsum0 : (∑ i : Fin d, if 0 = d - i.val then c i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : 0 ≠ d - i.val := by have := i.isLt; omega
      simp [hne]
    rw [hsum0, sub_zero]
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      (if k = 0 then 1 else 0) -
        ∑ i : Fin d, if k = d - i.val then c i else 0 := by
    intro k
    simp [Q, Polynomial.coeff_sub, Polynomial.coeff_one]
  let f : PowerSeries K := PowerSeries.mk a
  let P : K[X] := PowerSeries.trunc d ((Q : PowerSeries K) * f)
  refine ⟨P, Q, by rw [hQ0]; exact one_ne_zero, ?_⟩
  ext n
  by_cases hn : n < d
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [f, hn]
  · have hnd : d ≤ n := Nat.le_of_not_lt hn
    have hP0 : PowerSeries.coeff n (P : PowerSeries K) = 0 := by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp [hn]
    rw [hP0, coeff_coe_poly_mul]
    have heq_sum :
        (∑ k ∈ Finset.range (n + 1), Q.coeff k * PowerSeries.coeff (n - k) f) =
          a n - ∑ i : Fin d, c i * a (n - (d - i.val)) := by
      have hsplit : ∀ k ∈ Finset.range (n + 1),
          Q.coeff k * PowerSeries.coeff (n - k) f =
            ((if k = 0 then (1 : K) else 0) * a (n - k)) -
              ∑ i : Fin d, (if k = d - i.val then c i * a (n - k) else 0) := by
        intro k _
        rw [hQ_coeff k, sub_mul, Finset.sum_mul]
        congr 1
        · simp [f, PowerSeries.coeff_mk]
        · refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp [f, PowerSeries.coeff_mk]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_comm]
      congr 1
      · have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd h0 h
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hmem : d - i.val ∈ Finset.range (n + 1) := by
          rw [Finset.mem_range]; have := i.isLt; omega
        rw [Finset.sum_eq_single (d - i.val)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd hmem h
    rw [heq_sum]
    have hsub := hc (n - d)
    have hn_eq : n - d + d = n := Nat.sub_add_cancel hnd
    have hterm : ∀ i : Fin d, n - (d - i.val) = n - d + i.val := fun i => by
      have := i.isLt; omega
    simp_rw [hterm]
    nth_rw 1 [← hn_eq]
    rw [hsub, sub_self]

/-- Every rational formal power series over a field `K` has a `C`-finite coefficient sequence. -/
theorem rationalPowerSeries_implies_isCFiniteSeq {K : Type*} [Field K] {f : PowerSeries K}
    (hf : IsRationalPowerSeries f) :
    IsCFiniteSeq (fun n => PowerSeries.coeff n f) := by
  obtain ⟨P, Q, hQ0, hPQ⟩ := hf
  rw [← isEventuallyCFiniteSeq_iff_isCFiniteSeq]
  let d := Q.natDegree
  let n₀ := P.natDegree + 1
  refine ⟨d, n₀, fun i => -(Q.coeff (d - i.val) / Q.coeff 0), fun n hn => ?_⟩
  have hcoeff := congrArg (PowerSeries.coeff (n + d)) hPQ
  have hP0 : PowerSeries.coeff (n + d) (P : PowerSeries K) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [n₀] at hn; omega)
  rw [hP0, coeff_coe_poly_mul] at hcoeff
  have h0_mem : 0 ∈ Finset.range (n + d + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hsplit : (∑ k ∈ Finset.range (n + d + 1),
      Q.coeff k * PowerSeries.coeff (n + d - k) f) =
      Q.coeff 0 * PowerSeries.coeff (n + d) f +
        ∑ k ∈ (Finset.range (n + d + 1)).erase 0, Q.coeff k * PowerSeries.coeff (n + d - k) f := by
    rw [← Finset.add_sum_erase _ _ h0_mem, Nat.sub_zero]
  rw [hsplit] at hcoeff
  have htail : (∑ k ∈ (Finset.range (n + d + 1)).erase 0,
      Q.coeff k * PowerSeries.coeff (n + d - k) f) =
      ∑ i : Fin d, Q.coeff (d - i.val) * PowerSeries.coeff (n + i.val) f := by
    rw [← Finset.sum_subset (s₁ := (Finset.range d).image (fun j => d - j))
      (fun x hx => ?_) (fun x hx hnot => ?_)]
    · rw [Finset.sum_image]
      · have hfin : (∑ j ∈ Finset.range d,
            Q.coeff (d - j) * PowerSeries.coeff (n + d - (d - j)) f) =
            ∑ i : Fin d, Q.coeff (d - i.val) * PowerSeries.coeff (n + i.val) f := by
          rw [← Fin.sum_univ_eq_sum_range (fun j =>
            Q.coeff (d - j) * PowerSeries.coeff (n + d - (d - j)) f) d]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hlt : i.val < d := i.isLt
          rw [show n + d - (d - i.val) = n + i.val by omega]
        exact hfin
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only [d] at ha hb hab
        omega
    · simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_erase, Finset.mem_range] at hx
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hnot
      have hgt : d < x := by
        by_contra hle
        exact hnot (d - x) (by omega) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [htail] at hcoeff
  have hsolve : Q.coeff 0 * PowerSeries.coeff (n + d) f =
      -(∑ i : Fin d, Q.coeff (d - i.val) * PowerSeries.coeff (n + i.val) f) :=
    eq_neg_of_add_eq_zero_left hcoeff
  calc PowerSeries.coeff (n + d) f
      = (Q.coeff 0)⁻¹ * (Q.coeff 0 * PowerSeries.coeff (n + d) f) := by
          rw [← mul_assoc, inv_mul_cancel₀ hQ0, one_mul]
    _ = (Q.coeff 0)⁻¹ * (-(∑ i : Fin d, Q.coeff (d - i.val) * PowerSeries.coeff (n + i.val) f)) :=
          by rw [hsolve]
    _ = ∑ i : Fin d, -(Q.coeff (d - i.val) / Q.coeff 0) * PowerSeries.coeff (n + i.val) f := by
          rw [← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hQ0]

/-- Exact equivalence between `C`-finite sequences and rational formal power series over a field. -/
theorem isCFiniteSeq_iff_rationalPowerSeries {K : Type*} [Field K] (a : ℕ → K) :
    IsCFiniteSeq a ↔ IsRationalPowerSeries (PowerSeries.mk a) :=
  ⟨isCFiniteSeq_implies_rationalPowerSeries, fun h => by
    have h1 := rationalPowerSeries_implies_isCFiniteSeq h
    simpa [PowerSeries.coeff_mk] using h1⟩

/-- The coefficient sequence realized by a unary `WFA Unit K d` on lengths `n = 0, 1, 2, ...`. -/
def unaryWFASeq {K : Type*} [Semiring K] {d : ℕ} (A : WFA Unit K d) (n : ℕ) : K :=
  wfaSeries A (List.replicate n ())

private theorem unaryWFA_transWord_eq_pow {K : Type*} [Semiring K] {d : ℕ}
    (A : WFA Unit K d) :
    ∀ n : ℕ, A.transWord (List.replicate n ()) = (A.trans ()) ^ n
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, WFA.transWord_cons, unaryWFA_transWord_eq_pow A n, pow_succ']

/-- Explicit evaluation of `unaryWFASeq A n` as a bilinear matrix-power form `α * M^n * β`. -/
theorem unaryWFASeq_eq_vecMul_pow {K : Type*} [Semiring K] {d : ℕ}
    (A : WFA Unit K d) (n : ℕ) :
    unaryWFASeq A n = dotProduct (A.init ᵥ* (A.trans ()) ^ n) A.final := by
  dsimp only [unaryWFASeq, wfaSeries, WFA.stateVec]
  rw [unaryWFA_transWord_eq_pow]

/-- Every `d`-state unary `WFA` realizes a `C`-finite sequence of order `d` via Cayley–Hamilton. -/
theorem unaryWFA_isCFiniteSeq {K : Type*} [CommRing K] [Nontrivial K] {d : ℕ}
    (A : WFA Unit K d) :
    IsCFiniteSeq (unaryWFASeq A) := by
  let M : Matrix (Fin d) (Fin d) K := A.trans ()
  have hdeg : M.charpoly.natDegree = d := by
    have h := Matrix.charpoly_natDegree_eq_dim M
    simp only [Fintype.card_fin] at h
    exact h
  have hlead : M.charpoly.coeff d = 1 := by
    have hmon := M.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hmon
  have hch := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_smul] at hch
  have hpow_d : M ^ d = - ∑ i ∈ Finset.range d, M.charpoly.coeff i • M ^ i :=
    eq_neg_of_add_eq_zero_right hch
  refine ⟨d, fun i => -M.charpoly.coeff i.val, fun n => ?_⟩
  rw [unaryWFASeq_eq_vecMul_pow, pow_add, hpow_d]
  simp only [Matrix.mul_neg, Matrix.mul_sum, Algebra.mul_smul_comm, Matrix.vecMul_neg,
    Matrix.vecMul_sum, Matrix.vecMul_smul, neg_dotProduct, sum_dotProduct, smul_dotProduct,
    smul_eq_mul]
  rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range _ d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unaryWFASeq_eq_vecMul_pow]
  dsimp only [M]
  rw [pow_add, neg_mul]

/-- Companion-matrix unary `WFA Unit K d` realizing any `C`-finite recurrence of order `d`. -/
def companionWFA {K : Type*} [CommRing K] (d : ℕ) (initVals c : Fin d → K) : WFA Unit K d where
  init := initVals
  trans := fun _ i j =>
    if j.val + 1 < d then (if i.val = j.val + 1 then 1 else 0)
    else c i
  final := fun j => if j.val = 0 then 1 else 0

private theorem companionWFA_stateVec {K : Type*} [CommRing K] {d : ℕ} (a : ℕ → K)
    (c : Fin d → K) (ha : ∀ n : ℕ, a (n + d) = ∑ i : Fin d, c i * a (n + i.val)) :
    ∀ (n : ℕ) (j : Fin d), (companionWFA d (fun i => a i.val) c).stateVec
      (List.replicate n ()) j = a (n + j.val)
  | 0, j => by simp [companionWFA]
  | n + 1, j => by
      rw [List.replicate_succ', WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      have hih : ∀ i : Fin d,
          (companionWFA d (fun i => a i.val) c).stateVec (List.replicate n ()) i =
            a (n + i.val) := fun i => companionWFA_stateVec a c ha n i
      simp_rw [hih]
      by_cases hj : j.val + 1 < d
      · have ht : ∀ i : Fin d,
            (companionWFA d (fun i => a i.val) c).trans () i j =
              if i = ⟨j.val + 1, hj⟩ then 1 else 0 := fun i => by
          simp only [companionWFA, hj, ↓reduceIte, Fin.ext_iff]
        simp_rw [ht]
        rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
        · simp [Nat.add_assoc, Nat.add_comm 1 j.val]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hj_last : j.val + 1 = d := by have := j.isLt; omega
        have ht : ∀ i : Fin d,
            (companionWFA d (fun i => a i.val) c).trans () i j = c i := fun i => by
          simp [companionWFA, hj]
        simp_rw [ht]
        have hswap : (∑ i : Fin d, a (n + i.val) * c i) =
            ∑ i : Fin d, c i * a (n + i.val) := by
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hswap, ← ha n, show n + 1 + j.val = n + d by omega]

/-- A sequence `a : ℕ → K` is `C`-finite iff it is realized on unary words by some `WFA Unit K d`. -/
theorem isCFiniteSeq_iff_exists_unaryWFA {K : Type*} [CommRing K] [Nontrivial K] (a : ℕ → K) :
    IsCFiniteSeq a ↔ ∃ (d : ℕ) (A : WFA Unit K d), ∀ n : ℕ, unaryWFASeq A n = a n := by
  constructor
  · rintro ⟨d, c, ha⟩
    cases d with
    | zero =>
        refine ⟨0, wfaZero, fun n => ?_⟩
        have han : a n = 0 := by simpa using ha n
        simp [unaryWFASeq, han, seriesZero]
    | succ d' =>
        refine ⟨d' + 1, companionWFA (d' + 1) (fun i => a i.val) c, fun n => ?_⟩
        rw [unaryWFASeq, wfaSeries]
        simp only [dotProduct]
        rw [Finset.sum_eq_single (0 : Fin (d' + 1))]
        · rw [companionWFA_stateVec a c ha]
          simp [companionWFA]
        · intro j _ hj
          simp [companionWFA, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨d, A, hA⟩
    obtain ⟨m, c, hm⟩ := unaryWFA_isCFiniteSeq A
    refine ⟨m, c, fun n => ?_⟩
    rw [← hA (n + m), hm n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA]

/-- Every unary `WFA` generates a rational formal power series over `[Field K]`. -/
theorem unaryWFA_powerSeries_rational {K : Type*} [Field K] {d : ℕ} (A : WFA Unit K d) :
    IsRationalPowerSeries (PowerSeries.mk (unaryWFASeq A)) :=
  isCFiniteSeq_implies_rationalPowerSeries (unaryWFA_isCFiniteSeq A)

/-! ## Section 2: Algebraic ⊊ `D`-Finite ↔ `P`-Recursive Hierarchy -/

/-- A formal power series `f : PowerSeries K` is algebraic over `K[X]` if it annihilates a
nonzero polynomial `∑_{i ≤ m} p_i(X) Y^i` with `p_m(X) ≠ 0`. -/
def IsAlgebraicPowerSeries {K : Type*} [CommRing K] (f : PowerSeries K) : Prop :=
  ∃ (m : ℕ) (p : Fin (m + 1) → K[X]),
    p ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧
    ∑ i : Fin (m + 1), (p i : PowerSeries K) * f ^ i.val = 0

/-- A formal power series `f : PowerSeries K` is `D`-finite (holonomic) if it satisfies a nonzero
homogeneous linear differential equation `∑_{i ≤ r} p_i(X) f^{(i)} = 0` with `p_r(X) ≠ 0`. -/
def IsDFinitePowerSeries {K : Type*} [CommRing K] (f : PowerSeries K) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → K[X]),
    p ⟨r, Nat.lt_succ_self r⟩ ≠ 0 ∧
    ∑ i : Fin (r + 1), (p i : PowerSeries K) * (d⁄dX^[i.val] f) = 0

/-- A sequence `a : ℕ → K` is `P`-recursive if it satisfies a nonzero polynomial-coefficient linear
recurrence `∑_{j ≤ s} q_j(n) a_{n + j} = 0` with `q_s ≠ 0` for all `n : ℕ`. -/
def IsPRecursiveSeq {K : Type*} [CommRing K] (a : ℕ → K) : Prop :=
  ∃ (s : ℕ) (q : Fin (s + 1) → K[X]),
    q ⟨s, Nat.lt_succ_self s⟩ ≠ 0 ∧
    ∀ n : ℕ, ∑ j : Fin (s + 1), (q j).eval (n : K) * a (n + j.val) = 0

/-- Every rational formal power series is algebraic of degree `≤ 1`. -/
theorem rationalPowerSeries_implies_algebraic {K : Type*} [CommRing K] {f : PowerSeries K}
    (hf : IsRationalPowerSeries f) :
    IsAlgebraicPowerSeries f := by
  obtain ⟨P, Q, hQ0, hPQ⟩ := hf
  have hQne : Q ≠ 0 := fun h => hQ0 (by simp [h])
  refine ⟨1, Fin.cases (-P) (fun _ => Q),
    by simpa [show Fin.cases (-P) (fun _ => Q) (1 : Fin 2) = Q from rfl] using hQne, ?_⟩
  rw [Fin.sum_univ_two]
  have h1 : Fin.cases (-P) (fun _ => Q) (1 : Fin 2) = Q := rfl
  simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, Fin.cases_zero,
    Polynomial.coe_neg]
  rw [h1, hPQ, neg_add_cancel]

/-- Every `C`-finite sequence is `P`-recursive with constant-polynomial coefficients. -/
theorem isCFiniteSeq_implies_isPRecursiveSeq {K : Type*} [CommRing K] [Nontrivial K]
    {a : ℕ → K} (ha : IsCFiniteSeq a) :
    IsPRecursiveSeq a := by
  obtain ⟨d, c, hc⟩ := ha
  refine ⟨d, Fin.snoc (α := fun _ => K[X]) (fun i : Fin d => Polynomial.C (c i)) (-1), ?_, fun n => ?_⟩
  · change Fin.snoc (α := fun _ => K[X]) (fun i : Fin d => Polynomial.C (c i)) (-1) (Fin.last d) ≠ 0
    rw [Fin.snoc_last]; simp
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
      Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_one]
    have hneg : -1 * a (n + d) = -a (n + d) := by ring
    rw [hneg, hc n, add_neg_cancel]

-- Evaluates a polynomial `Φ : Polynomial K[X]` at `f : PowerSeries K`.
private noncomputable def evalPolyPS {K : Type*} [CommRing K] (Φ : Polynomial K[X])
    (f : PowerSeries K) : PowerSeries K :=
  Polynomial.aeval f (Φ.map Polynomial.coeToPowerSeries.ringHom)

private theorem evalPolyPS_add {K : Type*} [CommRing K] (Φ Ψ : Polynomial K[X])
    (f : PowerSeries K) :
    evalPolyPS (Φ + Ψ) f = evalPolyPS Φ f + evalPolyPS Ψ f := by
  simp [evalPolyPS, Polynomial.map_add, map_add]

private theorem evalPolyPS_neg {K : Type*} [CommRing K] (Φ : Polynomial K[X])
    (f : PowerSeries K) :
    evalPolyPS (-Φ) f = -evalPolyPS Φ f := by
  simp [evalPolyPS, Polynomial.map_neg, map_neg]

private theorem evalPolyPS_sub {K : Type*} [CommRing K] (Φ Ψ : Polynomial K[X])
    (f : PowerSeries K) :
    evalPolyPS (Φ - Ψ) f = evalPolyPS Φ f - evalPolyPS Ψ f := by
  simp [evalPolyPS, Polynomial.map_sub, map_sub]

private theorem evalPolyPS_mul {K : Type*} [CommRing K] (Φ Ψ : Polynomial K[X])
    (f : PowerSeries K) :
    evalPolyPS (Φ * Ψ) f = evalPolyPS Φ f * evalPolyPS Ψ f := by
  simp [evalPolyPS, Polynomial.map_mul, map_mul]

private theorem evalPolyPS_C {K : Type*} [CommRing K] (p : K[X]) (f : PowerSeries K) :
    evalPolyPS (Polynomial.C p) f = (p : PowerSeries K) := by
  simp [evalPolyPS, Polynomial.map_C]

private theorem evalPolyPS_X {K : Type*} [CommRing K] (f : PowerSeries K) :
    evalPolyPS Polynomial.X f = f := by
  simp [evalPolyPS]

private theorem evalPolyPS_eq_sum_range {K : Type*} [CommRing K] (Φ : Polynomial K[X])
    (f : PowerSeries K) :
    evalPolyPS Φ f =
      ∑ i ∈ Finset.range (Φ.natDegree + 1), (Φ.coeff i : PowerSeries K) * f ^ i := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow Φ]
  simp only [evalPolyPS, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X]
  rfl

-- Formal `X`-partial derivative of `Φ : Polynomial K[X]`, differentiating each `K[X]` coefficient.
private noncomputable def pderivX {K : Type*} [CommRing K] (Φ : Polynomial K[X]) :
    Polynomial K[X] :=
  ∑ n ∈ Φ.support, Polynomial.monomial n (Polynomial.derivative (Φ.coeff n))

private theorem pderivX_coeff {K : Type*} [CommRing K] (Φ : Polynomial K[X]) (i : ℕ) :
    (pderivX Φ).coeff i = Polynomial.derivative (Φ.coeff i) := by
  classical
  simp only [pderivX, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hi : i ∈ Φ.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · have hc : Φ.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hc]
    · intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [hne]

private theorem derivative_evalPolyPS {K : Type*} [CommRing K] (Φ : Polynomial K[X])
    (f : PowerSeries K) :
    d⁄dX (evalPolyPS Φ f) =
      evalPolyPS (pderivX Φ) f + evalPolyPS (Polynomial.derivative Φ) f * d⁄dX f := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [evalPolyPS_add, map_add, hp, hq]
      have hpX : pderivX (p + q) = pderivX p + pderivX q := by
        ext i; simp [pderivX_coeff]
      rw [hpX, Polynomial.derivative_add, evalPolyPS_add, evalPolyPS_add]
      ring
  | monomial n a =>
      have hmX : pderivX (Polynomial.monomial n a) =
          Polynomial.monomial n (Polynomial.derivative a) := by
        ext i; simp only [pderivX_coeff, Polynomial.coeff_monomial]; split_ifs <;> simp
      rw [Polynomial.C_mul_X_pow_eq_monomial.symm]
      simp only [evalPolyPS, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.coeToPowerSeries.ringHom_apply]
      have ha_id : algebraMap (PowerSeries K) (PowerSeries K) = RingHom.id _ :=
        Algebra.algebraMap_self
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha_id, RingHom.id_apply,
        PowerSeries.derivative_coe, PowerSeries.derivative_pow]
      rw [Polynomial.C_mul_X_pow_eq_monomial, hmX, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_natCast, map_mul, map_pow, map_natCast,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.coeToPowerSeries.ringHom_apply,
        ha_id, RingHom.id_apply]
      ring

/-- Pseudo-division in `(K[X])[Y]`: clears leading coefficients to reduce `Y`-degree `< deg Φ`. -/
private theorem pseudo_div_lt {K : Type*} [CommRing K] [IsDomain K]
    (Φ : Polynomial K[X]) (hΦ_pos : 0 < Φ.natDegree) :
    ∀ (d : ℕ) (B : Polynomial K[X]), B.natDegree ≤ d →
      ∃ (e : ℕ) (Q R : Polynomial K[X]),
        R.natDegree < Φ.natDegree ∧
        Polynomial.C (Φ.leadingCoeff ^ e) * B = Q * Φ + R := by
  intro d
  induction d with
  | zero =>
      intro B hB
      refine ⟨0, 0, B, ?_, by simp⟩
      omega
  | succ d ih =>
      intro B hB
      by_cases hlt : B.natDegree < Φ.natDegree
      · exact ⟨0, 0, B, hlt, by simp⟩
      · have hle : Φ.natDegree ≤ B.natDegree := Nat.le_of_not_lt hlt
        let k := B.natDegree - Φ.natDegree
        let B' := Polynomial.C Φ.leadingCoeff * B -
          Polynomial.C B.leadingCoeff * Polynomial.X ^ k * Φ
        have hdeg_lt : B'.natDegree < B.natDegree := by
          by_cases hB0 : B' = 0
          · rw [hB0, Polynomial.natDegree_zero]; omega
          · refine Polynomial.natDegree_lt_iff_degree_lt hB0 |>.mpr ?_
            have h1 : (Polynomial.C Φ.leadingCoeff * B).natDegree ≤ B.natDegree :=
              Polynomial.natDegree_C_mul_le _ _
            have h2 : (Polynomial.C B.leadingCoeff * Polynomial.X ^ k * Φ).natDegree ≤
                B.natDegree := by
              calc (Polynomial.C B.leadingCoeff * Polynomial.X ^ k * Φ).natDegree
                  ≤ (Polynomial.C B.leadingCoeff * Polynomial.X ^ k).natDegree + Φ.natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ k + Φ.natDegree := Nat.add_le_add_right
                    (Polynomial.natDegree_C_mul_X_pow_le _ _) _
                _ = B.natDegree := Nat.sub_add_cancel hle
            refine lt_of_le_of_ne (Polynomial.degree_sub_le _ _ |>.trans (max_le ?_ ?_)) ?_
            · exact Polynomial.degree_le_of_natDegree_le h1
            · exact Polynomial.degree_le_of_natDegree_le h2
            · intro hEq
              have hnd : B'.natDegree = B.natDegree :=
                Polynomial.natDegree_eq_of_degree_eq_some hEq
              have hsub_c : B'.coeff B.natDegree = 0 := by
                simp only [B', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
                have hX : (Polynomial.C B.leadingCoeff *
                    Polynomial.X ^ k * Φ).coeff B.natDegree =
                    B.leadingCoeff * Φ.leadingCoeff := by
                  rw [mul_assoc (Polynomial.C B.leadingCoeff), Polynomial.coeff_C_mul,
                    Polynomial.coeff_X_pow_mul']
                  have hk_le : k ≤ B.natDegree := Nat.sub_le _ _
                  have hsubk : B.natDegree - k = Φ.natDegree := by dsimp only [k]; omega
                  simp only [hk_le, ↓reduceIte, hsubk, Polynomial.leadingCoeff]
                rw [hX]
                simp only [Polynomial.leadingCoeff]
                ring
              have hlead0 : B'.leadingCoeff = 0 := by
                rw [Polynomial.leadingCoeff, hnd, hsub_c]
              exact hB0 (Polynomial.leadingCoeff_eq_zero.mp hlead0)
        have hB' : B'.natDegree ≤ d := by omega
        obtain ⟨e, Q, R, hRlt, hEq⟩ := ih B' hB'
        refine ⟨e + 1, Q + Polynomial.C (Φ.leadingCoeff ^ e) *
            (Polynomial.C B.leadingCoeff * Polynomial.X ^ k), R, hRlt, ?_⟩
        calc Polynomial.C (Φ.leadingCoeff ^ (e + 1)) * B
            = Polynomial.C (Φ.leadingCoeff ^ e) * (Polynomial.C Φ.leadingCoeff * B) := by
                rw [pow_succ, Polynomial.C_mul, mul_assoc]
          _ = Polynomial.C (Φ.leadingCoeff ^ e) *
                (B' + Polynomial.C B.leadingCoeff * Polynomial.X ^ k * Φ) := by
                simp [B', sub_add_cancel]
          _ = Polynomial.C (Φ.leadingCoeff ^ e) * B' +
                Polynomial.C (Φ.leadingCoeff ^ e) *
                  (Polynomial.C B.leadingCoeff * Polynomial.X ^ k) * Φ := by ring
          _ = (Q * Φ + R) +
                Polynomial.C (Φ.leadingCoeff ^ e) *
                  (Polynomial.C B.leadingCoeff * Polynomial.X ^ k) * Φ := by rw [hEq]
          _ = (Q + Polynomial.C (Φ.leadingCoeff ^ e) *
                (Polynomial.C B.leadingCoeff * Polynomial.X ^ k)) * Φ + R := by ring

/-- Helper for clearing denominator of a rational function without rewriting nested occurrences. -/
private theorem ratFunc_denom_mul_self {K : Type*} [Field K] (r : RatFunc K) :
    algebraMap K[X] (RatFunc K) r.denom * r = algebraMap K[X] (RatFunc K) r.num := by
  conv_lhs => rhs; rw [← RatFunc.num_div_denom r]
  rw [mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))]

/-- Helper distributing polynomial coercion into `PowerSeries` over `Finset.sum`. -/
private theorem coe_finset_sum_poly {ι K : Type*} [CommRing K] (s : Finset ι)
    (g : ι → K[X]) :
    ((∑ i ∈ s, g i : K[X]) : PowerSeries K) = ∑ i ∈ s, (g i : PowerSeries K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.coe_add, ih]

/-- Clears denominators of a `RatFunc K` polynomial into `(K[X])[Y]`. -/
private theorem clear_ratFunc_poly_denom {K : Type*} [Field K] (A : Polynomial (RatFunc K)) :
    ∃ (D : K[X]) (A' : Polynomial K[X]), D ≠ 0 ∧
      Polynomial.C (algebraMap K[X] (RatFunc K) D) * A = A'.map (algebraMap K[X] (RatFunc K)) := by
  let D : K[X] := ∏ i ∈ A.support, (A.coeff i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
  have hdiv : ∀ i ∈ A.support, ∃ q : K[X],
      algebraMap K[X] (RatFunc K) D * A.coeff i = algebraMap K[X] (RatFunc K) q := by
    intro i hi
    let Drest : K[X] := ∏ j ∈ A.support.erase i, (A.coeff j).denom
    have hD_eq : D = (A.coeff i).denom * Drest := by
      dsimp only [D, Drest]
      exact (Finset.mul_prod_erase A.support (fun j => (A.coeff j).denom) hi).symm
    refine ⟨(A.coeff i).num * Drest, ?_⟩
    rw [hD_eq, map_mul, mul_right_comm, ratFunc_denom_mul_self (A.coeff i), ← map_mul]
  classical
  let qf : ℕ → K[X] := fun i =>
    if hi : i ∈ A.support then Classical.choose (hdiv i hi) else 0
  let A' : Polynomial K[X] := ∑ i ∈ A.support, Polynomial.monomial i (qf i)
  refine ⟨D, A', hD, ?_⟩
  ext i
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have hA' : A'.coeff i = qf i := by
    simp only [A', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ A.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · dsimp only [qf]; simp [hi]
      · intro j hj; have hne : j ≠ i := fun h => hi (h ▸ hj); simp [hne]
  rw [hA']
  by_cases hi : i ∈ A.support
  · dsimp only [qf]
    simp only [hi, ↓reduceDIte]
    exact Classical.choose_spec (hdiv i hi)
  · dsimp only [qf]
    simp only [hi, ↓reduceDIte]
    have h0 : A.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    simp [h0]

/-- In `(K[X])^m`, any `m + 1` vectors are `K[X]`-linearly dependent over `[Field K]`. -/
private theorem fin_vectors_poly_dependent {K : Type*} [Field K] (m : ℕ)
    (v : Fin (m + 1) → (Fin m → K[X])) :
    ∃ c : Fin (m + 1) → K[X], (∃ i : Fin (m + 1), c i ≠ 0) ∧
      ∀ r : Fin m, ∑ i : Fin (m + 1), c i * v i r = 0 := by
  let ι : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let vF : Fin (m + 1) → (Fin m → RatFunc K) := fun i r => ι (v i r)
  have hfin : Module.finrank (RatFunc K) (Fin m → RatFunc K) = m := Module.finrank_fin_fun (RatFunc K)
  have hnot : ¬ LinearIndependent (RatFunc K) vF := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hfin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨a, ha_sum, i₀, hi₀⟩ := hnot
  let D : K[X] := ∏ i : Fin (m + 1), (a i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
  let c : Fin (m + 1) → K[X] := fun i =>
    (a i).num * ∏ j ∈ Finset.univ.erase i, (a j).denom
  have hc_map : ∀ i : Fin (m + 1), ι (c i) = ι D * a i := by
    intro i
    have hD_eq : D = (a i).denom * ∏ j ∈ Finset.univ.erase i, (a j).denom :=
      (Finset.mul_prod_erase Finset.univ (fun j => (a j).denom) (Finset.mem_univ i)).symm
    calc ι (c i)
        = ι (a i).num * ι (∏ j ∈ Finset.univ.erase i, (a j).denom) := map_mul ι _ _
      _ = (ι (a i).denom * a i) * ι (∏ j ∈ Finset.univ.erase i, (a j).denom) := by
            rw [ratFunc_denom_mul_self]
      _ = (ι (a i).denom * ι (∏ j ∈ Finset.univ.erase i, (a j).denom)) * a i := by ring
      _ = ι D * a i := by rw [← map_mul, ← hD_eq]
  have hinj : Function.Injective ι := RatFunc.algebraMap_injective K
  refine ⟨c, ⟨i₀, fun hc0 => hi₀ ?_⟩, fun r => hinj ?_⟩
  · have hmul0 : ι D * a i₀ = 0 := by rw [← hc_map i₀, hc0, map_zero]
    rcases mul_eq_zero.mp hmul0 with hD0 | ha0
    · exact absurd hD0 (RatFunc.algebraMap_ne_zero hD)
    · exact ha0
  · rw [map_sum, map_zero]
    have hsum_r := congrFun ha_sum r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_r
    have hcongr : (∑ i : Fin (m + 1), ι (c i * v i r)) =
        ι D * ∑ i : Fin (m + 1), a i * vF i r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc_map i, mul_assoc]
    rw [hcongr, hsum_r, mul_zero]

/-- **Abel–Tannery / Comtet / Bostan–Chyzak–Salvy–Lecerf–Schost (`BCLSS '07`):**
Every algebraic formal power series over a field `K` of characteristic `0` is `D`-finite. -/
theorem algebraic_implies_dfinite {K : Type*} [Field K] [CharZero K] {f : PowerSeries K}
    (hf : IsAlgebraicPowerSeries f) :
    IsDFinitePowerSeries f := by
  classical
  obtain ⟨m₀, p₀, hp₀_ne, hp₀_eq⟩ := hf
  let Φ₀ : Polynomial K[X] := ∑ i : Fin (m₀ + 1), Polynomial.C (p₀ i) * Polynomial.X ^ i.val
  have hΦ₀_ne : Φ₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun Φ : Polynomial K[X] => Φ.coeff m₀) h0
    simp only [Φ₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single ⟨m₀, Nat.lt_succ_self m₀⟩] at hc
    · simp only [↓reduceIte] at hc; exact hp₀_ne hc
    · intro j _ hj
      have hjv : j.val ≠ m₀ := fun h => hj (Fin.ext h)
      simp [Ne.symm hjv]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hΦ₀_eval : evalPolyPS Φ₀ f = 0 := by
    rw [evalPolyPS_eq_sum_range]
    have hcoeff : ∀ i : ℕ, Φ₀.coeff i =
        if hi : i < m₀ + 1 then p₀ ⟨i, hi⟩ else 0 := by
      intro i
      simp only [Φ₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i < m₀ + 1
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro j _ hj; have : j.val ≠ i := fun h => hj (Fin.ext h); simp [Ne.symm this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i ≠ j.val := by have := j.isLt; omega
        simp [hne]
    have hsub : Φ₀.natDegree ≤ m₀ := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
      rw [hcoeff N]
      simp [show ¬ (N < m₀ + 1) by omega]
    have hsub_rng : Finset.range (Φ₀.natDegree + 1) ⊆ Finset.range (m₀ + 1) :=
      Finset.range_mono (Nat.succ_le_succ hsub)
    let term0 : ℕ → PowerSeries K := fun i => (Φ₀.coeff i : PowerSeries K) * f ^ i
    change ∑ i ∈ Finset.range (Φ₀.natDegree + 1), term0 i = 0
    rw [Finset.sum_subset hsub_rng (fun x _ hnot => ?_)]
    · rw [← Fin.sum_univ_eq_sum_range term0 (m₀ + 1)]
      have heq : (∑ i : Fin (m₀ + 1), term0 i.val) =
          ∑ i : Fin (m₀ + 1), (p₀ i : PowerSeries K) * f ^ i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [term0, hcoeff i.val, i.isLt]
      rw [heq]
      exact hp₀_eq
    · have hx : Φ₀.natDegree < x := by
        simp only [Finset.mem_range] at hnot; omega
      simp [term0, Polynomial.coeff_eq_zero_of_natDegree_lt hx]
  let P_min : ℕ → Prop := fun d => ∃ Φ : Polynomial K[X],
    Φ ≠ 0 ∧ Φ.natDegree = d ∧ evalPolyPS Φ f = 0
  have hex : ∃ d, P_min d := ⟨Φ₀.natDegree, Φ₀, hΦ₀_ne, rfl, hΦ₀_eval⟩
  let m := Nat.find hex
  obtain ⟨Φ, hΦ_ne, hΦ_deg, hΦ_eval⟩ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    dsimp only [m] at hm0
    rw [hm0] at hΦ_deg
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hΦ_deg
    rw [hC, evalPolyPS_C] at hΦ_eval
    have hcoeff0 : Φ.coeff 0 = 0 := by
      ext n
      have hc := congrArg (PowerSeries.coeff n) hΦ_eval
      simpa [Polynomial.coeff_coe] using hc
    exact hΦ_ne (by rw [hC, hcoeff0, Polynomial.C_0])
  have hΦ_pos : 0 < Φ.natDegree := by omega
  let ι : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let ΦF : Polynomial (RatFunc K) := Φ.map ι
  let Φ' : Polynomial K[X] := Polynomial.derivative Φ
  have hΦ'_deg : Φ'.natDegree < m := by
    calc Φ'.natDegree ≤ Φ.natDegree - 1 := Polynomial.natDegree_derivative_le (p := Φ)
      _ < m := by omega
  have hΦ'_ne : Φ' ≠ 0 := by
    intro h0
    have hdeg0 : Φ.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    omega
  let Φ'F : Polynomial (RatFunc K) := ΦF.derivative
  have hΦ'F_eq : Φ'F = Φ'.map ι := by
    simp [Φ'F, ΦF, Φ', Polynomial.derivative_map]
  have hgcd_deg : (EuclideanDomain.gcd ΦF Φ'F).natDegree = 0 := by
    by_contra hpos
    have hgcd_pos : 0 < (EuclideanDomain.gcd ΦF Φ'F).natDegree := Nat.pos_of_ne_zero hpos
    have hdvd1 : EuclideanDomain.gcd ΦF Φ'F ∣ ΦF := EuclideanDomain.gcd_dvd_left ΦF Φ'F
    have hdvd2 : EuclideanDomain.gcd ΦF Φ'F ∣ Φ'F := EuclideanDomain.gcd_dvd_right ΦF Φ'F
    obtain ⟨G_raw, hG_raw⟩ := hdvd1
    obtain ⟨DG, Gpoly, hDG_ne, hDG_eq⟩ := clear_ratFunc_poly_denom (EuclideanDomain.gcd ΦF Φ'F)
    have hG_deg : Gpoly.natDegree = (EuclideanDomain.gcd ΦF Φ'F).natDegree := by
      have hinj : Function.Injective ι := RatFunc.algebraMap_injective K
      have h1 : (Gpoly.map ι).natDegree = Gpoly.natDegree := Polynomial.natDegree_map_eq_of_injective hinj _
      rw [← h1, ← hDG_eq, Polynomial.natDegree_C_mul (RatFunc.algebraMap_ne_zero hDG_ne)]
    have hG_lt : Gpoly.natDegree < m := by
      have hle : (EuclideanDomain.gcd ΦF Φ'F).natDegree ≤ Φ'F.natDegree := by
        apply Polynomial.natDegree_le_of_dvd hdvd2
        rw [hΦ'F_eq]
        exact (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective K)).mpr hΦ'_ne
      have hΦ'F_deg : Φ'F.natDegree = Φ'.natDegree := by
        rw [hΦ'F_eq]
        exact Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K) _
      omega
    have hG_ne : Gpoly ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hG_deg; omega
    obtain ⟨DR, Rpoly, hDR_ne, hDR_eq⟩ := clear_ratFunc_poly_denom G_raw
    have hpoly_eq : Polynomial.C (DG * DR) * Φ = Gpoly * Rpoly := by
      apply Polynomial.map_injective ι (RatFunc.algebraMap_injective K)
      calc (Polynomial.C (DG * DR) * Φ).map ι
          = Polynomial.C (ι DG) * Polynomial.C (ι DR) * ΦF := by
              simp [ΦF, Polynomial.map_mul, Polynomial.map_C]
        _ = (Polynomial.C (ι DG) * EuclideanDomain.gcd ΦF Φ'F) *
              (Polynomial.C (ι DR) * G_raw) := by
              conv_lhs => rw [hG_raw]
              ring
        _ = (Gpoly * Rpoly).map ι := by
              rw [hDG_eq, hDR_eq, Polynomial.map_mul]
    have heval_prod : (DG * DR : PowerSeries K) * evalPolyPS Φ f =
        evalPolyPS Gpoly f * evalPolyPS Rpoly f := by
      rw [← Polynomial.coe_mul, ← evalPolyPS_C (DG * DR) f, ← evalPolyPS_mul, hpoly_eq,
        evalPolyPS_mul]
    rw [hΦ_eval, mul_zero] at heval_prod
    rcases mul_eq_zero.mp heval_prod.symm with hGeval | hReval
    · exact Nat.find_min hex hG_lt ⟨Gpoly, hG_ne, rfl, hGeval⟩
    · have hR_ne : Rpoly ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hpoly_eq
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hDG_ne hDR_ne)) hΦ_ne hpoly_eq
      have hR_deg : Gpoly.natDegree + Rpoly.natDegree = (Gpoly * Rpoly).natDegree :=
        (Polynomial.natDegree_mul hG_ne hR_ne).symm
      have hL_deg : (Polynomial.C (DG * DR) * Φ).natDegree = Φ.natDegree :=
        Polynomial.natDegree_C_mul (mul_ne_zero hDG_ne hDR_ne)
      rw [← hpoly_eq, hL_deg] at hR_deg
      have hR_lt : Rpoly.natDegree < m := by omega
      exact Nat.find_min hex hR_lt ⟨Rpoly, hR_ne, rfl, hReval⟩
  have hgcd_ne : EuclideanDomain.gcd ΦF Φ'F ≠ 0 := by
    intro h0
    have hdvd := EuclideanDomain.gcd_dvd_left ΦF Φ'F
    rw [h0, zero_dvd_iff] at hdvd
    exact (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective K)).mpr hΦ_ne hdvd
  let c_gcd := (EuclideanDomain.gcd ΦF Φ'F).coeff 0
  have hc_gcd : c_gcd ≠ 0 := fun h0 => by
    have heq := Polynomial.eq_C_of_natDegree_eq_zero hgcd_deg
    have : EuclideanDomain.gcd ΦF Φ'F = 0 := by
      dsimp only [c_gcd] at heq h0
      rw [heq, h0, Polynomial.C_0]
    exact hgcd_ne this
  have hbez := EuclideanDomain.gcd_eq_gcd_ab ΦF Φ'F
  obtain ⟨DU, U, hDU_ne, hDU_eq⟩ := clear_ratFunc_poly_denom (EuclideanDomain.gcdA ΦF Φ'F)
  obtain ⟨DV, V, hDV_ne, hDV_eq⟩ := clear_ratFunc_poly_denom (EuclideanDomain.gcdB ΦF Φ'F)
  let cNum := (c_gcd).num
  let cDen := (c_gcd).denom
  have hcNum_ne : cNum ≠ 0 := RatFunc.num_ne_zero hc_gcd
  have hcDen_ne : cDen ≠ 0 := RatFunc.denom_ne_zero c_gcd
  let Rpoly : K[X] := cNum * DU * DV
  have hR_ne : Rpoly ≠ 0 := mul_ne_zero (mul_ne_zero hcNum_ne hDU_ne) hDV_ne
  have hbez_poly : Polynomial.C Rpoly =
      Polynomial.C (cDen * DV) * U * Φ + Polynomial.C (cDen * DU) * V * Φ' := by
    apply Polynomial.map_injective ι (RatFunc.algebraMap_injective K)
    have hgcd_C : EuclideanDomain.gcd ΦF Φ'F = Polynomial.C c_gcd :=
      Polynomial.eq_C_of_natDegree_eq_zero hgcd_deg
    have h1 : ι Rpoly = (ι (DU * DV) * ι cDen) * c_gcd := by
      dsimp only [Rpoly, cNum, cDen]
      simp only [map_mul]
      rw [← ratFunc_denom_mul_self c_gcd]
      ring
    have hL : Polynomial.map ι (Polynomial.C Rpoly) =
        Polynomial.C (ι DU) * Polynomial.C (ι DV) * Polynomial.C (ι cDen) *
          (ΦF * EuclideanDomain.gcdA ΦF Φ'F + Φ'F * EuclideanDomain.gcdB ΦF Φ'F) := by
      rw [Polynomial.map_C, h1, Polynomial.C_mul, ← hgcd_C, hbez]
      simp only [map_mul]
    have hR : Polynomial.map ι (Polynomial.C (cDen * DV) * U * Φ +
        Polynomial.C (cDen * DU) * V * Φ') =
        Polynomial.C (ι DU) * Polynomial.C (ι DV) * Polynomial.C (ι cDen) *
          (ΦF * EuclideanDomain.gcdA ΦF Φ'F + Φ'F * EuclideanDomain.gcdB ΦF Φ'F) := by
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
      have hU' : Polynomial.map ι U = Polynomial.C (ι DU) * EuclideanDomain.gcdA ΦF Φ'F :=
        hDU_eq.symm
      have hV' : Polynomial.map ι V = Polynomial.C (ι DV) * EuclideanDomain.gcdB ΦF Φ'F :=
        hDV_eq.symm
      rw [hU', hV', ← hΦ'F_eq]
      dsimp only [ΦF]
      ring
    exact hL.trans hR.symm
  have hV_eval : evalPolyPS (Polynomial.C (cDen * DU) * V) f * evalPolyPS Φ' f =
      (Rpoly : PowerSeries K) := by
    have he := congrArg (fun P => evalPolyPS P f) hbez_poly
    rw [evalPolyPS_C, evalPolyPS_add, evalPolyPS_mul, evalPolyPS_mul, evalPolyPS_mul,
      hΦ_eval, mul_zero, zero_add] at he
    exact he.symm
  have hderiv_rel : evalPolyPS (pderivX Φ) f + evalPolyPS Φ' f * d⁄dX f = 0 := by
    have hd := congrArg d⁄dX hΦ_eval
    rw [map_zero, derivative_evalPolyPS] at hd
    exact hd
  have hR_deriv : (Rpoly : PowerSeries K) * d⁄dX f =
      evalPolyPS (-(Polynomial.C (cDen * DU) * V * pderivX Φ)) f := by
    calc (Rpoly : PowerSeries K) * d⁄dX f
        = evalPolyPS (Polynomial.C (cDen * DU) * V) f * (evalPolyPS Φ' f * d⁄dX f) := by
            rw [← hV_eval, mul_assoc]
      _ = evalPolyPS (Polynomial.C (cDen * DU) * V) f * (-evalPolyPS (pderivX Φ) f) := by
            congr 1; exact eq_neg_of_add_eq_zero_right hderiv_rel
      _ = evalPolyPS (-(Polynomial.C (cDen * DU) * V * pderivX Φ)) f := by
            simp only [evalPolyPS_neg, evalPolyPS_mul, evalPolyPS_C]
            ring
  let L := Φ.leadingCoeff
  have hL_ne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hΦ_ne
  obtain ⟨e₁, _, A₁, hA₁_deg, hA₁_eq⟩ := pseudo_div_lt Φ hΦ_pos
    (-(Polynomial.C (cDen * DU) * V * pderivX Φ)).natDegree
    (-(Polynomial.C (cDen * DU) * V * pderivX Φ)) (le_refl _)
  let Q : K[X] := L ^ e₁ * Rpoly
  have hQ_ne : Q ≠ 0 := mul_ne_zero (pow_ne_zero e₁ hL_ne) hR_ne
  have hQ_deriv : (Q : PowerSeries K) * d⁄dX f = evalPolyPS A₁ f := by
    calc (Q : PowerSeries K) * d⁄dX f
        = (L ^ e₁ : K[X]) * ((Rpoly : PowerSeries K) * d⁄dX f) := by
            simp only [Q, Polynomial.coe_mul]; ring
      _ = evalPolyPS (Polynomial.C (L ^ e₁)) f *
            evalPolyPS (-(Polynomial.C (cDen * DU) * V * pderivX Φ)) f := by
            rw [evalPolyPS_C, hR_deriv]
      _ = evalPolyPS (Polynomial.C (L ^ e₁) * (-(Polynomial.C (cDen * DU) * V * pderivX Φ))) f :=
            (evalPolyPS_mul _ _ _).symm
      _ = evalPolyPS A₁ f := by
            rw [hA₁_eq, evalPolyPS_add, evalPolyPS_mul, hΦ_eval, mul_zero, zero_add]
  have hstep_poly : ∀ k : ℕ, ∃ (W : K[X]) (B : Polynomial K[X]),
      W ≠ 0 ∧ B.natDegree < m ∧ (W : PowerSeries K) * (d⁄dX^[k] f) = evalPolyPS B f := by
    intro k
    induction k with
    | zero =>
        obtain ⟨e₀, _, B₀, hB₀_deg, hB₀_eq⟩ := pseudo_div_lt Φ hΦ_pos 1 Polynomial.X (by simp)
        refine ⟨L ^ e₀, B₀, pow_ne_zero e₀ hL_ne, ?_, ?_⟩
        · dsimp only [m]; rw [← hΦ_deg]; exact hB₀_deg
        · calc ((L ^ e₀ : K[X]) : PowerSeries K) * (d⁄dX^[0] f)
              = evalPolyPS (Polynomial.C (L ^ e₀)) f * evalPolyPS Polynomial.X f := by
                  rw [Function.iterate_zero_apply, evalPolyPS_C, evalPolyPS_X]
            _ = evalPolyPS (Polynomial.C (L ^ e₀) * Polynomial.X) f := (evalPolyPS_mul _ _ _).symm
            _ = evalPolyPS B₀ f := by
                  rw [hB₀_eq, evalPolyPS_add, evalPolyPS_mul, hΦ_eval, mul_zero, zero_add]
    | succ k ih =>
        obtain ⟨W, B, hW_ne, _, hB_eq⟩ := ih
        have hd := congrArg d⁄dX hB_eq
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe,
          derivative_evalPolyPS, ← Function.iterate_succ_apply' d⁄dX k f] at hd
        let raw := Polynomial.C (Q * W) * (pderivX B) +
          Polynomial.C W * Polynomial.derivative B * A₁ -
          Polynomial.C (Q * Polynomial.derivative W) * B
        obtain ⟨e', _, B', hB'_deg, hB'_eq⟩ := pseudo_div_lt Φ hΦ_pos raw.natDegree raw (le_refl _)
        refine ⟨L ^ e' * Q * W * W, B',
          mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero e' hL_ne) hQ_ne) hW_ne) hW_ne,
          ?_, ?_⟩
        · dsimp only [m]; rw [← hΦ_deg]; exact hB'_deg
        · have hraw_eval : (Q * W : PowerSeries K) * ((W : PowerSeries K) * d⁄dX^[k + 1] f) =
              evalPolyPS raw f := by
            have h1 : (W : PowerSeries K) * d⁄dX^[k + 1] f =
                evalPolyPS (pderivX B) f + evalPolyPS (Polynomial.derivative B) f * d⁄dX f -
                  (Polynomial.derivative W : PowerSeries K) * d⁄dX^[k] f := by
              rw [Nat.succ_eq_add_one] at hd
              linear_combination hd
            rw [h1, mul_sub, mul_add]
            have hm1 : (Q * W : PowerSeries K) * evalPolyPS (pderivX B) f =
                evalPolyPS (Polynomial.C (Q * W) * pderivX B) f := by
              dsimp only [Q]
              simp only [evalPolyPS_mul, evalPolyPS_C, Polynomial.coe_mul]
            have hm2 : (Q * W : PowerSeries K) *
                (evalPolyPS (Polynomial.derivative B) f * d⁄dX f) =
                evalPolyPS (Polynomial.C W * Polynomial.derivative B * A₁) f := by
              rw [evalPolyPS_mul, evalPolyPS_mul, evalPolyPS_C, ← hQ_deriv]
              ring
            have hm3 : (Q * W : PowerSeries K) *
                ((Polynomial.derivative W : PowerSeries K) * d⁄dX^[k] f) =
                evalPolyPS (Polynomial.C (Q * Polynomial.derivative W) * B) f := by
              rw [evalPolyPS_mul, evalPolyPS_C, ← hB_eq]
              dsimp only [Q]
              simp only [Polynomial.coe_mul]
              ring
            rw [hm1, hm2, hm3]
            dsimp only [raw]
            rw [evalPolyPS_sub, evalPolyPS_add]
          calc ((L ^ e' * Q * W * W : K[X]) : PowerSeries K) * d⁄dX^[k + 1] f
              = ((L ^ e' : K[X]) : PowerSeries K) *
                  ((Q * W : PowerSeries K) * ((W : PowerSeries K) * d⁄dX^[k + 1] f)) := by
                  simp only [Polynomial.coe_mul]; ring
            _ = evalPolyPS (Polynomial.C (L ^ e')) f * evalPolyPS raw f := by
                  rw [evalPolyPS_C, hraw_eval]
            _ = evalPolyPS (Polynomial.C (L ^ e') * raw) f := (evalPolyPS_mul _ _ _).symm
            _ = evalPolyPS B' f := by
                  rw [hB'_eq, evalPolyPS_add, evalPolyPS_mul, hΦ_eval, mul_zero, zero_add]
  choose W B hW_ne hB_deg hB_eq using hstep_poly
  let v : Fin (m + 1) → (Fin m → K[X]) := fun k r => (B k.val).coeff r.val
  obtain ⟨c, ⟨k₀, hk₀⟩, hc_sum⟩ := fin_vectors_poly_dependent m v
  let p_all : Fin (m + 1) → K[X] := fun k => c k * W k.val
  have hp_all_sum : ∑ k : Fin (m + 1), (p_all k : PowerSeries K) * d⁄dX^[k.val] f = 0 := by
    have hsplit : ∀ k : Fin (m + 1),
        (p_all k : PowerSeries K) * d⁄dX^[k.val] f =
          ∑ r : Fin m, ((c k * (B k.val).coeff r.val : K[X]) : PowerSeries K) * f ^ r.val := by
      intro k
      calc (p_all k : PowerSeries K) * d⁄dX^[k.val] f
          = (c k : PowerSeries K) * ((W k.val : PowerSeries K) * d⁄dX^[k.val] f) := by
              simp only [p_all, Polynomial.coe_mul]; ring
        _ = (c k : PowerSeries K) * evalPolyPS (B k.val) f := by rw [hB_eq k.val]
        _ = (c k : PowerSeries K) *
              ∑ r ∈ Finset.range ((B k.val).natDegree + 1),
                ((B k.val).coeff r : PowerSeries K) * f ^ r := by
              rw [evalPolyPS_eq_sum_range]
        _ = (c k : PowerSeries K) *
              ∑ r ∈ Finset.range m, ((B k.val).coeff r : PowerSeries K) * f ^ r := by
              congr 1
              refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (hB_deg k.val))) ?_
              intro r hr hnot
              have hlt : (B k.val).natDegree < r := by
                simp only [Finset.mem_range] at hnot; omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        _ = ∑ r : Fin m, ((c k * (B k.val).coeff r.val : K[X]) : PowerSeries K) * f ^ r.val := by
              rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ m]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Polynomial.coe_mul]; ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul]
    have hcoeff0 : (∑ k : Fin (m + 1), ((c k * (B k.val).coeff r.val : K[X]) : PowerSeries K)) =
        (((∑ k : Fin (m + 1), c k * (B k.val).coeff r.val : K[X]) : K[X]) : PowerSeries K) :=
      (coe_finset_sum_poly Finset.univ (fun k => c k * (B k.val).coeff r.val)).symm
    rw [hcoeff0]
    have hzero : (∑ k : Fin (m + 1), c k * (B k.val).coeff r.val) = 0 := hc_sum r
    rw [hzero, Polynomial.coe_zero, zero_mul]
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => p_all k ≠ 0)
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀,
    mul_ne_zero hk₀ (hW_ne k₀.val)⟩⟩
  let k_max := S.max' hS_ne
  refine ⟨k_max.val, fun i => p_all ⟨i.val, by omega⟩, ?_, ?_⟩
  · have hmem := Finset.max'_mem S hS_ne
    exact (Finset.mem_filter.mp hmem).2
  · have hzero_hi : ∀ k : Fin (m + 1), k_max.val < k.val → p_all k = 0 := by
      intro k hk
      by_contra hne
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      have hle := Finset.le_max' S k hkS
      change k.val ≤ k_max.val at hle
      omega
    have hsum_eq : (∑ i : Fin (k_max.val + 1),
          (p_all ⟨i.val, by omega⟩ : PowerSeries K) * d⁄dX^[i.val] f) =
        ∑ k : Fin (m + 1), (p_all k : PowerSeries K) * d⁄dX^[k.val] f := by
      let fterm : ℕ → PowerSeries K := fun j =>
        if hj : j < m + 1 then (p_all ⟨j, hj⟩ : PowerSeries K) * d⁄dX^[j] f else 0
      have hL : (∑ i : Fin (k_max.val + 1),
          (p_all ⟨i.val, by omega⟩ : PowerSeries K) * d⁄dX^[i.val] f) =
          ∑ j ∈ Finset.range (k_max.val + 1), fterm j := by
        rw [← Fin.sum_univ_eq_sum_range fterm (k_max.val + 1)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val < m + 1 := by have := k_max.isLt; omega
        dsimp only [fterm]
        simp only [hi, ↓reduceDIte]
      have hR : (∑ k : Fin (m + 1), (p_all k : PowerSeries K) * d⁄dX^[k.val] f) =
          ∑ j ∈ Finset.range (m + 1), fterm j := by
        rw [← Fin.sum_univ_eq_sum_range fterm (m + 1)]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [fterm]
        simp only [k.isLt, ↓reduceDIte]
      rw [hL, hR]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp k_max.isLt))) ?_
      intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      have hjgt : k_max.val < j := by omega
      dsimp only [fterm]
      simp only [hj, ↓reduceDIte]
      rw [hzero_hi ⟨j, hj⟩ hjgt, Polynomial.coe_zero, zero_mul]
    rw [hsum_eq, hp_all_sum]

-- Auxiliary polynomial coefficients expressing `θ^d` (`θ = X * d⁄dX`) in terms of `X^k d⁄dX^[k]`.
private noncomputable def thetaCoeff {K : Type*} [CommRing K] : ℕ → ℕ → K[X]
  | 0, k => if k = 0 then 1 else 0
  | d + 1, k => Polynomial.X * Polynomial.derivative (thetaCoeff d k) +
      if k = 0 then 0 else Polynomial.X * thetaCoeff d (k - 1)

private theorem thetaCoeff_gt_eq_zero {K : Type*} [CommRing K] (d k : ℕ) (hk : d < k) :
    (thetaCoeff d k : K[X]) = 0 := by
  induction d generalizing k with
  | zero =>
      have hk0 : k ≠ 0 := by omega
      simp [thetaCoeff, hk0]
  | succ d ih =>
      have hk1 : d < k := by omega
      have hk0 : k ≠ 0 := by omega
      have hk2 : d < k - 1 := by omega
      simp [thetaCoeff, hk0, ih k hk1, ih (k - 1) hk2]

private theorem thetaCoeff_diag {K : Type*} [CommRing K] (d : ℕ) :
    (thetaCoeff d d : K[X]) = Polynomial.X ^ d := by
  induction d with
  | zero => simp [thetaCoeff]
  | succ d ih =>
      have h0 : (thetaCoeff d (d + 1) : K[X]) = 0 := thetaCoeff_gt_eq_zero d (d + 1) (Nat.lt_succ_self d)
      simp [thetaCoeff, h0, ih, pow_succ']

private noncomputable def thetaOp {K : Type*} [CommRing K] (g : PowerSeries K) : PowerSeries K :=
  (PowerSeries.X : PowerSeries K) * d⁄dX g

private theorem coeff_thetaOp {K : Type*} [CommRing K] (g : PowerSeries K) (m : ℕ) :
    PowerSeries.coeff m (thetaOp g) = (m : K) * PowerSeries.coeff m g := by
  cases m with
  | zero => simp [thetaOp]
  | succ m =>
      rw [thetaOp, mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_derivative]
      push_cast; ring

private theorem coeff_iterate_thetaOp {K : Type*} [CommRing K] (g : PowerSeries K) (d m : ℕ) :
    PowerSeries.coeff m (thetaOp^[d] g) = (m : K) ^ d * PowerSeries.coeff m g := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', coeff_thetaOp, ih, pow_succ']
      ring

private theorem iterate_thetaOp_eq_sum {K : Type*} [CommRing K] (f : PowerSeries K) (d : ℕ) :
    thetaOp^[d] f =
      ∑ k ∈ Finset.range (d + 1), (thetaCoeff (K := K) d k : PowerSeries K) * d⁄dX^[k] f := by
  induction d with
  | zero => simp [thetaCoeff]
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih, thetaOp, map_sum, Finset.mul_sum]
      have hstep : ∀ k ∈ Finset.range (d + 1),
          (PowerSeries.X : PowerSeries K) *
            d⁄dX ((thetaCoeff (K := K) d k : PowerSeries K) * d⁄dX^[k] f) =
            ((Polynomial.X * Polynomial.derivative (thetaCoeff (K := K) d k) : K[X]) : PowerSeries K) *
              d⁄dX^[k] f +
            ((Polynomial.X * thetaCoeff (K := K) d k : K[X]) : PowerSeries K) * d⁄dX^[k + 1] f := by
        intro k _
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe,
          ← Function.iterate_succ_apply' d⁄dX k f]
        simp only [Polynomial.coe_mul, Polynomial.coe_X]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      have h1 : (∑ k ∈ Finset.range (d + 1),
            ((Polynomial.X * Polynomial.derivative (thetaCoeff (K := K) d k) : K[X]) : PowerSeries K) *
              d⁄dX^[k] f) =
          ∑ k ∈ Finset.range (d + 2),
            ((Polynomial.X * Polynomial.derivative (thetaCoeff (K := K) d k) : K[X]) : PowerSeries K) *
              d⁄dX^[k] f := by
        conv_rhs =>
          rw [Finset.sum_range_succ, thetaCoeff_gt_eq_zero d (d + 1) (Nat.lt_succ_self d),
            Polynomial.derivative_zero, mul_zero, Polynomial.coe_zero, zero_mul, add_zero]
      have h2 : (∑ k ∈ Finset.range (d + 1),
            ((Polynomial.X * thetaCoeff (K := K) d k : K[X]) : PowerSeries K) * d⁄dX^[k + 1] f) =
          ∑ k ∈ Finset.range (d + 2),
            (((if k = 0 then (0 : K[X]) else Polynomial.X * thetaCoeff (K := K) d (k - 1) : K[X]) :
              PowerSeries K)) * d⁄dX^[k] f := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, Polynomial.coe_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [thetaCoeff, add_mul, Polynomial.coe_add]

-- Polynomial coefficient shift after formal differentiation of a differential operator.
private noncomputable def diffStep {K : Type*} [CommRing K] (P : ℕ → K[X]) (i : ℕ) : K[X] :=
  Polynomial.derivative (P i) + if i = 0 then 0 else P (i - 1)

private theorem iterate_diffStep_top {K : Type*} [CommRing K] (M : ℕ) (P : ℕ → K[X])
    (hvan : ∀ i, M < i → P i = 0) (s : ℕ) :
    (diffStep^[s] P) (M + s) = P M ∧ ∀ i, M + s < i → (diffStep^[s] P) i = 0 := by
  induction s with
  | zero => exact ⟨rfl, hvan⟩
  | succ s ih =>
      obtain ⟨htop, hhi⟩ := ih
      have hstep : diffStep^[s + 1] P = diffStep (diffStep^[s] P) :=
        Function.iterate_succ_apply' diffStep s P
      rw [hstep]
      constructor
      · have hm0 : M + (s + 1) ≠ 0 := by omega
        have hgt : M + s < M + (s + 1) := by omega
        simp only [diffStep, hm0, ↓reduceIte, hhi (M + (s + 1)) hgt, Polynomial.derivative_zero,
          zero_add]
        have hsub : M + (s + 1) - 1 = M + s := by omega
        rw [hsub, htop]
      · intro i hi
        have hi0 : i ≠ 0 := by omega
        have hi1 : M + s < i := by omega
        have hi2 : M + s < i - 1 := by omega
        simp [diffStep, hi0, hhi i hi1, hhi (i - 1) hi2]

private theorem iterate_diffStep_eval {K : Type*} [CommRing K] (f : PowerSeries K) (M : ℕ)
    (P : ℕ → K[X]) (hvan : ∀ i, M < i → P i = 0) (s : ℕ) :
    d⁄dX^[s] (∑ i ∈ Finset.range (M + 1), (P i : PowerSeries K) * d⁄dX^[i] f) =
      ∑ i ∈ Finset.range (M + s + 1), ((diffStep^[s] P) i : PowerSeries K) * d⁄dX^[i] f := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      have hvan_s : ∀ i, M + s < i → (diffStep^[s] P) i = 0 := (iterate_diffStep_top M P hvan s).2
      have hterm : ∀ i ∈ Finset.range (M + s + 1),
          d⁄dX (((diffStep^[s] P) i : PowerSeries K) * d⁄dX^[i] f) =
            ((Polynomial.derivative ((diffStep^[s] P) i) : K[X]) : PowerSeries K) * d⁄dX^[i] f +
            (((diffStep^[s] P) i : K[X]) : PowerSeries K) * d⁄dX^[i + 1] f := by
        intro i _
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe,
          ← Function.iterate_succ_apply' d⁄dX i f]
        rw [Nat.succ_eq_add_one]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 : (∑ i ∈ Finset.range (M + s + 1),
            ((Polynomial.derivative ((diffStep^[s] P) i) : K[X]) : PowerSeries K) * d⁄dX^[i] f) =
          ∑ i ∈ Finset.range (M + (s + 1) + 1),
            ((Polynomial.derivative ((diffStep^[s] P) i) : K[X]) : PowerSeries K) * d⁄dX^[i] f := by
        conv_rhs =>
          rw [show M + (s + 1) + 1 = (M + s + 1) + 1 by omega, Finset.sum_range_succ,
            hvan_s (M + s + 1) (by omega), Polynomial.derivative_zero, Polynomial.coe_zero,
            zero_mul, add_zero]
      have h2 : (∑ i ∈ Finset.range (M + s + 1),
            (((diffStep^[s] P) i : K[X]) : PowerSeries K) * d⁄dX^[i + 1] f) =
          ∑ i ∈ Finset.range (M + (s + 1) + 1),
            (((if i = 0 then (0 : K[X]) else (diffStep^[s] P) (i - 1) : K[X]) :
              PowerSeries K)) * d⁄dX^[i] f := by
        conv_rhs => rw [show M + (s + 1) + 1 = (M + s + 1) + 1 by omega, Finset.sum_range_succ']
        simp only [↓reduceIte, Polynomial.coe_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [h1, h2, ← Finset.sum_add_distrib, Function.iterate_succ_apply']
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [diffStep, Polynomial.coe_add, add_mul]

/-- **Equivalence (`D`-finite power series ↔ `P`-recursive coefficient sequences)** over any
characteristic-`0` field. -/
theorem dfinite_iff_precursive {K : Type*} [Field K] [CharZero K] (f : PowerSeries K) :
    IsDFinitePowerSeries f ↔ IsPRecursiveSeq (fun n => PowerSeries.coeff n f) := by
  classical
  constructor
  · rintro ⟨r, p, hp_ne, hp_eq⟩
    let D : ℕ := Finset.univ.sup (fun i : Fin (r + 1) => (p i).natDegree)
    let S : ℕ := D + r
    let q_all : ℕ → K[X] := fun j =>
      ∑ i : Fin (r + 1), ∑ a ∈ Finset.range (D + 1),
        if D - a + i.val = j then
          Polynomial.C ((p i).coeff a) *
            ∏ t ∈ Finset.range i.val, (Polynomial.X + Polynomial.C (((D - a + 1 + t : ℕ) : K)))
        else 0
    let T : Finset (Fin (r + 1) × ℕ) :=
      (Finset.univ ×ˢ Finset.range (D + 1)).filter (fun x => (p x.1).coeff x.2 ≠ 0)
    have hT_ne : T.Nonempty := by
      have hex_a : ∃ a, (p ⟨r, Nat.lt_succ_self r⟩).coeff a ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hp_ne
        ext a; exact h0 a
      obtain ⟨a, ha⟩ := hex_a
      have ha_le : a ≤ D := by
        have h1 : a ≤ (p ⟨r, Nat.lt_succ_self r⟩).natDegree :=
          Polynomial.le_natDegree_of_ne_zero ha
        exact h1.trans (Finset.le_sup (f := fun i : Fin (r + 1) => (p i).natDegree)
          (Finset.mem_univ (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1))))
      exact ⟨(⟨r, Nat.lt_succ_self r⟩, a), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le)⟩, ha⟩⟩
    let J : Finset ℕ := T.image (fun x => D - x.2 + x.1.val)
    have hJ_ne : J.Nonempty := hT_ne.image _
    let s := J.max' hJ_ne
    have hs_le : s ≤ S := by
      have hmem := Finset.max'_mem J hJ_ne
      simp only [J, Finset.mem_image, T, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hmem
      obtain ⟨x, ⟨⟨_, hx2⟩, _⟩, hx_eq⟩ := hmem
      have hx1 : x.1.val ≤ r := Nat.lt_succ_iff.mp x.1.isLt
      have hx2_le : x.2 ≤ D := Nat.lt_succ_iff.mp hx2
      dsimp only [s, S]
      rw [← hx_eq]
      omega
    have hq_all_hi : ∀ j, s < j → q_all j = 0 := by
      intro j hj
      dsimp only [q_all]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a ha => ?_
      by_cases hcond : D - a + i.val = j
      · have hc0 : (p i).coeff a = 0 := by
          by_contra hne
          have hmemT : (i, a) ∈ T := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, ha⟩, hne⟩
          have hmemJ : j ∈ J := Finset.mem_image.mpr ⟨(i, a), hmemT, hcond⟩
          have hle := Finset.le_max' J j hmemJ
          omega
        simp [hcond, hc0]
      · simp [hcond]
    have hqs_ne : q_all s ≠ 0 := by
      let Ts : Finset (Fin (r + 1) × ℕ) := T.filter (fun x => D - x.2 + x.1.val = s)
      have hTs_ne : Ts.Nonempty := by
        have hmem := Finset.max'_mem J hJ_ne
        simp only [J, Finset.mem_image] at hmem
        obtain ⟨x, hxT, hxs⟩ := hmem
        exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hxs⟩⟩
      let Is : Finset ℕ := Ts.image (fun x => x.1.val)
      have hIs_ne : Is.Nonempty := hTs_ne.image _
      let iMax := Is.max' hIs_ne
      have hiMax_mem := Finset.max'_mem Is hIs_ne
      simp only [Is, Finset.mem_image, Ts, Finset.mem_filter, T, Finset.mem_product,
        Finset.mem_range] at hiMax_mem
      obtain ⟨⟨i_star, a_star⟩, ⟨⟨⟨_, ha_star_lt⟩, hpa_ne⟩, hstar_eq⟩, hi_eq⟩ := hiMax_mem
      have hcoeff_iMax : (q_all s).coeff iMax = (p i_star).coeff a_star := by
        dsimp only [q_all]
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single i_star]
        · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single a_star]
          · simp only [hstar_eq, ↓reduceIte, Polynomial.coeff_C_mul]
            have hprod_deg : (∏ t ∈ Finset.range i_star.val,
                (Polynomial.X + Polynomial.C (((D - a_star + 1 + t : ℕ) : K)))).Monic :=
              Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C _
            have hprod_natDeg : (∏ t ∈ Finset.range i_star.val,
                (Polynomial.X + Polynomial.C (((D - a_star + 1 + t : ℕ) : K)))).natDegree =
                i_star.val := by
              rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C _]
              simp_rw [Polynomial.natDegree_X_add_C]
              simp
            dsimp only [iMax]
            rw [← hi_eq]
            nth_rw 2 [← hprod_natDeg]
            have hlead := hprod_deg.coeff_natDegree
            rw [hlead, mul_one]
          · intro a ha hne
            by_cases hcond : D - a + i_star.val = s
            · have ha_lt : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              have ha_star_le : a_star ≤ D := Nat.lt_succ_iff.mp ha_star_lt
              have heq_sub : D - a + i_star.val = D - a_star + i_star.val :=
                hcond.trans hstar_eq.symm
              exfalso
              exact hne (by omega)
            · simp [hcond]
          · intro ha_not; exact absurd (Finset.mem_range.mpr ha_star_lt) ha_not
        · intro i _ hi_ne
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun a ha => ?_
          by_cases hcond : D - a + i.val = s
          · by_cases hpi0 : (p i).coeff a = 0
            · simp [hcond, hpi0]
            · have hi_mem_Ts : (i, a) ∈ Ts := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, ha⟩, hpi0⟩, hcond⟩
              have hi_le : i.val ≤ iMax :=
                Finset.le_max' Is i.val (Finset.mem_image.mpr ⟨(i, a), hi_mem_Ts, rfl⟩)
              have hi_lt : i.val < iMax := by
                rcases lt_or_eq_of_le hi_le with hlt | heq
                · exact hlt
                · exfalso; exact hi_ne (Fin.ext (heq.trans hi_eq.symm))
              simp only [hcond, ↓reduceIte, Polynomial.coeff_C_mul]
              have hdeg : (∏ t ∈ Finset.range i.val,
                  (Polynomial.X + Polynomial.C (((D - a + 1 + t : ℕ) : K)))).natDegree ≤ i.val := by
                calc (∏ t ∈ Finset.range i.val,
                      (Polynomial.X + Polynomial.C (((D - a + 1 + t : ℕ) : K)))).natDegree
                    ≤ ∑ t ∈ Finset.range i.val,
                        (Polynomial.X + Polynomial.C (((D - a + 1 + t : ℕ) : K))).natDegree :=
                      Polynomial.natDegree_prod_le _ _
                  _ ≤ ∑ _t ∈ Finset.range i.val, 1 := by
                      refine Finset.sum_le_sum fun t _ => ?_
                      exact (Polynomial.natDegree_X_add_C _).le
                  _ = i.val := by simp
              have hzero : (∏ t ∈ Finset.range i.val,
                  (Polynomial.X + Polynomial.C (((D - a + 1 + t : ℕ) : K)))).coeff iMax = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hzero, mul_zero]
          · simp [hcond]
        · intro hi_not; exact absurd (Finset.mem_univ _) hi_not
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff_iMax
      exact hpa_ne hcoeff_iMax.symm
    refine ⟨s, fun j => q_all j.val, hqs_ne, fun n => ?_⟩
    have hcoeff_zero : PowerSeries.coeff (n + D)
        (∑ i : Fin (r + 1), (p i : PowerSeries K) * (d⁄dX^[i.val] f)) = 0 := by
      rw [hp_eq, map_zero]
    rw [map_sum] at hcoeff_zero
    have hasc : ∀ (m i : ℕ), ((m + 1).ascFactorial i : K) =
        ∏ t ∈ Finset.range i, (((m + 1 + t : ℕ) : K)) := by
      intro m i
      induction i with
      | zero => simp
      | succ i ih =>
          rw [Nat.ascFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
          push_cast; ring
    have hterm_eq : ∀ i : Fin (r + 1),
        PowerSeries.coeff (n + D) ((p i : PowerSeries K) * (d⁄dX^[i.val] f)) =
          ∑ a ∈ Finset.range (D + 1),
            ((p i).coeff a * ∏ t ∈ Finset.range i.val,
              (((n + (D - a + 1 + t) : ℕ) : K))) *
              PowerSeries.coeff (n + (D - a + i.val)) f := by
      intro i
      rw [PowerSeries.coeff_mul]
      have hsub : ∀ x ∈ (Finset.antidiagonal (n + D)),
          (p i).coeff x.1 * PowerSeries.coeff x.2 (d⁄dX^[i.val] f) =
            if x.1 ≤ D then
              ((p i).coeff x.1 * ∏ t ∈ Finset.range i.val,
                (((n + (D - x.1 + 1 + t) : ℕ) : K))) *
                PowerSeries.coeff (n + (D - x.1 + i.val)) f
            else 0 := by
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : x.1 ≤ D
        · simp only [hx1, ↓reduceIte]
          have hx2 : x.2 = n + (D - x.1) := by omega
          rw [hx2, PowerSeries.coeff_iterate_derivative, hasc, ← mul_assoc]
          have hadd : n + (D - x.1) + i.val = n + (D - x.1 + i.val) := by omega
          rw [hadd]
          congr 2
          refine Finset.prod_congr rfl fun t _ => ?_
          have hidx : n + (D - x.1) + 1 + t = n + (D - x.1 + 1 + t) := by omega
          rw [hidx]
        · simp only [hx1, ↓reduceIte]
          have hdeg : (p i).natDegree < x.1 := by
            have := Finset.le_sup (f := fun i' : Fin (r + 1) => (p i').natDegree) (Finset.mem_univ i)
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
      rw [Finset.sum_congr rfl fun x hx => by simp only [Polynomial.coeff_coe]; exact hsub x hx]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x1 x2 =>
        if x1 ≤ D then
          ((p i).coeff x1 * ∏ t ∈ Finset.range i.val,
            (((n + (D - x1 + 1 + t) : ℕ) : K))) *
            PowerSeries.coeff (n + (D - x1 + i.val)) f
        else 0) (n + D)]
      have hsub_rng : Finset.range (D + 1) ⊆ Finset.range (n + D + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub_rng]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp [ha_le]
      · intro a _ hnot
        have ha_gt : ¬ (a ≤ D) := by
          simp only [Finset.mem_range] at hnot; omega
        simp [ha_gt]
    have hq_eval : ∀ j : ℕ,
        (q_all j).eval (n : K) * PowerSeries.coeff (n + j) f =
          ∑ i : Fin (r + 1), ∑ a ∈ Finset.range (D + 1),
            if D - a + i.val = j then
              ((p i).coeff a * ∏ t ∈ Finset.range i.val,
                (((n + (D - a + 1 + t) : ℕ) : K))) *
                PowerSeries.coeff (n + (D - a + i.val)) f
            else 0 := by
      intro j
      dsimp only [q_all]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hcond : D - a + i.val = j
      · simp only [hcond, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod]
        have hprod : (∏ t ∈ Finset.range i.val,
            (Polynomial.X + Polynomial.C (((D - a + 1 + t : ℕ) : K))).eval (n : K)) =
            ∏ t ∈ Finset.range i.val, (((n + (D - a + 1 + t) : ℕ) : K)) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          push_cast; ring
        rw [hprod]
      · simp [hcond]
    let term : ℕ → K := fun j => (q_all j).eval (n : K) * PowerSeries.coeff (n + j) f
    have hsum_all : (∑ j : Fin (s + 1), (q_all j.val).eval (n : K) * PowerSeries.coeff (n + j.val) f) =
        ∑ j ∈ Finset.range (S + 1), (q_all j).eval (n : K) * PowerSeries.coeff (n + j) f := by
      change (∑ j : Fin (s + 1), term j.val) = ∑ j ∈ Finset.range (S + 1), term j
      rw [Fin.sum_univ_eq_sum_range term (s + 1)]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hs_le)) ?_
      intro j _ hnot
      have hj_gt : s < j := by simp only [Finset.mem_range] at hnot; omega
      simp [term, hq_all_hi j hj_gt]
    rw [hsum_all]
    simp_rw [hq_eval]
    rw [Finset.sum_comm]
    have hinner : (∑ x : Fin (r + 1), ∑ y ∈ Finset.range (S + 1), ∑ a ∈ Finset.range (D + 1),
          if D - a + x.val = y then
            ((p x).coeff a * ∏ t ∈ Finset.range x.val, (((n + (D - a + 1 + t) : ℕ) : K))) *
              PowerSeries.coeff (n + (D - a + x.val)) f
          else 0) =
        ∑ i : Fin (r + 1), PowerSeries.coeff (n + D) ((p i : PowerSeries K) * d⁄dX^[i.val] f) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hterm_eq i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hmem : D - a + i.val ∈ Finset.range (S + 1) := by
        have hi_le : i.val ≤ r := by omega
        exact Finset.mem_range.mpr (by dsimp only [S]; omega)
      rw [Finset.sum_eq_single (D - a + i.val)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    rw [hinner, hcoeff_zero]
  · rintro ⟨s, q, hqs_ne, hq_eq⟩
    let qtilde : Fin (s + 1) → K[X] := fun j =>
      (q j).comp (Polynomial.X - Polynomial.C (j.val : K))
    have hqtilde_s : qtilde ⟨s, Nat.lt_succ_self s⟩ ≠ 0 := by
      intro h0
      apply hqs_ne
      have hcomp := congrArg (fun p : K[X] => p.comp (Polynomial.X + Polynomial.C (s : K))) h0
      simp only [Polynomial.zero_comp, qtilde, Polynomial.comp_assoc, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right, Polynomial.comp_X] at hcomp
      exact hcomp
    let D : ℕ := Finset.univ.sup (fun j : Fin (s + 1) => (qtilde j).natDegree)
    let Qcoeff : ℕ → K[X] := fun d =>
      ∑ j : Fin (s + 1), Polynomial.C ((qtilde j).coeff d) * Polynomial.X ^ (s - j.val)
    have hQcoeff_hi : ∀ d, D < d → Qcoeff d = 0 := by
      intro d hd
      refine Finset.sum_eq_zero fun j _ => ?_
      have hdeg : (qtilde j).natDegree < d :=
        (Finset.le_sup (Finset.mem_univ j)).trans_lt hd
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    let Dset : Finset ℕ := (Finset.range (D + 1)).filter (fun d => Qcoeff d ≠ 0)
    have hDset_ne : Dset.Nonempty := by
      have hex_d : ∃ d, (qtilde ⟨s, Nat.lt_succ_self s⟩).coeff d ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hqtilde_s
        ext d; exact h0 d
      obtain ⟨d, hd⟩ := hex_d
      have hd_le : d ≤ D := (Polynomial.le_natDegree_of_ne_zero hd).trans
        (Finset.le_sup (f := fun j : Fin (s + 1) => (qtilde j).natDegree)
          (Finset.mem_univ (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1))))
      have hQ0 : Qcoeff d ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : K[X] => p.coeff 0) h0
        simp only [Qcoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single ⟨s, Nat.lt_succ_self s⟩] at hc
        · simp at hc; exact hd hc
        · intro j _ hj
          have hne : s - j.val ≠ 0 := by
            have hjlt : j.val < s + 1 := j.isLt
            intro heq
            apply hj
            exact Fin.ext (by simp; omega)
          simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hQ0⟩⟩
    let d_star := Dset.max' hDset_ne
    have hd_star_ne : Qcoeff d_star ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Dset hDset_ne)).2
    have hQ_hi_star : ∀ d, d_star < d → Qcoeff d = 0 := by
      intro d hd
      by_cases hdD : d ≤ D
      · by_contra hne
        have hmem : d ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
        have hle := Finset.le_max' Dset d hmem
        omega
      · exact hQcoeff_hi d (by omega)
    let L : PowerSeries K :=
      ∑ d ∈ Finset.range (d_star + 1), (Qcoeff d : PowerSeries K) * thetaOp^[d] f
    have hL_hi : ∀ n : ℕ, PowerSeries.coeff (n + s) L = 0 := by
      intro n
      have hL_D : L = ∑ j : Fin (s + 1), (PowerSeries.X : PowerSeries K) ^ (s - j.val) *
          ∑ d ∈ Finset.range (D + 1),
            PowerSeries.C ((qtilde j).coeff d) * thetaOp^[d] f := by
        have hL_ext : L = ∑ d ∈ Finset.range (D + 1),
            (Qcoeff d : PowerSeries K) * thetaOp^[d] f := by
          have hd_star_le : d_star ≤ D :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_filter.mp (Finset.max'_mem Dset hDset_ne)).1)
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd_star_le)) ?_
          intro d _ hnot
          have hd_gt : d_star < d := by simp only [Finset.mem_range] at hnot; omega
          simp [hQ_hi_star d hd_gt]
        rw [hL_ext]
        have hQ_coe : ∀ d, (Qcoeff d : PowerSeries K) =
            ∑ j : Fin (s + 1), PowerSeries.C ((qtilde j).coeff d) *
              (PowerSeries.X : PowerSeries K) ^ (s - j.val) := by
          intro d
          dsimp only [Qcoeff]
          rw [coe_finset_sum_poly]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
        simp_rw [hQ_coe, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      rw [hL_D, map_sum]
      have hterm : ∀ j : Fin (s + 1),
          PowerSeries.coeff (n + s) ((PowerSeries.X : PowerSeries K) ^ (s - j.val) *
            ∑ d ∈ Finset.range (D + 1), PowerSeries.C ((qtilde j).coeff d) * thetaOp^[d] f) =
            (q j).eval (n : K) * PowerSeries.coeff (n + j.val) f := by
        intro j
        have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.isLt
        have hsj : n + s = (n + j.val) + (s - j.val) := by omega
        rw [hsj, mul_comm, PowerSeries.coeff_mul_X_pow]
        simp only [map_sum]
        have hsum_d : (∑ d ∈ Finset.range (D + 1),
            PowerSeries.coeff (n + j.val)
              (PowerSeries.C ((qtilde j).coeff d) * thetaOp^[d] f)) =
            (∑ d ∈ Finset.range (D + 1),
              (qtilde j).coeff d * ((n + j.val : ℕ) : K) ^ d) *
              PowerSeries.coeff (n + j.val) f := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [PowerSeries.coeff_C_mul, coeff_iterate_thetaOp]
          ring
        rw [hsum_d]
        congr 1
        have hdegj : (qtilde j).natDegree + 1 ≤ D + 1 :=
          Nat.succ_le_succ (Finset.le_sup (f := fun j : Fin (s + 1) => (qtilde j).natDegree)
            (Finset.mem_univ j))
        have hpoly : (∑ d ∈ Finset.range (D + 1),
            (qtilde j).coeff d * ((n + j.val : ℕ) : K) ^ d) =
            (qtilde j).eval ((n + j.val : ℕ) : K) := by
          rw [← Finset.sum_subset (Finset.range_mono hdegj)]
          · exact (Polynomial.eval_eq_sum_range (p := qtilde j) ((n + j.val : ℕ) : K)).symm
          · intro d _ hnot
            have hd_gt : (qtilde j).natDegree < d := by
              simp only [Finset.mem_range] at hnot; omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd_gt]
        rw [hpoly]
        simp only [qtilde, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        push_cast; ring_nf
      simp_rw [hterm]
      exact hq_eq n
    have hdL : d⁄dX^[s] L = 0 := by
      ext k
      rw [PowerSeries.coeff_iterate_derivative, hL_hi k, mul_zero, map_zero]
    let P : ℕ → K[X] := fun k =>
      ∑ d ∈ Finset.range (d_star + 1), Qcoeff d * thetaCoeff d k
    have hP_van : ∀ k, d_star < k → P k = 0 := by
      intro k hk
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_le : d ≤ d_star := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [thetaCoeff_gt_eq_zero d k (by omega), mul_zero]
    have hP_top : P d_star = Qcoeff d_star * Polynomial.X ^ d_star := by
      dsimp only [P]
      rw [Finset.sum_range_succ, thetaCoeff_diag]
      have hzero : (∑ d ∈ Finset.range d_star, Qcoeff d * thetaCoeff d d_star) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd_lt : d < d_star := Finset.mem_range.mp hd
        rw [thetaCoeff_gt_eq_zero d d_star hd_lt, mul_zero]
      rw [hzero, zero_add]
    have hL_P : L = ∑ k ∈ Finset.range (d_star + 1), (P k : PowerSeries K) * d⁄dX^[k] f := by
      dsimp only [L]
      simp_rw [iterate_thetaOp_eq_sum, Finset.mul_sum]
      have hext : (∑ d ∈ Finset.range (d_star + 1), ∑ k ∈ Finset.range (d + 1),
            (Qcoeff d : PowerSeries K) * ((thetaCoeff (K := K) d k : PowerSeries K) * d⁄dX^[k] f)) =
          ∑ d ∈ Finset.range (d_star + 1), ∑ k ∈ Finset.range (d_star + 1),
            ((Qcoeff d * thetaCoeff d k : K[X]) : PowerSeries K) * d⁄dX^[k] f := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_le : d ≤ d_star := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd_le))]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Polynomial.coe_mul]; ring
        · intro k _ hnot
          have hk_gt : d < k := by simp only [Finset.mem_range] at hnot; omega
          simp [thetaCoeff_gt_eq_zero d k hk_gt]
      rw [hext, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hPsum : (∑ d ∈ Finset.range (d_star + 1),
            ((Qcoeff d * thetaCoeff d k : K[X]) : PowerSeries K) * d⁄dX^[k] f) =
          (∑ d ∈ Finset.range (d_star + 1), ((Qcoeff d * thetaCoeff d k : K[X]) : PowerSeries K)) *
            d⁄dX^[k] f := by
        rw [Finset.sum_mul]
      rw [hPsum]
      congr 1
      dsimp only [P]
      exact (coe_finset_sum_poly (Finset.range (d_star + 1)) (fun d => Qcoeff d * thetaCoeff d k)).symm
    rw [hL_P, iterate_diffStep_eval f d_star P hP_van s] at hdL
    refine ⟨d_star + s, fun i => (diffStep^[s] P) i.val, ?_, ?_⟩
    · have htop := (iterate_diffStep_top d_star P hP_van s).1
      dsimp only
      rw [htop, hP_top]
      exact mul_ne_zero hd_star_ne (pow_ne_zero d_star Polynomial.X_ne_zero)
    · let gterm : ℕ → PowerSeries K := fun i => ((diffStep^[s] P) i : PowerSeries K) * d⁄dX^[i] f
      change ∑ i : Fin (d_star + s + 1), gterm i.val = 0
      rw [Fin.sum_univ_eq_sum_range gterm (d_star + s + 1)]
      exact hdL

/-- The factorial sequence `n ↦ n!` embedded in a ring `K`. -/
def factorialSeq (K : Type*) [CommRing K] (n : ℕ) : K := (Nat.factorial n : K)

/-- The formal exponential-type generating function `∑_{n ≥ 0} n! X^n`. -/
noncomputable def expGenFun (K : Type*) [CommRing K] : PowerSeries K :=
  PowerSeries.mk (factorialSeq K)

/-- `factorialSeq K` is `P`-recursive via `(n + 1) * n! - (n + 1)! = 0`. -/
theorem factorialSeq_isPRecursive (K : Type*) [CommRing K] [Nontrivial K] :
    IsPRecursiveSeq (factorialSeq K) := by
  refine ⟨1, Fin.snoc (α := fun _ => K[X]) (fun _ : Fin 1 => Polynomial.X + 1) (-1), ?_, fun n => ?_⟩
  · change Fin.snoc (α := fun _ => K[X])
      (fun _ : Fin 1 => Polynomial.X + 1) (-1) (Fin.last 1) ≠ 0
    rw [Fin.snoc_last]; simp
  · rw [Fin.sum_univ_two]
    have h0 : Fin.snoc (α := fun _ => K[X]) (fun _ : Fin 1 => Polynomial.X + 1) (-1) (0 : Fin 2) =
        Polynomial.X + 1 := rfl
    have h1 : Fin.snoc (α := fun _ => K[X]) (fun _ : Fin 1 => Polynomial.X + 1) (-1) (1 : Fin 2) =
        -1 :=
      Fin.snoc_last (α := fun _ => K[X]) _ _
    simp only [Fin.val_zero, add_zero, Fin.val_one, h0, h1, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_neg, factorialSeq, Nat.factorial_succ]
    push_cast; ring

/-- `expGenFun K` is `D`-finite over every characteristic-`0` field. -/
theorem expGenFun_isDFinite (K : Type*) [Field K] [CharZero K] :
    IsDFinitePowerSeries (expGenFun K) := by
  rw [dfinite_iff_precursive]
  simpa [expGenFun] using factorialSeq_isPRecursive K

/-- Over `ℚ`, `n ↦ n!` is not `C`-finite: it outgrows every bounded linear combination of shifted
factorials, strictly separating `IsCFiniteSeq ⊊ IsPRecursiveSeq` and
`IsRationalPowerSeries ⊊ IsDFinitePowerSeries`. -/
theorem factorial_isPRecursive_not_cfinite :
    IsPRecursiveSeq (factorialSeq ℚ) ∧
    ¬ IsCFiniteSeq (factorialSeq ℚ) ∧
    IsDFinitePowerSeries (expGenFun ℚ) ∧
    ¬ IsRationalPowerSeries (expGenFun ℚ) := by
  have hP : IsPRecursiveSeq (factorialSeq ℚ) := factorialSeq_isPRecursive ℚ
  have hDF : IsDFinitePowerSeries (expGenFun ℚ) := expGenFun_isDFinite ℚ
  have hnotC : ¬ IsCFiniteSeq (factorialSeq ℚ) := by
    rintro ⟨d, c, hc⟩
    cases d with
    | zero =>
        have h0 := hc 0
        simp [factorialSeq] at h0
    | succ d =>
        obtain ⟨B, hB⟩ := exists_nat_gt (∑ i : Fin (d + 1), |c i|)
        have hn := hc B
        simp only [factorialSeq] at hn
        have hbound : (Nat.factorial (B + (d + 1)) : ℚ) ≤
            (∑ i : Fin (d + 1), |c i|) * (Nat.factorial (B + d) : ℚ) := by
          rw [hn]
          calc ∑ i : Fin (d + 1), c i * (Nat.factorial (B + i.val) : ℚ)
              ≤ ∑ i : Fin (d + 1), |c i * (Nat.factorial (B + i.val) : ℚ)| :=
                Finset.sum_le_sum fun i _ => le_abs_self _
            _ = ∑ i : Fin (d + 1), |c i| * (Nat.factorial (B + i.val) : ℚ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [abs_mul]
                congr 1
                exact abs_of_nonneg (Nat.cast_nonneg _)
            _ ≤ ∑ i : Fin (d + 1), |c i| * (Nat.factorial (B + d) : ℚ) := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact_mod_cast Nat.factorial_le (by have := i.isLt; omega)
            _ = (∑ i : Fin (d + 1), |c i|) * (Nat.factorial (B + d) : ℚ) :=
                (Finset.sum_mul _ _ _).symm
        have hpos : (0 : ℚ) < (Nat.factorial (B + d) : ℚ) := by
          exact_mod_cast Nat.factorial_pos (B + d)
        have hsucc : (Nat.factorial (B + (d + 1)) : ℚ) =
            ((B + d + 1 : ℕ) : ℚ) * (Nat.factorial (B + d) : ℚ) := by
          rw [show B + (d + 1) = (B + d) + 1 by omega, Nat.factorial_succ]
          push_cast; ring
        rw [hsucc] at hbound
        have hle_B : ((B + d + 1 : ℕ) : ℚ) ≤ ∑ i : Fin (d + 1), |c i| :=
          le_of_mul_le_mul_right hbound hpos
        have hB' : ((B : ℚ)) < ((B + d + 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : B < B + d + 1)
        linarith
  have hnotRat : ¬ IsRationalPowerSeries (expGenFun ℚ) := by
    intro hrat
    apply hnotC
    have hcoeff : IsCFiniteSeq (factorialSeq ℚ) :=
      (isCFiniteSeq_iff_rationalPowerSeries (factorialSeq ℚ)).mpr hrat
    exact hcoeff
  exact ⟨hP, hnotC, hDF, hnotRat⟩

/-! ## Section 3: Catalan Generating Function & Flajolet–Sedgewick Growth Bounds -/

/-- The Catalan generating function `∑_{n ≥ 0} C_n X^n` lifted from `PowerSeries.catalanSeries`
to any ring `K`. -/
noncomputable def catalanPowerSeries (K : Type*) [CommRing K] : PowerSeries K :=
  PowerSeries.mk (fun n => (catalan n : K))

/-- Coefficient extraction for `catalanPowerSeries K`. -/
@[simp] theorem catalanPowerSeries_coeff {K : Type*} [CommRing K] (n : ℕ) :
    PowerSeries.coeff n (catalanPowerSeries K) = (catalan n : K) := by
  simp [catalanPowerSeries]

/-- Functional equation `X * C(X)^2 - C(X) + 1 = 0` for the Catalan generating function, proving it
is algebraic of degree `2`. -/
theorem catalanPowerSeries_sq_eq (K : Type*) [CommRing K] :
    (PowerSeries.X : PowerSeries K) * (catalanPowerSeries K) ^ 2 - catalanPowerSeries K + 1 = 0 := by
  have hnat : PowerSeries.catalanSeries ^ 2 * PowerSeries.X + 1 = PowerSeries.catalanSeries :=
    PowerSeries.catalanSeries_sq_mul_X_add_one
  have h1 : (PowerSeries.X : PowerSeries K) * (catalanPowerSeries K) ^ 2 + 1 =
      catalanPowerSeries K := by
    ext n
    have hn : PowerSeries.coeff n (PowerSeries.catalanSeries ^ 2 * PowerSeries.X + 1) =
        PowerSeries.coeff n PowerSeries.catalanSeries := congrArg (PowerSeries.coeff n) hnat
    cases n with
    | zero =>
        simp [catalanPowerSeries]
    | succ n =>
        rw [PowerSeries.catalanSeries_coeff, map_add, PowerSeries.coeff_one,
          ite_eq_right n.succ_ne_zero, add_zero, PowerSeries.coeff_succ_mul_X, sq,
          PowerSeries.coeff_mul] at hn
        simp only [PowerSeries.catalanSeries_coeff] at hn
        have hnK : (∑ x ∈ Finset.antidiagonal n, (catalan x.1 : K) * (catalan x.2 : K)) =
            (catalan (n + 1) : K) := by
          simpa [Nat.cast_sum, Nat.cast_mul] using congrArg (fun m : ℕ => (m : K)) hn
        rw [map_add, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, add_zero, mul_comm,
          PowerSeries.coeff_succ_mul_X, sq]
        simpa [PowerSeries.coeff_mul, catalanPowerSeries_coeff, Nat.cast_sum,
          Nat.cast_mul] using hnK
  calc (PowerSeries.X : PowerSeries K) * (catalanPowerSeries K) ^ 2 - catalanPowerSeries K + 1
      = ((PowerSeries.X : PowerSeries K) * (catalanPowerSeries K) ^ 2 + 1) -
          catalanPowerSeries K := by ring
    _ = catalanPowerSeries K - catalanPowerSeries K := by rw [h1]
    _ = 0 := sub_self _

/-- `catalanPowerSeries K` is an algebraic formal power series over every nontrivial ring `K`. -/
theorem catalanPowerSeries_isAlgebraic (K : Type*) [CommRing K] [Nontrivial K] :
    IsAlgebraicPowerSeries (catalanPowerSeries K) := by
  let p : Fin 3 → K[X] := Fin.cases 1 (Fin.cases (-1) (fun _ => Polynomial.X))
  have hp2 : p ⟨2, by decide⟩ = Polynomial.X := rfl
  refine ⟨2, p, by rw [hp2]; exact Polynomial.X_ne_zero, ?_⟩
  rw [Fin.sum_univ_three]
  have hp0 : p 0 = 1 := rfl
  have hp1 : p 1 = -1 := rfl
  have hp2' : p 2 = Polynomial.X := rfl
  rw [hp0, hp1, hp2']
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    Polynomial.coe_one, Polynomial.coe_neg, Polynomial.coe_X]
  have heq := catalanPowerSeries_sq_eq K
  calc (1 : PowerSeries K) + (-1 : PowerSeries K) * catalanPowerSeries K +
        (PowerSeries.X : PowerSeries K) * catalanPowerSeries K ^ 2
      = (PowerSeries.X : PowerSeries K) * catalanPowerSeries K ^ 2 - catalanPowerSeries K + 1 := by
        ring
    _ = 0 := heq

/-- Explicit first-order inhomogeneous ODE for the Catalan generating function:
`X * (1 - 4*X) * C' + (1 - 2*X) * C = 1`. -/
theorem catalanPowerSeries_ode_inhomog (K : Type*) [CommRing K] :
    (PowerSeries.X : PowerSeries K) * (1 - 4 * PowerSeries.X) * d⁄dX (catalanPowerSeries K) +
      (1 - 2 * PowerSeries.X) * catalanPowerSeries K = 1 := by
  set C := catalanPowerSeries K
  set X : PowerSeries K := PowerSeries.X
  have hfunc : X * C ^ 2 + 1 = C := by
    have h := catalanPowerSeries_sq_eq K
    linear_combination h
  have hXC2 : X * C ^ 2 = C - 1 := by linear_combination hfunc
  have hderiv : C ^ 2 + X * (2 * C * d⁄dX C) = d⁄dX C := by
    have hd := congrArg d⁄dX hfunc
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_X,
      PowerSeries.derivative_one, add_zero, PowerSeries.derivative_pow] at hd
    linear_combination hd
  have h1 : (1 - 2 * X * C) * d⁄dX C = C ^ 2 := by
    linear_combination -hderiv
  have hsq : (1 - 2 * X * C) ^ 2 = 1 - 4 * X := by
    calc (1 - 2 * X * C) ^ 2 = 1 - 4 * X * C + 4 * X * (X * C ^ 2) := by ring
      _ = 1 - 4 * X * C + 4 * X * (C - 1) := by rw [hXC2]
      _ = 1 - 4 * X := by ring
  calc X * (1 - 4 * X) * d⁄dX C + (1 - 2 * X) * C
      = X * (1 - 2 * X * C) * ((1 - 2 * X * C) * d⁄dX C) + (1 - 2 * X) * C := by
          rw [← hsq]; ring
    _ = (X * C ^ 2) * (1 - 2 * X * C) + (1 - 2 * X) * C := by rw [h1]; ring
    _ = (C - 1) * (1 - 2 * X * C) + (1 - 2 * X) * C := by rw [hXC2]
    _ = 2 * C - 2 * (X * C ^ 2) - 1 := by ring
    _ = 2 * C - 2 * (C - 1) - 1 := by rw [hXC2]
    _ = 1 := by ring

/-- Explicit second-order homogeneous `D`-finite ODE for `catalanPowerSeries K`:
`X * (1 - 4*X) * C'' + (2 - 10*X) * C' - 2 * C = 0`. -/
theorem catalanPowerSeries_isDFinite (K : Type*) [CommRing K] [Nontrivial K] :
    IsDFinitePowerSeries (catalanPowerSeries K) := by
  set C := catalanPowerSeries K
  have hinhom := catalanPowerSeries_ode_inhomog K
  have hd := congrArg d⁄dX hinhom
  have hd2 : d⁄dX (d⁄dX C) = d⁄dX^[2] C := rfl
  have hC_ofNat : ∀ m : ℕ, ((m : ℕ) : PowerSeries K) = PowerSeries.C (m : K) :=
    fun m => (map_natCast (PowerSeries.C : K →+* PowerSeries K) m).symm
  have h4 : (4 : PowerSeries K) = PowerSeries.C 4 := by simpa using hC_ofNat 4
  have h2 : (2 : PowerSeries K) = PowerSeries.C 2 := by simpa using hC_ofNat 2
  have h10 : (10 : PowerSeries K) = PowerSeries.C 10 := by simpa using hC_ofNat 10
  have hp1_coe : (PowerSeries.X : PowerSeries K) * (1 - 4 * PowerSeries.X) =
      ((Polynomial.X * (1 - Polynomial.C 4 * Polynomial.X) : K[X]) : PowerSeries K) := by
    simp [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X, h4]
  have hp2_coe : (1 - 2 * (PowerSeries.X : PowerSeries K)) =
      ((1 - Polynomial.C 2 * Polynomial.X : K[X]) : PowerSeries K) := by
    simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, h2]
  have hp1 : d⁄dX ((PowerSeries.X : PowerSeries K) * (1 - 4 * PowerSeries.X)) =
      1 - 8 * (PowerSeries.X : PowerSeries K) := by
    rw [hp1_coe, PowerSeries.derivative_coe, Polynomial.derivative_mul, Polynomial.derivative_X,
      one_mul, Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_mul,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rw [← h4]
    ring
  have hp2 : d⁄dX (1 - 2 * (PowerSeries.X : PowerSeries K)) = (-2 : PowerSeries K) := by
    rw [hp2_coe, PowerSeries.derivative_coe, Polynomial.derivative_sub, Polynomial.derivative_one,
      zero_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one]
    simp only [Polynomial.coe_neg, Polynomial.coe_C, ← h2]
  have hdA : d⁄dX ((PowerSeries.X : PowerSeries K) * (1 - 4 * PowerSeries.X) * d⁄dX C) =
      (PowerSeries.X : PowerSeries K) * (1 - 4 * PowerSeries.X) * d⁄dX^[2] C +
        (1 - 8 * (PowerSeries.X : PowerSeries K)) * d⁄dX C := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp1, hd2]
    ring
  have hdB : d⁄dX ((1 - 2 * (PowerSeries.X : PowerSeries K)) * C) =
      (1 - 2 * (PowerSeries.X : PowerSeries K)) * d⁄dX C - 2 * C := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp2]
    ring
  rw [map_add] at hd
  change d⁄dX ((PowerSeries.X : PowerSeries K) * (1 - 4 * PowerSeries.X) * d⁄dX C) +
      d⁄dX ((1 - 2 * (PowerSeries.X : PowerSeries K)) * C) = d⁄dX 1 at hd
  rw [hdA, hdB, PowerSeries.derivative_one] at hd
  let p : Fin 3 → K[X] :=
    Fin.cases (-Polynomial.C 2 : K[X]) (Fin.cases (Polynomial.C 2 - Polynomial.C 10 * Polynomial.X)
      (fun _ => Polynomial.X * (1 - Polynomial.C 4 * Polynomial.X)))
  have hp2_top : p ⟨2, by decide⟩ = Polynomial.X * (1 - Polynomial.C 4 * Polynomial.X) := rfl
  refine ⟨2, p, ?_, ?_⟩
  · intro h0
    rw [hp2_top] at h0
    have hc := congrArg (fun q : K[X] => q.coeff 1) h0
    simp at hc
  · rw [Fin.sum_univ_three]
    have hp0 : p 0 = -Polynomial.C 2 := rfl
    have hp1' : p 1 = Polynomial.C 2 - Polynomial.C 10 * Polynomial.X := rfl
    have hp2' : p 2 = Polynomial.X * (1 - Polynomial.C 4 * Polynomial.X) := rfl
    rw [hp0, hp1', hp2']
    simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_one, Function.iterate_one,
      Fin.val_two, Polynomial.coe_neg, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_one, Polynomial.coe_C,
      ← h2, ← h10, ← h4]
    linear_combination hd

/-- Exact first-order `P`-recurrence for the Catalan numbers:
`(n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n`. -/
theorem catalan_precursive_exact (n : ℕ) :
    (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := Nat.succ_mul_centralBinom_succ n
  have h3 := succ_mul_catalan_eq_centralBinom n
  have hmul : (n + 1) * ((n + 2) * catalan (n + 1)) =
      (n + 1) * ((4 * n + 2) * catalan n) := by
    calc (n + 1) * ((n + 2) * catalan (n + 1))
        = (n + 1) * (n + 1).centralBinom := by rw [← h1]
      _ = 2 * (2 * n + 1) * n.centralBinom := h2
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [h3]
      _ = (n + 1) * ((4 * n + 2) * catalan n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul

/-- **Flajolet–Sedgewick Analytic Combinatorics (`2009`) polynomial-factor exponential bounds**
for the Catalan numbers (`4^n / (n + 1)^2 ≤ C_n ≤ 4^n`): proved directly over `ℕ` from the exact
`P`-recurrence and central binomial coefficient. -/
theorem catalan_flajolet_sedgewick_bounds (n : ℕ) :
    4 ^ n ≤ (n + 1) ^ 2 * catalan n ∧ catalan n ≤ 4 ^ n := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
        have hrec := catalan_precursive_exact n
        have hpos : 0 < (n + 1) ^ 2 := pow_pos (Nat.succ_pos n) 2
        have hstep : (n + 1) ^ 2 * 4 ^ (n + 1) ≤ (n + 1) ^ 2 * ((n + 2) ^ 2 * catalan (n + 1)) := by
          have h1 : (n + 1) ^ 2 * ((n + 2) ^ 2 * catalan (n + 1)) =
              (n + 2) * (4 * n + 2) * ((n + 1) ^ 2 * catalan n) := by
            calc (n + 1) ^ 2 * ((n + 2) ^ 2 * catalan (n + 1))
                = (n + 1) ^ 2 * (n + 2) * ((n + 2) * catalan (n + 1)) := by ring
              _ = (n + 1) ^ 2 * (n + 2) * ((4 * n + 2) * catalan n) := by rw [hrec]
              _ = (n + 2) * (4 * n + 2) * ((n + 1) ^ 2 * catalan n) := by ring
          have h2 : 4 * (n + 1) ^ 2 ≤ (n + 2) * (4 * n + 2) := by nlinarith
          calc (n + 1) ^ 2 * 4 ^ (n + 1)
              = 4 * (n + 1) ^ 2 * 4 ^ n := by rw [pow_succ']; ring
            _ ≤ (n + 2) * (4 * n + 2) * 4 ^ n := Nat.mul_le_mul_right _ h2
            _ ≤ (n + 2) * (4 * n + 2) * ((n + 1) ^ 2 * catalan n) :=
                Nat.mul_le_mul_left _ ih
            _ = (n + 1) ^ 2 * ((n + 2) ^ 2 * catalan (n + 1)) := h1.symm
        exact Nat.le_of_mul_le_mul_left hstep hpos
  · have hcb := succ_mul_catalan_eq_centralBinom n
    have hsum : n.centralBinom ≤ (1 + 1) ^ (2 * n) := by
      rw [Nat.centralBinom_eq_two_mul_choose, add_pow]
      have hle : n ≤ 2 * n := by omega
      have hmem : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun m => (2 * n).choose m * 1 ^ m * 1 ^ (2 * n - m))
        (fun m _ => Nat.zero_le _) hmem
      simpa using hsingle
    have hpow : (1 + 1) ^ (2 * n) = 4 ^ n := by
      calc (1 + 1) ^ (2 * n) = (2 ^ 2) ^ n := by norm_num [pow_mul]
        _ = 4 ^ n := by norm_num
    have hle1 : catalan n ≤ (n + 1) * catalan n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    omega

/-! ## Section 4: Unary `O(√n)` Baby-Step Giant-Step Evaluation vs. Binary-Input Wall -/

/-- A first-order polynomial-matrix linear recurrence `v_{k+1} = M(k) * v_k` over `K[X]`, modeling
numerator transitions of `P`-recursive / `D`-finite sequences (Bostan–Gaudry–Schost `'07`). -/
structure PolyMatrixRecurrence (K : Type*) [CommRing K] (d : ℕ) where
  -- Symbolic transition matrix `M(x) ∈ (K[X])^{d × d}`.
  mat : Matrix (Fin d) (Fin d) K[X]
  -- Nonzero denominator polynomial `q(x) ∈ K[X]` clearing rational-function coefficients.
  denom : K[X]

/-- Evaluates a matrix of polynomials at scalar `x : K`. -/
def evalMatPoly {K : Type*} [CommRing K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K[X]) (x : K) :
    Matrix (Fin d) (Fin d) K :=
  M.map (fun p => p.eval x)

/-- `evalMatPoly` is multiplicative over matrix multiplication. -/
theorem evalMatPoly_mul {K : Type*} [CommRing K] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) K[X]) (x : K) :
    evalMatPoly (A * B) x = evalMatPoly A x * evalMatPoly B x := by
  ext i j
  simp [evalMatPoly, Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]

/-- Evaluates the recurrence transition matrix at integer index `k : ℕ`. -/
def PolyMatrixRecurrence.evalMatAt {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (k : ℕ) : Matrix (Fin d) (Fin d) K :=
  evalMatPoly R.mat (k : K)

/-- Contiguous matrix product `M(lo + len - 1) ⋯ M(lo)` of length `len` starting at index `lo`. -/
def recRangeProd {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (lo : ℕ) : ℕ → Matrix (Fin d) (Fin d) K
  | 0 => 1
  | len + 1 => R.evalMatAt (lo + len) * recRangeProd R lo len

/-- Splitting property for contiguous transition matrix products (`len = a + b`). -/
theorem recRangeProd_add {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (lo a b : ℕ) :
    recRangeProd R lo (a + b) = recRangeProd R (lo + a) b * recRangeProd R lo a := by
  induction b with
  | zero => simp [recRangeProd]
  | succ b ih =>
      rw [← Nat.add_assoc, recRangeProd, ih, recRangeProd, Matrix.mul_assoc, Nat.add_assoc]

/-- Symbolic baby-step polynomial matrix product `∏_{t < s} M(X + t)` over `K[X]`. -/
noncomputable def recPolyProd {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) : ℕ → Matrix (Fin d) (Fin d) K[X]
  | 0 => 1
  | s + 1 =>
      (R.mat.map (fun p => p.comp (Polynomial.X + Polynomial.C (s : K)))) * recPolyProd R s

/-- Evaluating `recPolyProd R s` at integer index `lo` agrees with `recRangeProd R lo s`. -/
theorem evalMatPoly_recPolyProd {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (s lo : ℕ) :
    evalMatPoly (recPolyProd R s) (lo : K) = recRangeProd R lo s := by
  induction s with
  | zero =>
      ext i j
      simp [recPolyProd, recRangeProd, evalMatPoly, Matrix.one_apply]
      split_ifs <;> simp
  | succ s ih =>
      rw [recPolyProd, evalMatPoly_mul, ih, recRangeProd]
      congr 1
      ext i j
      simp only [evalMatPoly, PolyMatrixRecurrence.evalMatAt, Matrix.map_apply,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; ring_nf

/-- Giant-step product `∏_{j < m} (recPolyProd R s)(j * s)` evaluated at the `m` arithmetic-
progression points `0, s, …, (m - 1) s`. -/
noncomputable def bsgsGiantProd {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (s : ℕ) : ℕ → Matrix (Fin d) (Fin d) K
  | 0 => 1
  | m + 1 => evalMatPoly (recPolyProd R s) ((m * s : ℕ) : K) * bsgsGiantProd R s m

/-- Full baby-step giant-step product combining `m` giant steps of stride `s` and `rem` trailing
steps. -/
noncomputable def bsgsRecProd {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (s m rem : ℕ) : Matrix (Fin d) (Fin d) K :=
  recRangeProd R (m * s) rem * bsgsGiantProd R s m

/-- **Correctness of Baby-Step Giant-Step chunking** for arbitrary `s, m, rem : ℕ`. -/
theorem bsgsRecProd_eq_recRangeProd {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (s m rem : ℕ) :
    bsgsRecProd R s m rem = recRangeProd R 0 (m * s + rem) := by
  have hgiant : ∀ m' : ℕ, bsgsGiantProd R s m' = recRangeProd R 0 (m' * s) := by
    intro m'
    induction m' with
    | zero => simp [bsgsGiantProd, recRangeProd]
    | succ m' ih =>
        rw [bsgsGiantProd, ih, evalMatPoly_recPolyProd, Nat.succ_mul, recRangeProd_add, zero_add]
  rw [bsgsRecProd, hgiant m]
  have hz : recRangeProd R 0 (m * s + rem) =
      recRangeProd R (0 + m * s) rem * recRangeProd R 0 (m * s) :=
    recRangeProd_add R 0 (m * s) rem
  simpa [zero_add] using hz.symm

/-- Total number of giant-step block evaluations plus remainder step evaluations. -/
def bgsEvalCount (m rem : ℕ) : ℕ := m + rem

/-- **`BGS '07` (`O(√N)` `[unary complexity bound]`):** choosing stride `s = Nat.sqrt N + 1` splits
`recRangeProd R 0 N` into exact BSGS form using at most `2 * Nat.sqrt N` giant+remainder evaluations
and baby-step block size `≤ Nat.sqrt N + 1`. -/
theorem bgs_unary_sqrt_ops_bound {K : Type*} [CommRing K] {d : ℕ}
    (R : PolyMatrixRecurrence K d) (N : ℕ) :
    let s := Nat.sqrt N + 1
    let m := N / s
    let rem := N % s
    bsgsRecProd R s m rem = recRangeProd R 0 N ∧
      bgsEvalCount m rem ≤ 2 * Nat.sqrt N := by
  intro s m rem
  constructor
  · rw [bsgsRecProd_eq_recRangeProd, Nat.mul_comm m s, Nat.div_add_mod N s]
  · have hm : m ≤ Nat.sqrt N := by
      dsimp only [m, s]
      by_cases hm0 : N / (Nat.sqrt N + 1) ≤ Nat.sqrt N
      · exact hm0
      · exfalso
        have hgt : Nat.sqrt N + 1 ≤ N / (Nat.sqrt N + 1) := by omega
        have hmul := Nat.mul_le_mul_right (Nat.sqrt N + 1) hgt
        have hdiv : N / (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ N := Nat.div_mul_le_self N _
        have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := by
          simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt' N
        omega
    have hrem : rem ≤ Nat.sqrt N := by
      have hlt : rem < s := Nat.mod_lt N (Nat.succ_pos _)
      dsimp only [s] at hlt; omega
    dsimp only [bgsEvalCount]; omega

/-- Binary bit-length `⌊log₂ N⌋ + 1` of an integer `N`. -/
def binLen (N : ℕ) : ℕ := Nat.log2 N + 1

/-- **Binary-Input Wall:** for every `N ≥ 1`, `Nat.sqrt N ≥ 2 ^ ((binLen N - 1) / 2)`, so
the `O(√N)` unary Bostan–Gaudry–Schost evaluation bound grows exponentially (`2^{Ω(log N)}`) in
binary bit-length and outgrows every polynomial `C * (binLen N)^d`. -/
theorem bgs_unary_sqrt_is_exp_in_binary_length :
    (∀ N : ℕ, 1 ≤ N → 2 ^ ((binLen N - 1) / 2) ≤ Nat.sqrt N) ∧
    (∀ d C : ℕ, ∃ N : ℕ, 1 ≤ N ∧ C * (binLen N) ^ d < Nat.sqrt N) := by
  have hexp : ∀ N : ℕ, 1 ≤ N → 2 ^ ((binLen N - 1) / 2) ≤ Nat.sqrt N := by
    intro N hN
    refine Nat.le_sqrt.mpr ?_
    have h1 : 2 ^ ((binLen N - 1) / 2) * 2 ^ ((binLen N - 1) / 2) =
        2 ^ (2 * ((binLen N - 1) / 2)) := by
      rw [← pow_add, two_mul]
    have h2 : 2 * ((binLen N - 1) / 2) ≤ Nat.log2 N := by
      simp only [binLen, Nat.add_sub_cancel]; omega
    have h3 : 2 ^ (2 * ((binLen N - 1) / 2)) ≤ 2 ^ (Nat.log2 N) :=
      Nat.pow_le_pow_right (by decide) h2
    have h4 : 2 ^ (Nat.log2 N) ≤ N := Nat.log2_self_le (by omega)
    omega
  refine ⟨hexp, fun d C => ?_⟩
  have hsq : ∀ x : ℕ, 5 ≤ x → x ^ 2 < 2 ^ x := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
        have h2x : 2 * x + 1 < x ^ 2 := by nlinarith
        have h2p : 2 * x + 1 < 2 ^ x := lt_trans h2x ih
        calc (x + 1) ^ 2 = x ^ 2 + (2 * x + 1) := by ring
          _ < 2 ^ x + (2 * x + 1) := Nat.add_lt_add_right ih (2 * x + 1)
          _ < 2 ^ x + 2 ^ x := Nat.add_lt_add_left h2p (2 ^ x)
          _ = 2 ^ (x + 1) := by rw [pow_succ']; ring
  let B : ℕ := max (C + 1) (2 * (d + 1) + 1)
  let t : ℕ := max 5 (B + 2)
  have ht5 : 5 ≤ t := le_max_left _ _
  have htB : B + 2 ≤ t := le_max_right _ _
  have hBt : B * (t + 1) < 2 ^ t := by
    have h1 : B * (t + 1) ≤ (t - 2) * (t + 1) := Nat.mul_le_mul_right _ (by omega)
    have htm2 : t - 2 + 2 = t := Nat.sub_add_cancel (by omega)
    have h2 : (t - 2) * (t + 1) < t ^ 2 := by nlinarith
    exact lt_of_le_of_lt h1 (lt_trans h2 (hsq t ht5))
  have hC_lt : C < 2 ^ t := by
    have hCB : C < B := by dsimp only [B]; omega
    have hB1 : B ≤ B * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    omega
  let m : ℕ := t * (d + 1)
  have hm_lt : 2 * m + 1 < 2 ^ t := by
    have h1 : 2 * m + 1 ≤ (2 * (d + 1) + 1) * (t + 1) := by
      dsimp only [m]
      nlinarith
    have h2 : (2 * (d + 1) + 1) * (t + 1) ≤ B * (t + 1) :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    omega
  have hm_pow : C * (2 * m + 1) ^ d < 2 ^ m := by
    have hpow_le : (2 * m + 1) ^ d ≤ (2 ^ t) ^ d := Nat.pow_le_pow_left hm_lt.le d
    calc C * (2 * m + 1) ^ d
        ≤ C * (2 ^ t) ^ d := Nat.mul_le_mul_left _ hpow_le
      _ < 2 ^ t * (2 ^ t) ^ d :=
          Nat.mul_lt_mul_of_pos_right hC_lt (pow_pos (pow_pos (by decide) t) d)
      _ = (2 ^ t) ^ (d + 1) := by rw [pow_succ']
      _ = 2 ^ m := by dsimp only [m]; rw [← pow_mul]
  let N : ℕ := 2 ^ (2 * m)
  refine ⟨N, Nat.one_le_pow _ _ (by decide), ?_⟩
  have hlog : Nat.log2 N = 2 * m := Nat.log2_two_pow
  have hbin : binLen N = 2 * m + 1 := by simp [binLen, hlog]
  have hsqrt : Nat.sqrt N = 2 ^ m := by
    have heq : N = 2 ^ m * 2 ^ m := by
      dsimp only [N]; rw [← pow_add, two_mul]
    rw [heq, Nat.sqrt_eq]
  rw [hbin, hsqrt]
  exact hm_pow

/-- **`Shamir '79` (`doi:10.1016/0020-0190(79)90087-5`):** for primes `p < q` and `N = p * q`,
`gcd(k! mod N, N)` is `1` for `k < p`, `p` for `p ≤ k < q`, and `N` for `q ≤ k`. -/
theorem shamir79_factorial_mod_threshold {p q k : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q) :
    (k < p → Nat.gcd (Nat.factorial k % (p * q)) (p * q) = 1) ∧
    (p ≤ k → k < q → Nat.gcd (Nat.factorial k % (p * q)) (p * q) = p) ∧
    (q ≤ k → Nat.gcd (Nat.factorial k % (p * q)) (p * q) = p * q) := by
  have hgcd_eq : Nat.gcd (Nat.factorial k % (p * q)) (p * q) =
      Nat.gcd (p * q) (Nat.factorial k) :=
    (Nat.gcd_rec (p * q) (Nat.factorial k)).symm
  rw [hgcd_eq]
  have hcop : Nat.Coprime p q :=
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.Prime.pos hp) hpq)).symm
  refine ⟨fun hk => ?_, fun hpk hkq => ?_, fun hqk => ?_⟩
  · have hp_ndvd : ¬ (p ∣ Nat.factorial k) := by rw [Nat.Prime.dvd_factorial hp]; omega
    have hq_ndvd : ¬ (q ∣ Nat.factorial k) := by rw [Nat.Prime.dvd_factorial hq]; omega
    have hc_p : Nat.Coprime p (Nat.factorial k) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr hp_ndvd
    have hc_q : Nat.Coprime q (Nat.factorial k) :=
      (Nat.Prime.coprime_iff_not_dvd hq).mpr hq_ndvd
    exact hc_p.mul_left hc_q
  · have hp_dvd : p ∣ Nat.factorial k := (Nat.Prime.dvd_factorial hp).mpr hpk
    have hq_ndvd : ¬ (q ∣ Nat.factorial k) := by rw [Nat.Prime.dvd_factorial hq]; omega
    have hq_cop : Nat.Coprime q (Nat.factorial k) :=
      (Nat.Prime.coprime_iff_not_dvd hq).mpr hq_ndvd
    have h1 : Nat.gcd (p * q) (Nat.factorial k) = p := by
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right p q) hp_dvd)
      have hg_cop : Nat.Coprime (Nat.gcd (p * q) (Nat.factorial k)) q :=
        hq_cop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact hg_cop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
    exact h1
  · have hp_dvd : p ∣ Nat.factorial k :=
      (Nat.Prime.dvd_factorial hp).mpr (le_trans hpq.le hqk)
    have hq_dvd : q ∣ Nat.factorial k := (Nat.Prime.dvd_factorial hq).mpr hqk
    have hpq_dvd : p * q ∣ Nat.factorial k := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
    exact Nat.gcd_eq_left hpq_dvd

/-- Computable binary search over `[lo, hi]` using a modular factorial oracle `facMod k N` to
recover the nontrivial prime threshold where `1 < gcd(k! mod N, N) < N`. -/
def shamirBinarySearch (facMod : ℕ → ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => Nat.gcd (facMod lo N) N
  | fuel + 1, lo, hi =>
      if hi ≤ lo then Nat.gcd (facMod lo N) N
      else
        let mid := (lo + hi) / 2
        let g := Nat.gcd (facMod mid N) N
        if g = 1 then shamirBinarySearch facMod N fuel (mid + 1) hi
        else if g = N then shamirBinarySearch facMod N fuel lo mid
        else g

/-- Soundness of `shamirBinarySearch`: whenever `facMod k (p * q) = k! mod (p * q)` and
`hi - lo < 2 ^ fuel` with `p ∈ [lo, hi]`, `shamirBinarySearch` outputs `p` in `≤ fuel + 1` calls. -/
theorem shamir79_binary_search_splits_semiprime (facMod : ℕ → ℕ → ℕ)
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hfac : ∀ k, facMod k (p * q) = Nat.factorial k % (p * q)) :
    ∀ fuel lo hi : ℕ, lo ≤ p → p ≤ hi → hi - lo < 2 ^ fuel →
      shamirBinarySearch facMod (p * q) fuel lo hi = p := by
  have hp1 : 1 < p := Nat.Prime.one_lt hp
  have hq1 : 1 < q := Nat.Prime.one_lt hq
  have hp_lt_N : p < p * q := lt_mul_of_one_lt_right (Nat.Prime.pos hp) hq1
  have h1_lt_N : 1 < p * q := lt_trans hp1 hp_lt_N
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hlo hhi hspan
      simp only [pow_zero] at hspan
      have hlp : lo = p := by omega
      simp [shamirBinarySearch, hlp, hfac,
        (shamir79_factorial_mod_threshold hp hq hpq).2.1 (le_refl p) hpq]
  | succ fuel ih =>
      intro lo hi hlo hhi hspan
      rw [shamirBinarySearch]
      by_cases hle : hi ≤ lo
      · simp only [hle, ↓reduceIte]
        have hlp : lo = p := by omega
        simp [hlp, hfac, (shamir79_factorial_mod_threshold hp hq hpq).2.1 (le_refl p) hpq]
      · simp only [hle, ↓reduceIte]
        set mid := (lo + hi) / 2
        set g := Nat.gcd (facMod mid (p * q)) (p * q)
        have hlt : lo < hi := Nat.lt_of_not_le hle
        have hmid_ge : lo ≤ mid := by dsimp only [mid]; omega
        have hmid_lt : mid < hi := by dsimp only [mid]; omega
        have hthresh := shamir79_factorial_mod_threshold (k := mid) hp hq hpq
        have hg_eq : g = Nat.gcd (Nat.factorial mid % (p * q)) (p * q) := by simp [g, hfac]
        change (if g = 1 then shamirBinarySearch facMod (p * q) fuel (mid + 1) hi
          else if g = p * q then shamirBinarySearch facMod (p * q) fuel lo mid else g) = p
        by_cases hg1 : g = 1
        · simp only [hg1, ↓reduceIte]
          have hmid_lt_p : mid < p := by
            by_contra hp_le
            have hle_p : p ≤ mid := Nat.le_of_not_lt hp_le
            by_cases hmq : mid < q
            · have hp_eq := hg1.symm.trans (hg_eq.trans (hthresh.2.1 hle_p hmq))
              omega
            · have hq_le : q ≤ mid := Nat.le_of_not_lt hmq
              have hN_eq := hg1.symm.trans (hg_eq.trans (hthresh.2.2 hq_le))
              omega
          have hspan' : hi - (mid + 1) < 2 ^ fuel := by
            rw [pow_succ'] at hspan
            dsimp only [mid] at *
            omega
          exact ih (mid + 1) hi (by omega) hhi hspan'
        · simp only [hg1, ↓reduceIte]
          by_cases hgN : g = p * q
          · simp only [hgN, ↓reduceIte]
            have hp_le_mid : p ≤ mid := by
              by_contra hlt_p
              have hmid_lt_p : mid < p := Nat.lt_of_not_le hlt_p
              have h1_eq := hgN.symm.trans (hg_eq.trans (hthresh.1 hmid_lt_p))
              omega
            have hspan' : mid - lo < 2 ^ fuel := by
              rw [pow_succ'] at hspan
              dsimp only [mid] at *
              omega
            exact ih lo mid hlo hp_le_mid hspan'
          · simp only [hgN, ↓reduceIte]
            by_cases h1 : mid < p
            · exfalso; exact hg1 (hg_eq.trans (hthresh.1 h1))
            · have h2 : p ≤ mid := Nat.le_of_not_lt h1
              by_cases h3 : mid < q
              · exact hg_eq.trans (hthresh.2.1 h2 h3)
              · exfalso; exact hgN (hg_eq.trans (hthresh.2.2 (Nat.le_of_not_lt h3)))

/-- **Shamir '79 (`O(log N)` modular-factorial factoring corollary):** given any oracle for
`k ↦ k! mod (p * q)`, `binLen (p * q)` oracle steps suffice to extract the smaller prime factor
`p` (`1 < p ∧ p ∣ p * q ∧ p < p * q`). -/
theorem shamir79_polylog_factorial_mod_factors_semiprime (facMod : ℕ → ℕ → ℕ)
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hfac : ∀ k, facMod k (p * q) = Nat.factorial k % (p * q)) :
    let N := p * q
    let factor := shamirBinarySearch facMod N (binLen N) 0 N
    1 < factor ∧ factor ∣ N ∧ factor < N ∧ factor = p := by
  intro N factor
  have hp_le_N : p ≤ N := Nat.le_mul_of_pos_right p (Nat.Prime.pos hq)
  have hspan : N - 0 < 2 ^ binLen N := by
    simpa [binLen, Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hfound : factor = p :=
    shamir79_binary_search_splits_semiprime facMod hp hq hpq hfac
      (binLen N) 0 N (Nat.zero_le p) hp_le_N hspan
  have hlt : p < p * q := lt_mul_of_one_lt_right (Nat.Prime.pos hp) (Nat.Prime.one_lt hq)
  exact ⟨hfound ▸ Nat.Prime.one_lt hp, hfound ▸ dvd_mul_right p q, hfound ▸ hlt, hfound⟩

private def witnessFibNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => witnessFibNat n + witnessFibNat (n + 1)

private def witnessCat : ℕ → ℕ
  | n => Nat.choose (2 * n) n / (n + 1)

private def witnessMat2Mul (A B : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

private def witnessMat2Pow (A : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | n + 1 => witnessMat2Mul A (witnessMat2Pow A n)

/-- Choice-free `decide`-verified concrete witnesses for Sections 1–4 invariants:
Fibonacci `C`-finite recurrence (`fib(n+2) = fib(n) + fib(n+1)`), Catalan `P`-recurrence
`(n + 2) * C_{n+1} = (4n + 2) * C_n` (`C_4 = 14`), binary matrix chunking on the `2×2`
Fibonacci transition matrix (`M^4 * M^3 = M^7`), and Shamir '79 `shamirBinarySearch` splitting
`143 = 11 * 13` into `11`. -/
theorem witness_analytic_dfinite_decide :
    (witnessFibNat 0 = 0 ∧ witnessFibNat 6 = 8 ∧ witnessFibNat 7 = 13) ∧
    (witnessCat 4 = 14 ∧
      ((2 : ℕ) * witnessCat 1 = 2 * witnessCat 0 ∧
       3 * witnessCat 2 = 6 * witnessCat 1 ∧
       4 * witnessCat 3 = 10 * witnessCat 2 ∧
       5 * witnessCat 4 = 14 * witnessCat 3)) ∧
    (let fibM : (ℤ × ℤ) × (ℤ × ℤ) := ((0, 1), (1, 1));
      witnessMat2Mul (witnessMat2Pow fibM 4) (witnessMat2Pow fibM 3) = witnessMat2Pow fibM 7 ∧
      (witnessMat2Pow fibM 7).1.2 = 13) ∧
    (shamirBinarySearch (fun k M => Nat.factorial k % M) 143 (binLen 143) 0 143 = 11) ∧
    (Nat.gcd (Nat.factorial 10 % 143) 143 = 1 ∧
      Nat.gcd (Nat.factorial 11 % 143) 143 = 11 ∧
      Nat.gcd (Nat.factorial 13 % 143) 143 = 143) := by
  decide

/-- Bridges the concrete Catalan and `PolyMatrixRecurrence` witnesses directly to Mathlib's
`catalan` and `recRangeProd_add`. -/
theorem witness_analytic_dfinite_mathlib :
    catalan 4 = 14 ∧
    (let fibR : PolyMatrixRecurrence ℤ 2 :=
      { mat := ![![0, 1], ![1, 1]], denom := 1 };
      recRangeProd fibR 3 4 * recRangeProd fibR 0 3 = recRangeProd fibR 0 7) := by
  constructor
  · have h := succ_mul_catalan_eq_centralBinom 4
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have hc : Nat.choose (2 * 4) 4 = 70 := by decide
    omega
  · exact (recRangeProd_add _ 0 3 4).symm

end PNP.AnalyticDFiniteAndAlgebraicSeriesCore
