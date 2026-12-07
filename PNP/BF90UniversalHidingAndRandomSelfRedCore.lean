/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BF90MultioracleAndLagrangeCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sublists
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beaver–Feigenbaum (1990): Universal `(n + 1)`-Oracle Hiding, `t`-Privacy, and Fault Tolerance

This module proves the three flagship theorems of Donald Beaver and Joan Feigenbaum,
*"Hiding instances in multioracle queries"*, *STACS '90*, LNCS 415, pp. 37–48 (1990),
`doi:10.1007/3-540-52282-4_30`, together with their local random self-reducibility,
worst-case-to-average-case, permanent, and fault-tolerant decoding corollaries:

## Main Components

1. **Multilinear arithmetic representation of every Boolean function (Section 1).** Proves
   `bf90_bool_fn_multilinear_rep`: every Boolean function `f : (Fin n → Bool) → Bool` extends
   uniquely over any prime field `ZMod p` to a multilinear polynomial `boolFnMultilinearPoly f`
   of total degree `≤ n` (with computable evaluator `evalBoolFnExtension f`).
2. **Curve and line restriction of multivariate polynomials (Section 2).** Proves that restricting
   any `P : MvPolynomial (Fin n) (ZMod p)` of total degree `≤ d` to a degree-`t` curve produces a
   univariate polynomial of degree `≤ d * t` (and degree `≤ d` on affine lines `t = 1`).
3. **Concrete client arithmetic complexity (Section 3).** Formalizes step-counted client execution
   (`bf90ClientGenerateQueries`, `bf90ClientCombineAnswers`) achieving exact operation count
   `2 * (n + 1) ^ 2 = O(n^2)`, completely independent of the complexity of `f`.
4. **Flagship Theorem 1 (`bf90_universal_n_plus_1_oracle_hiding`, Section 4).** Every Boolean
   function `f : (Fin n → Bool) → Bool` admits a zero-error, `1`-privately uniform `(n + 1)`-oracle
   instance-hiding scheme over `ZMod p` (`p > n + 1`) with identical oracles and `O(n^2)` client
   arithmetic operations.
5. **Flagship Theorem 2 (`bf90_degree_d_t_private_hiding`, Section 5).** Every degree-`≤ d`
   polynomial `P` over `ZMod p` (`p > d * t + 1`) admits a `(d * t + 1)`-oracle `t`-private
   instance-hiding scheme (and `s`-private for all `s ≤ t`), yields `(d + 1)`-query local random
   self-reducibility with an exact worst-case-to-average-case union bound
   (`bf90_worst_case_to_average_case`), and specializes directly to the `n × n` permanent
   (`bf90_permanent_random_self_reducible`).
6. **Flagship Theorem 3 (`bf90_fault_tolerant_oversampling`, Section 6).** With
   `k = d + 1 + 2 * e` oracles (or `d * t + 1 + 2 * e` for `t`-privacy) and up to `e` adversarial
   corruptions, proves unique polynomial recovery (`bf90_fault_tolerant_unique_poly`), the
   Berlekamp–Welch error-locator key equation (`bf90_berlekamp_welch_key_equation`), and an
   explicit computable decoder (`bf90FaultTolerantDecode`) recovering `P(0)` deterministically.
-/

namespace PNP.BF90UniversalHidingAndRandomSelfRedCore

open Finset
open PNP.BF90MultioracleAndLagrangeCore

/-! ## Section 1: Multilinear Arithmetic Representation of Every Boolean Function -/

/-- Embed a Boolean value into `ZMod p` via `false ↦ 0`, `true ↦ 1`. -/
def boolToZMod (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

/-- Embed a Boolean vector `x : Fin n → Bool` coordinatewise into `(ZMod p)^n`. -/
def boolVecToZMod (p n : ℕ) (x : Fin n → Bool) : Fin n → ZMod p :=
  fun i => boolToZMod p (x i)

/-- Project a field element `v : ZMod p` back to `Bool` via `0 ↦ false`, nonzero `↦ true`. -/
def zmodToBool (p : ℕ) (v : ZMod p) : Bool := decide (v ≠ 0)

/-- Over any prime field `ZMod p`, `zmodToBool p` is a left inverse to `boolToZMod p`. -/
theorem zmodToBool_boolToZMod {p : ℕ} [Fact p.Prime] (b : Bool) :
    zmodToBool p (boolToZMod p b) = b := by
  cases b <;> simp [zmodToBool, boolToZMod]

/-- Coordinate factor `X_i` (if `a i = true`) or `1 - X_i` (if `a i = false`). -/
noncomputable def boolLagrangeFactor {p n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    MvPolynomial (Fin n) (ZMod p) :=
  if a i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- Multilinear indicator polynomial `δ_a(X) = ∏_i (if a i then X_i else 1 - X_i)`. -/
noncomputable def boolIndicatorPoly {p n : ℕ} (a : Fin n → Bool) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∏ i : Fin n, boolLagrangeFactor a i

/-- Canonical multilinear arithmetic extension of a Boolean function `f : (Fin n → Bool) → Bool`
over `ZMod p`. -/
noncomputable def boolFnMultilinearPoly {p n : ℕ} (f : (Fin n → Bool) → Bool) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ a : Fin n → Bool, MvPolynomial.C (boolToZMod p (f a)) * boolIndicatorPoly a

/-- Computable evaluator for the multilinear arithmetic extension of `f` on `(ZMod p)^n`. -/
def evalBoolFnExtension {p n : ℕ} (f : (Fin n → Bool) → Bool) (u : Fin n → ZMod p) : ZMod p :=
  ∑ a : Fin n → Bool, boolToZMod p (f a) * ∏ i : Fin n, (if a i then u i else 1 - u i)

/-- Predicate stating that `P : MvPolynomial (Fin n) (ZMod p)` is multilinear (individual degree
at most `1` in every variable `X_i`). -/
def IsMultilinearPoly {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ i : Fin n, P.degreeOf i ≤ 1

/-- Evaluating `boolLagrangeFactor a i` at `u` computes `if a i then u i else 1 - u i`. -/
theorem boolLagrangeFactor_eval {p n : ℕ} (a : Fin n → Bool) (i : Fin n) (u : Fin n → ZMod p) :
    MvPolynomial.eval u (boolLagrangeFactor a i) = if a i then u i else 1 - u i := by
  unfold boolLagrangeFactor
  cases h : a i <;> simp

/-- Evaluating `boolIndicatorPoly a` at `u` computes `∏_i (if a i then u i else 1 - u i)`. -/
theorem boolIndicatorPoly_eval {p n : ℕ} (a : Fin n → Bool) (u : Fin n → ZMod p) :
    MvPolynomial.eval u (boolIndicatorPoly a) = ∏ i : Fin n, (if a i then u i else 1 - u i) := by
  unfold boolIndicatorPoly
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact boolLagrangeFactor_eval a i u

/-- Evaluating `boolFnMultilinearPoly f` via `MvPolynomial.eval` agrees identically with the
computable evaluator `evalBoolFnExtension f`. -/
theorem boolFnMultilinearPoly_eval_eq {p n : ℕ} (f : (Fin n → Bool) → Bool)
    (u : Fin n → ZMod p) :
    MvPolynomial.eval u (boolFnMultilinearPoly f) = evalBoolFnExtension f u := by
  unfold boolFnMultilinearPoly evalBoolFnExtension
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, MvPolynomial.eval_C, boolIndicatorPoly_eval]

/-- On Boolean inputs `x ∈ {0, 1}^n`, `boolIndicatorPoly a` evaluates to `1` if `a = x` and `0`
otherwise. -/
theorem boolIndicatorPoly_eval_boolVec {p n : ℕ} (a x : Fin n → Bool) :
    MvPolynomial.eval (boolVecToZMod p n x) (boolIndicatorPoly a) = if a = x then 1 else 0 := by
  rw [boolIndicatorPoly_eval]
  by_cases hax : a = x
  · subst hax
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    cases h : a i <;> simp [boolVecToZMod, boolToZMod, h]
  · simp only [hax, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hax (funext hall)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases ha : a i <;> cases hx : x i <;> simp_all [boolVecToZMod, boolToZMod]

/-- `boolFnMultilinearPoly f` agrees identically with `f` on the Boolean cube `{0, 1}^n`. -/
theorem boolFnMultilinearPoly_eval_boolVec {p n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    MvPolynomial.eval (boolVecToZMod p n x) (boolFnMultilinearPoly f) = boolToZMod p (f x) := by
  unfold boolFnMultilinearPoly
  rw [map_sum]
  rw [Finset.sum_eq_single x]
  · rw [map_mul, MvPolynomial.eval_C, boolIndicatorPoly_eval_boolVec]
    simp
  · intro a _ hax
    rw [map_mul, MvPolynomial.eval_C, boolIndicatorPoly_eval_boolVec]
    simp [hax]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- Computable evaluator `evalBoolFnExtension f` agrees identically with `f` on `{0, 1}^n`. -/
theorem evalBoolFnExtension_boolVec {p n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    evalBoolFnExtension f (boolVecToZMod p n x) = boolToZMod p (f x) := by
  rw [← boolFnMultilinearPoly_eval_eq]
  exact boolFnMultilinearPoly_eval_boolVec f x

/-- Every variable `MvPolynomial.X i` has total degree at most `1`. -/
theorem mvPoly_totalDegree_X_le {p n : ℕ} (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  have hcoeff : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_X] at hcoeff
  have hmeq : Finsupp.single i 1 = m := by
    by_contra hne
    simp [hne] at hcoeff
  subst hmeq
  simp

/-- Every variable `MvPolynomial.X i` has individual degree `degreeOf j ≤ if i = j then 1 else 0`.
-/
theorem mvPoly_degreeOf_X_le {p n : ℕ} (i j : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).degreeOf j ≤ if i = j then 1 else 0 := by
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  have hcoeff : (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_X] at hcoeff
  have hmeq : Finsupp.single i 1 = m := by
    by_contra hne
    simp [hne] at hcoeff
  subst hmeq
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Finsupp.single_eq_of_ne (Ne.symm hij)]

/-- Each coordinate factor `boolLagrangeFactor a i` has total degree at most `1`. -/
theorem boolLagrangeFactor_totalDegree_le {p n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    (boolLagrangeFactor a i : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
  unfold boolLagrangeFactor
  cases a i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) (mvPoly_totalDegree_X_le i))
  · simp only [↓reduceIte]
    exact mvPoly_totalDegree_X_le i

/-- Each indicator polynomial `boolIndicatorPoly a` has total degree at most `n`. -/
theorem boolIndicatorPoly_totalDegree_le {p n : ℕ} (a : Fin n → Bool) :
    (boolIndicatorPoly a : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ n := by
  unfold boolIndicatorPoly
  calc (∏ i : Fin n, boolLagrangeFactor a i).totalDegree
      ≤ ∑ i : Fin n, (boolLagrangeFactor a i : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => boolLagrangeFactor_totalDegree_le a i
    _ = n := by simp

/-- `boolFnMultilinearPoly f` has total degree at most `n`. -/
theorem boolFnMultilinearPoly_totalDegree_le {p n : ℕ} (f : (Fin n → Bool) → Bool) :
    (boolFnMultilinearPoly f : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ n := by
  unfold boolFnMultilinearPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro a _
  calc (MvPolynomial.C (boolToZMod p (f a)) * boolIndicatorPoly a).totalDegree
      ≤ (MvPolynomial.C (boolToZMod p (f a))).totalDegree + (boolIndicatorPoly a).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + n := by
        simp only [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (boolIndicatorPoly_totalDegree_le a) 0
    _ = n := zero_add n

/-- Individual degree of `boolLagrangeFactor a i` in variable `j` is `≤ 1` when `i = j` and `0`
when `i ≠ j`. -/
theorem boolLagrangeFactor_degreeOf_le {p n : ℕ} (a : Fin n → Bool) (i j : Fin n) :
    (boolLagrangeFactor a i : MvPolynomial (Fin n) (ZMod p)).degreeOf j ≤ if i = j then 1 else 0 := by
  unfold boolLagrangeFactor
  cases a i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (1 - MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) =
        1 + (-MvPolynomial.X i) := sub_eq_add_neg _ _
    rw [h1]
    refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
    · simp
    · rw [MvPolynomial.degreeOf_neg]
      exact mvPoly_degreeOf_X_le i j
  · simp only [↓reduceIte]
    exact mvPoly_degreeOf_X_le i j

/-- `degreeOf j` of a finite product of multivariate polynomials is bounded by the sum of their
`degreeOf j` values. -/
theorem mvPoly_degreeOf_prod_le {p n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) (ZMod p)) (j : Fin n) :
    (∏ i ∈ s, g i).degreeOf j ≤ ∑ i ∈ s, (g i).degreeOf j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le j _ _).trans (Nat.add_le_add_left ih _)

/-- `degreeOf j` of a finite sum of multivariate polynomials is bounded by `B` whenever each term
has `degreeOf j ≤ B`. -/
theorem mvPoly_degreeOf_sum_le {p n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) (ZMod p)) (j : Fin n) (B : ℕ)
    (hB : ∀ i ∈ s, (g i).degreeOf j ≤ B) :
    (∑ i ∈ s, g i).degreeOf j ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
    · exact hB a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hB i (Finset.mem_insert_of_mem hi))

/-- Every indicator polynomial `boolIndicatorPoly a` is multilinear. -/
theorem boolIndicatorPoly_isMultilinear {p n : ℕ} (a : Fin n → Bool) :
    IsMultilinearPoly (boolIndicatorPoly a : MvPolynomial (Fin n) (ZMod p)) := by
  intro j
  unfold boolIndicatorPoly
  calc (∏ i : Fin n, boolLagrangeFactor a i).degreeOf j
      ≤ ∑ i : Fin n, (boolLagrangeFactor a i : MvPolynomial (Fin n) (ZMod p)).degreeOf j :=
        mvPoly_degreeOf_prod_le Finset.univ _ j
    _ ≤ ∑ i : Fin n, (if i = j then 1 else 0) :=
        Finset.sum_le_sum fun i _ => boolLagrangeFactor_degreeOf_le a i j
    _ = 1 := by simp

/-- `boolFnMultilinearPoly f` is multilinear. -/
theorem boolFnMultilinearPoly_isMultilinear {p n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsMultilinearPoly (boolFnMultilinearPoly f : MvPolynomial (Fin n) (ZMod p)) := by
  intro j
  unfold boolFnMultilinearPoly
  apply mvPoly_degreeOf_sum_le Finset.univ _ j 1
  intro a _
  calc (MvPolynomial.C (boolToZMod p (f a)) * boolIndicatorPoly a).degreeOf j
      ≤ (MvPolynomial.C (boolToZMod p (f a))).degreeOf j + (boolIndicatorPoly a).degreeOf j :=
        MvPolynomial.degreeOf_mul_le j _ _
    _ ≤ 0 + 1 := by
        simp only [MvPolynomial.degreeOf_C]
        exact Nat.add_le_add_left (boolIndicatorPoly_isMultilinear a j) 0
    _ = 1 := zero_add 1

/-- Any multilinear polynomial over `ZMod p` that vanishes on the entire Boolean cube `{0, 1}^n`
is identically `0` (proved directly by evaluating at a minimal-support monomial). -/
theorem multilinear_eq_zero_of_eval_boolVec_eq_zero {p n : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (hml : IsMultilinearPoly P)
    (hzero : ∀ x : Fin n → Bool, MvPolynomial.eval (boolVecToZMod p n x) P = 0) :
    P = 0 := by
  by_contra hne
  have hne_supp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m₀, hm₀, hmin⟩ :=
    Finset.exists_min_image P.support (fun m : Fin n →₀ ℕ => m.support.card) hne_supp
  let x : Fin n → Bool := fun i => decide (m₀ i ≠ 0)
  have hml_deg : ∀ m ∈ P.support, ∀ i : Fin n, m i ≤ 1 := by
    intro m hm i
    have hle : m i ≤ P.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : Fin n →₀ ℕ => d i) hm
    exact hle.trans (hml i)
  have heval_x : MvPolynomial.eval (boolVecToZMod p n x) P = P.coeff m₀ := by
    rw [MvPolynomial.eval_eq']
    rw [Finset.sum_eq_single m₀]
    · have hprod : (∏ i : Fin n, (boolVecToZMod p n x i) ^ m₀ i) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        by_cases hnz : m₀ i = 0
        · simp [hnz]
        · simp [boolVecToZMod, boolToZMod, x, hnz]
      rw [hprod, mul_one]
    · intro m hm hmm₀
      by_cases hsub : m.support ⊆ m₀.support
      · exfalso
        have hcard_eq : m.support.card = m₀.support.card :=
          le_antisymm (Finset.card_le_card hsub) (hmin m hm)
        have hsupp_eq : m.support = m₀.support :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        apply hmm₀
        ext i
        have hmi : m i ≤ 1 := hml_deg m hm i
        have hm0i : m₀ i ≤ 1 := hml_deg m₀ hm₀ i
        by_cases hi : i ∈ m.support
        · have hi0 : i ∈ m₀.support := hsupp_eq ▸ hi
          have h1 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
          have h2 : m₀ i ≠ 0 := Finsupp.mem_support_iff.mp hi0
          omega
        · have hi0 : i ∉ m₀.support := hsupp_eq ▸ hi
          have h1 : m i = 0 := Finsupp.notMem_support_iff.mp hi
          have h2 : m₀ i = 0 := Finsupp.notMem_support_iff.mp hi0
          rw [h1, h2]
      · rw [Finset.not_subset] at hsub
        obtain ⟨i, hi_m, hi_not⟩ := hsub
        have hmi_pos : m i ≠ 0 := Finsupp.mem_support_iff.mp hi_m
        have hm0i_zero : m₀ i = 0 := Finsupp.notMem_support_iff.mp hi_not
        have hprod0 : (∏ j : Fin n, (boolVecToZMod p n x j) ^ m j) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [boolVecToZMod, boolToZMod, x, hm0i_zero, zero_pow hmi_pos]
        rw [hprod0, mul_zero]
    · intro h
      exact absurd hm₀ h
  have hcoeff0 : P.coeff m₀ = 0 := heval_x.symm.trans (hzero x)
  exact (MvPolynomial.mem_support_iff.mp hm₀) hcoeff0

/-- **Uniqueness of Multilinear Extensions (`bf90_bool_fn_multilinear_unique`):**
Two multilinear polynomials over `ZMod p` that agree on `{0, 1}^n` are identically equal. -/
theorem bf90_bool_fn_multilinear_unique {p n : ℕ} [Fact p.Prime]
    (P Q : MvPolynomial (Fin n) (ZMod p)) (hP : IsMultilinearPoly P) (hQ : IsMultilinearPoly Q)
    (heq : ∀ x : Fin n → Bool,
      MvPolynomial.eval (boolVecToZMod p n x) P = MvPolynomial.eval (boolVecToZMod p n x) Q) :
    P = Q := by
  have hdiff_ml : IsMultilinearPoly (P - Q) := by
    intro i
    rw [sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (hP i) ?_)
    rw [MvPolynomial.degreeOf_neg]
    exact hQ i
  have hdiff_zero : P - Q = 0 := by
    apply multilinear_eq_zero_of_eval_boolVec_eq_zero (P - Q) hdiff_ml
    intro x
    simp [heq x]
  exact sub_eq_zero.mp hdiff_zero

/-- **Multilinear Arithmetic Representation of Every Boolean Function
(`bf90_bool_fn_multilinear_rep`):**
Every Boolean function `f : (Fin n → Bool) → Bool` extends uniquely over any prime field `ZMod p`
to a multilinear polynomial `P_f : MvPolynomial (Fin n) (ZMod p)` of total degree `≤ n` agreeing
identically with `f` on `{0, 1}^n` and matching the computable evaluator `evalBoolFnExtension f`.
-/
theorem bf90_bool_fn_multilinear_rep {p n : ℕ} [Fact p.Prime] (f : (Fin n → Bool) → Bool) :
    ∃! P : MvPolynomial (Fin n) (ZMod p),
      IsMultilinearPoly P ∧
      P.totalDegree ≤ n ∧
      (∀ x : Fin n → Bool, MvPolynomial.eval (boolVecToZMod p n x) P = boolToZMod p (f x)) ∧
      (∀ u : Fin n → ZMod p, MvPolynomial.eval u P = evalBoolFnExtension f u) := by
  refine ⟨boolFnMultilinearPoly f,
    ⟨boolFnMultilinearPoly_isMultilinear f,
     boolFnMultilinearPoly_totalDegree_le f,
     boolFnMultilinearPoly_eval_boolVec f,
     boolFnMultilinearPoly_eval_eq f⟩, ?_⟩
  rintro Q ⟨hQml, _, hQbool, _⟩
  exact bf90_bool_fn_multilinear_unique Q (boolFnMultilinearPoly f) hQml
    (boolFnMultilinearPoly_isMultilinear f) fun x =>
      (hQbool x).trans (boolFnMultilinearPoly_eval_boolVec f x).symm

/-! ## Section 2: Curve and Line Restriction of Multivariate Polynomials -/

/-- Restrict a multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)` to the degree-`t` curve
`z ↦ curveEval x r z`, obtaining a univariate polynomial over `ZMod p`. -/
noncomputable def restrictPolyToCurve {p n t : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → ZMod p)
    (r : Fin t → (Fin n → ZMod p)) : Polynomial (ZMod p) :=
  MvPolynomial.eval₂ Polynomial.C (fun i => coordCurvePoly (x i) (fun s => r s i)) P

/-- Restrict a multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)` to the affine line
`z ↦ lineEval x r z`, obtaining a univariate polynomial over `ZMod p`. -/
noncomputable def restrictPolyToLine {p n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x r : Fin n → ZMod p) : Polynomial (ZMod p) :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.C (r i) * Polynomial.X) P

/-- Evaluating `restrictPolyToCurve P x r` at `z` equals `P(curveEval x r z)`. -/
theorem restrictPolyToCurve_eval {p n t : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → ZMod p)
    (r : Fin t → (Fin n → ZMod p)) (z : ZMod p) :
    (restrictPolyToCurve P x r).eval z = MvPolynomial.eval (curveEval x r z) P := by
  unfold restrictPolyToCurve
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval_pow, coordCurvePoly_eval]
  rfl

/-- Evaluating `restrictPolyToLine P x r` at `z` equals `P(lineEval x r z)`. -/
theorem restrictPolyToLine_eval {p n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x r : Fin n → ZMod p) (z : ZMod p) :
    (restrictPolyToLine P x r).eval z = MvPolynomial.eval (lineEval x r z) P := by
  unfold restrictPolyToLine
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  simp [lineEval, mul_comm]

/-- Evaluating `restrictPolyToCurve P x r` at `0` recovers `P(x)`. -/
theorem restrictPolyToCurve_eval_zero {p n t : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → ZMod p)
    (r : Fin t → (Fin n → ZMod p)) :
    (restrictPolyToCurve P x r).eval 0 = MvPolynomial.eval x P := by
  rw [restrictPolyToCurve_eval, curveEval_zero]

/-- Evaluating `restrictPolyToLine P x r` at `0` recovers `P(x)`. -/
theorem restrictPolyToLine_eval_zero {p n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x r : Fin n → ZMod p) :
    (restrictPolyToLine P x r).eval 0 = MvPolynomial.eval x P := by
  rw [restrictPolyToLine_eval, lineEval_zero]

/-- General univariate degree bound for `MvPolynomial.eval₂ Polynomial.C q P` when every
coordinate polynomial `q i` has `natDegree ≤ t`. -/
theorem eval₂_poly_natDegree_le {p n t : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (q : Fin n → Polynomial (ZMod p))
    (hq : ∀ i, (q i).natDegree ≤ t) :
    (MvPolynomial.eval₂ Polynomial.C q P).natDegree ≤ P.totalDegree * t := by
  rw [MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  have hsum_eq : (∑ i : Fin n, m i) = m.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hsum_le : (∑ i : Fin n, m i) ≤ P.totalDegree := by
    rw [hsum_eq, MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hm
  change (Polynomial.C (P.coeff m) * ∏ i : Fin n, (q i) ^ (m i)).natDegree ≤ P.totalDegree * t
  calc (Polynomial.C (P.coeff m) * ∏ i : Fin n, (q i) ^ (m i)).natDegree
      ≤ (Polynomial.C (P.coeff m)).natDegree + (∏ i : Fin n, (q i) ^ (m i)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ i : Fin n, ((q i) ^ (m i)).natDegree := by
        simp only [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
    _ = ∑ i : Fin n, ((q i) ^ (m i)).natDegree := zero_add _
    _ ≤ ∑ i : Fin n, m i * (q i).natDegree :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
    _ ≤ ∑ i : Fin n, m i * t :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (m i) (hq i)
    _ = (∑ i : Fin n, m i) * t := (Finset.sum_mul _ _ _).symm
    _ ≤ P.totalDegree * t := Nat.mul_le_mul_right t hsum_le

/-- Restricting a degree-`≤ d` multivariate polynomial to a degree-`t` curve yields a univariate
polynomial of degree `≤ P.totalDegree * t`. -/
theorem restrictPolyToCurve_natDegree_le {p n t : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → ZMod p)
    (r : Fin t → (Fin n → ZMod p)) :
    (restrictPolyToCurve P x r).natDegree ≤ P.totalDegree * t :=
  eval₂_poly_natDegree_le P _ fun i => coordCurvePoly_natDegree_le (x i) (fun s => r s i)

/-- Restricting a multivariate polynomial `P` to an affine line yields a univariate polynomial of
degree `≤ P.totalDegree`. -/
theorem restrictPolyToLine_natDegree_le {p n : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (x r : Fin n → ZMod p) :
    (restrictPolyToLine P x r).natDegree ≤ P.totalDegree := by
  unfold restrictPolyToLine
  have h1 : ∀ i : Fin n,
      (Polynomial.C (x i) + Polynomial.C (r i) * Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    calc (Polynomial.C (r i) * Polynomial.X).natDegree
        ≤ (Polynomial.C (r i)).natDegree + (Polynomial.X : Polynomial (ZMod p)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := by
          simp only [Polynomial.natDegree_C]
          exact Nat.add_le_add_left Polynomial.natDegree_X_le 0
      _ = 1 := zero_add 1
  simpa using eval₂_poly_natDegree_le P _ h1

/-! ## Section 3: Concrete Client Arithmetic Complexity (`O(n^2)` Independent of `f`) -/

/-- Exact arithmetic operation count for generating `k` affine line queries in `(ZMod p)^n`:
one field multiplication and one field addition per `(oracle, coordinate)` pair. -/
def bf90QueryOps (n k : ℕ) : ℕ := 2 * k * n

/-- Exact arithmetic operation count for combining `k` oracle answers with precomputed Lagrange
weights: one field multiplication and one field addition per oracle. -/
def bf90ReconstructOps (k : ℕ) : ℕ := 2 * k

/-- Total arithmetic operation count of the online BF90 client (`query` + `reconstruct`). -/
def bf90TotalClientOps (n k : ℕ) : ℕ := bf90QueryOps n k + bf90ReconstructOps k

/-- Arithmetic operation count to precompute all `k` Lagrange weights `lagrangeZeroCoeff α j`
from scratch: for each of `k` weights, `k - 1` subtractions, inversions, negations, and products
(at most `4 * k * k` field ops). -/
def bf90PrecomputeWeightsOps (k : ℕ) : ℕ := 4 * k * k

/-- Step-counted concrete client arithmetic execution returning both a computed value and the
exact number of field operations performed. -/
structure CountedArith (α : Type*) where
  -- Computed result value.
  val : α
  -- Exact number of prime-field arithmetic operations executed.
  ops : ℕ

/-- Step-counted computation of one coordinate `x_i + α · r_i` (`2` field operations: `1` mul +
`1` add). -/
def countedAffineCoord {p : ℕ} (xi α ri : ZMod p) : CountedArith (ZMod p) :=
  ⟨xi + α * ri, 2⟩

/-- Step-counted generation of all `k` affine queries `(x + α_j • r)_{j < k}` across `n`
coordinates (`2 * k * n` field operations). -/
def countedLineQueries {p n k : ℕ} (α : Fin k → ZMod p)
    (x r : Fin n → ZMod p) : CountedArith (Fin k → (Fin n → ZMod p)) :=
  ⟨fun j i => (countedAffineCoord (x i) (α j) (r i)).val,
   ∑ _j : Fin k, ∑ _i : Fin n, (countedAffineCoord (x _i) (α _j) (r _i)).ops⟩

/-- Step-counted linear combination `∑ j, w j * ans j` (`2 * k` field operations). -/
def countedWeightedSum {p k : ℕ} (w ans : Fin k → ZMod p) : CountedArith (ZMod p) :=
  ⟨∑ j : Fin k, w j * ans j, ∑ _j : Fin k, 2⟩

/-- `countedLineQueries` computes exact `lineEval` queries in exactly `2 * k * n` field ops. -/
theorem countedLineQueries_spec {p n k : ℕ} (α : Fin k → ZMod p) (x r : Fin n → ZMod p) :
    (countedLineQueries α x r).val = (fun j => lineEval x r (α j)) ∧
    (countedLineQueries α x r).ops = bf90QueryOps n k := by
  refine ⟨rfl, ?_⟩
  simp only [countedLineQueries, countedAffineCoord, bf90QueryOps, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- `countedWeightedSum` computes the exact weighted sum in exactly `2 * k` field ops. -/
theorem countedWeightedSum_spec {p k : ℕ} (w ans : Fin k → ZMod p) :
    (countedWeightedSum w ans).val = ∑ j : Fin k, w j * ans j ∧
    (countedWeightedSum w ans).ops = bf90ReconstructOps k := by
  refine ⟨rfl, ?_⟩
  simp only [countedWeightedSum, bf90ReconstructOps, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- For the universal `(n + 1)`-oracle scheme, total online client field operations equal
`2 * (n + 1) ^ 2` — strictly quadratic in `n` and completely independent of `f`. -/
theorem bf90TotalClientOps_universal (n : ℕ) :
    bf90TotalClientOps n (n + 1) = 2 * (n + 1) ^ 2 := by
  unfold bf90TotalClientOps bf90QueryOps bf90ReconstructOps
  ring

/-! ## Section 4: Flagship Theorem 1 — Universal `(n + 1)`-Oracle Perfect Instance-Hiding -/

/-- Exact field-level Lagrange reconstruction of `evalBoolFnExtension f` along any random line
over `ZMod p` (`p > n + 1`). -/
theorem bf90_universal_field_reconstruction {p n : ℕ} [Fact p.Prime]
    (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (r : Fin n → ZMod p) :
    ∑ j : Fin (n + 1),
      lagrangeZeroCoeff (canonicalAlpha p (n + 1)) j *
        evalBoolFnExtension f (lineEval (boolVecToZMod p n x) r (canonicalAlpha p (n + 1) j)) =
      boolToZMod p (f x) := by
  let P := boolFnMultilinearPoly (p := p) f
  let g := restrictPolyToLine P (boolVecToZMod p n x) r
  have hg_deg : g.natDegree ≤ n :=
    (restrictPolyToLine_natDegree_le P _ _).trans (boolFnMultilinearPoly_totalDegree_le f)
  have hlag := bf90_lagrange_zero_interp (canonicalAlpha p (n + 1))
    (canonicalAlpha_injective hp) g hg_deg
  have heval_j : ∀ j : Fin (n + 1),
      g.eval (canonicalAlpha p (n + 1) j) =
        evalBoolFnExtension f (lineEval (boolVecToZMod p n x) r (canonicalAlpha p (n + 1) j)) := by
    intro j
    rw [restrictPolyToLine_eval, boolFnMultilinearPoly_eval_eq]
  have heval_0 : g.eval 0 = boolToZMod p (f x) := by
    rw [restrictPolyToLine_eval_zero]
    exact boolFnMultilinearPoly_eval_boolVec f x
  simpa [heval_j, heval_0] using hlag

/-- Explicit computable `(n + 1)`-oracle instance-hiding scheme `bf90UniversalScheme` for an
arbitrary Boolean function `f : (Fin n → Bool) → Bool` over `ZMod p` (`p > n + 1`). -/
def bf90UniversalScheme {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) : MultiOracleIH (n + 1) f where
  Q := Fin n → ZMod p
  A := ZMod p
  R := Fin n → ZMod p
  fintypeQ := inferInstance
  decEqQ := inferInstance
  fintypeR := inferInstance
  query := fun x r j => lineEval (boolVecToZMod p n x) r (canonicalAlpha p (n + 1) j)
  oracle := fun _ q => evalBoolFnExtension f q
  reconstruct := fun ans =>
    zmodToBool p (∑ j : Fin (n + 1), lagrangeZeroCoeff (canonicalAlpha p (n + 1)) j * ans j)
  zero_error := fun x r => by
    dsimp only
    rw [bf90_universal_field_reconstruction hp f x r, zmodToBool_boolToZMod]

/-- **Flagship Theorem 1 (Beaver–Feigenbaum 1990 Universal `(n + 1)`-Oracle Perfect
Instance-Hiding Theorem — `bf90_universal_n_plus_1_oracle_hiding`):**
For EVERY Boolean function `f : (Fin n → Bool) → Bool` (regardless of computational complexity —
even `NP`-hard, `PSPACE`-complete, or uncomputable!) and EVERY prime `p > n + 1`, the concrete
`(n + 1)`-oracle scheme `S = bf90UniversalScheme hp f` simultaneously achieves:
1. **Identical non-communicating oracles:** every oracle answers `evalBoolFnExtension f`;
2. **Exact zero-error reconstruction** (`S.zero_error`) and exact field-level Lagrange recovery;
3. **Perfect `1`-private uniformity** (`S.IsOnePrivateUniform` and `S.IsOnePrivate`), leaking `0`
   bits about `x` to any individual oracle;
4. **Quadratic `O(n^2)` client complexity:** the concrete step-counted online client executes
   exactly `2 * (n + 1) ^ 2` field operations, completely independent of `f`. -/
theorem bf90_universal_n_plus_1_oracle_hiding {p n : ℕ} [Fact p.Prime]
    (hp : n + 1 < p) (f : (Fin n → Bool) → Bool) :
    (∀ j : Fin (n + 1), (bf90UniversalScheme hp f).oracle j = evalBoolFnExtension f) ∧
    (∀ (x : Fin n → Bool) (r : Fin n → ZMod p),
      (bf90UniversalScheme hp f).reconstruct
        (fun j => (bf90UniversalScheme hp f).oracle j ((bf90UniversalScheme hp f).query x r j)) =
        f x) ∧
    (∀ (x : Fin n → Bool) (r : Fin n → ZMod p),
      ∑ j : Fin (n + 1),
        lagrangeZeroCoeff (canonicalAlpha p (n + 1)) j *
          evalBoolFnExtension f ((bf90UniversalScheme hp f).query x r j) =
        boolToZMod p (f x)) ∧
    (bf90UniversalScheme hp f).IsOnePrivateUniform ∧
    (bf90UniversalScheme hp f).IsOnePrivate ∧
    (∀ (x : Fin n → Bool) (r : Fin n → ZMod p),
      (countedLineQueries (canonicalAlpha p (n + 1)) (boolVecToZMod p n x) r).val =
        (bf90UniversalScheme hp f).query x r ∧
      (countedLineQueries (canonicalAlpha p (n + 1)) (boolVecToZMod p n x) r).ops +
        (countedWeightedSum (lagrangeZeroCoeff (canonicalAlpha p (n + 1)))
          (fun j => evalBoolFnExtension f ((bf90UniversalScheme hp f).query x r j))).ops =
        2 * (n + 1) ^ 2) := by
  have hbij : ∀ (x : Fin n → Bool) (j : Fin (n + 1)),
      Function.Bijective (fun r : (bf90UniversalScheme hp f).R =>
        (bf90UniversalScheme hp f).query x r j) := fun x j =>
    bf90_random_line_bijective (boolVecToZMod p n x) (canonicalAlpha_ne_zero hp j)
  have hunif : (bf90UniversalScheme hp f).IsOnePrivateUniform :=
    (bf90UniversalScheme hp f).isOnePrivateUniform_of_bijective hbij
  have hpriv : (bf90UniversalScheme hp f).IsOnePrivate :=
    (bf90UniversalScheme hp f).isOnePrivate_of_isOnePrivateUniform ⟨fun _ => 0⟩ hunif
  refine ⟨fun _ => rfl, (bf90UniversalScheme hp f).zero_error,
    bf90_universal_field_reconstruction hp f, hunif, hpriv, ?_⟩
  intro x r
  have hq := countedLineQueries_spec (canonicalAlpha p (n + 1)) (boolVecToZMod p n x) r
  have hr := countedWeightedSum_spec (lagrangeZeroCoeff (canonicalAlpha p (n + 1)))
    (fun j => evalBoolFnExtension f ((bf90UniversalScheme hp f).query x r j))
  refine ⟨hq.1, ?_⟩
  rw [hq.2, hr.2]
  exact bf90TotalClientOps_universal n

/-! ## Section 5: Flagship Theorem 2 — Degree-`d` `t`-Private Hiding, Random Self-Reducibility,
and the Permanent -/

/-- Exact Lagrange reconstruction for any degree-`≤ d` multivariate polynomial `P` evaluated on
`d * t + 1` distinct points along a degree-`t` curve `curveEval x r`. -/
theorem bf90_curve_poly_reconstruction {p n d t : ℕ} [Fact p.Prime]
    (hp : d * t + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p)) :
    ∑ j : Fin (d * t + 1),
      lagrangeZeroCoeff (canonicalAlpha p (d * t + 1)) j *
        MvPolynomial.eval (curveEval x r (canonicalAlpha p (d * t + 1) j)) P =
      MvPolynomial.eval x P := by
  let g := restrictPolyToCurve P x r
  have hg_deg : g.natDegree ≤ d * t :=
    (restrictPolyToCurve_natDegree_le P x r).trans (Nat.mul_le_mul_right t hdeg)
  have hlag := bf90_lagrange_zero_interp (canonicalAlpha p (d * t + 1))
    (canonicalAlpha_injective hp) g hg_deg
  have heval_j : ∀ j : Fin (d * t + 1),
      g.eval (canonicalAlpha p (d * t + 1) j) =
        MvPolynomial.eval (curveEval x r (canonicalAlpha p (d * t + 1) j)) P := fun j =>
    restrictPolyToCurve_eval P x r (canonicalAlpha p (d * t + 1) j)
  have heval_0 : g.eval 0 = MvPolynomial.eval x P := restrictPolyToCurve_eval_zero P x r
  simpa [heval_j, heval_0] using hlag

/-- Explicit `(d * t + 1)`-oracle `t`-private instance-hiding scheme for any degree-`≤ d`
multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)` (`p > d * t + 1`). -/
noncomputable def bf90DegreeDTPrivateScheme {p n d t : ℕ} [Fact p.Prime]
    (hp : d * t + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d) :
    MultiOracleIH (d * t + 1) (fun x : Fin n → ZMod p => MvPolynomial.eval x P) where
  Q := Fin n → ZMod p
  A := ZMod p
  R := Fin t → (Fin n → ZMod p)
  fintypeQ := inferInstance
  decEqQ := inferInstance
  fintypeR := inferInstance
  query := fun x r j => curveEval x r (canonicalAlpha p (d * t + 1) j)
  oracle := fun _ q => MvPolynomial.eval q P
  reconstruct := fun ans =>
    ∑ j : Fin (d * t + 1), lagrangeZeroCoeff (canonicalAlpha p (d * t + 1)) j * ans j
  zero_error := fun x r => bf90_curve_poly_reconstruction hp P hdeg x r

/-- Any injective `s`-tuple of nonzero elements of `ZMod p` (with `s ≤ t < p`) extends to an
injective `t`-tuple of nonzero elements of `ZMod p`. -/
theorem extend_nonzero_injective_tuple {p s t : ℕ} [Fact p.Prime]
    (hst : s ≤ t) (htp : t < p)
    (S : Fin s → ZMod p) (hinj : Function.Injective S) (hnz : ∀ j, S j ≠ 0) :
    ∃ S' : Fin t → ZMod p,
      Function.Injective S' ∧ (∀ j, S' j ≠ 0) ∧
      (∀ j : Fin s, S' (Fin.castLE hst j) = S j) := by
  induction t, hst using Nat.le_induction with
  | base =>
    exact ⟨S, hinj, hnz, fun j => by simp⟩
  | succ m hsm ih =>
    have hmp : m < p := by omega
    obtain ⟨S', hS'inj, hS'nz, hS'ext⟩ := ih hmp
    -- Choose a nonzero element outside the image of `S'` (`p - 1 > m` nonzero elements exist).
    let used : Finset (ZMod p) := insert 0 (Finset.univ.image S')
    have hcard_used : used.card < Fintype.card (ZMod p) := by
      have hcard_zmod : Fintype.card (ZMod p) = p := ZMod.card p
      have hle : used.card ≤ (Finset.univ.image S').card + 1 := Finset.card_insert_le _ _
      have himg : (Finset.univ.image S').card = m := by
        rw [Finset.card_image_of_injective _ hS'inj, Finset.card_univ, Fintype.card_fin]
      omega
    have hne_sub : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : (Finset.univ : Finset (ZMod p)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨z₀, hz₀⟩ := hne_sub
    have hz₀_not : z₀ ∉ used := (Finset.mem_sdiff.mp hz₀).2
    have hz₀_nz : z₀ ≠ 0 := fun h => hz₀_not (h ▸ Finset.mem_insert_self 0 _)
    have hz₀_fresh : ∀ j : Fin m, S' j ≠ z₀ := fun j hj =>
      hz₀_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
    let S'' : Fin (m + 1) → ZMod p := Fin.snoc S' z₀
    refine ⟨S'', ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [S'', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab.symm (hz₀_fresh j)
      | cast i =>
        induction b using Fin.lastCases with
        | last =>
          simp only [S'', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab (hz₀_fresh i)
        | cast j =>
          simp only [S'', Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hS'inj hab)
    · intro j
      induction j using Fin.lastCases with
      | last => simpa [S''] using hz₀_nz
      | cast i => simpa [S''] using hS'nz i
    · intro j
      have hcast : Fin.castLE (Nat.le_succ_of_le hsm) j = Fin.castSucc (Fin.castLE hsm j) := rfl
      rw [hcast]
      change Fin.snoc (α := fun _ => ZMod p) S' z₀ (Fin.castSucc (Fin.castLE hsm j)) = S j
      rw [Fin.snoc_castSucc]
      exact hS'ext j

/-- **Flagship Theorem 2 (Beaver–Feigenbaum Degree-`d` & `t`-Private Multi-Oracle Generalization
— `bf90_degree_d_t_private_hiding`):**
For EVERY degree-`≤ d` multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)` and every
privacy threshold `t` with `d * t + 1 < p`, the `(d * t + 1)`-oracle scheme
`S = bf90DegreeDTPrivateScheme hp P hdeg` satisfies:
1. Exact zero-error reconstruction (`S.zero_error`) from `d * t + 1` identical oracles;
2. Exact `t`-private uniformity (`S.IsTPrivateUniform t`) and perfect `t`-privacy
   (`S.IsTPrivate t`), protecting `x` against every coalition of `t` colluding oracles;
3. Whenever `t < p`, exact `s`-private uniformity (`S.IsTPrivateUniform s`) and perfect
   `s`-privacy (`S.IsTPrivate s`) for EVERY sub-coalition of size `s ≤ t`. -/
theorem bf90_degree_d_t_private_hiding {p n d t : ℕ} [Fact p.Prime]
    (hp : d * t + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d) :
    let S := bf90DegreeDTPrivateScheme hp P hdeg
    (∀ (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p)),
      S.reconstruct (fun j => S.oracle j (S.query x r j)) = MvPolynomial.eval x P) ∧
    S.IsTPrivateUniform t ∧
    S.IsTPrivate t ∧
    (t < p → ∀ s ≤ t, S.IsTPrivateUniform s ∧ S.IsTPrivate s) := by
  intro S
  have hbij : ∀ (x : Fin n → ZMod p) (ι : Fin t → Fin (d * t + 1)), Function.Injective ι →
      Function.Bijective (fun r : S.R => fun m : Fin t => S.query x r (ι m)) := by
    intro x ι hinj
    exact bf90_degree_t_curve_bijective x (fun m => canonicalAlpha p (d * t + 1) (ι m))
      ((canonicalAlpha_injective hp).comp hinj) (fun m => canonicalAlpha_ne_zero hp (ι m))
  have hunif : S.IsTPrivateUniform t := S.isTPrivateUniform_of_bijective hbij
  have hpriv : S.IsTPrivate t := S.isTPrivate_of_isTPrivateUniform ⟨fun _ => 0⟩ hunif
  refine ⟨S.zero_error, hunif, hpriv, ?_⟩
  intro htp s hst
  have hunif_s : S.IsTPrivateUniform s := by
    intro x ι hinj (q : Fin s → (Fin n → ZMod p))
    obtain ⟨S', hS'inj, hS'nz, hS'ext⟩ := extend_nonzero_injective_tuple hst htp
      (fun m => canonicalAlpha p (d * t + 1) (ι m))
      ((canonicalAlpha_injective hp).comp hinj)
      (fun m => canonicalAlpha_ne_zero hp (ι m))
    have hsub := bf90_degree_t_curve_subcoalition_uniform hst x S' hS'inj hS'nz q
    have hfilt_eq :
        (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
          (fun m : Fin s => curveEval x r (canonicalAlpha p (d * t + 1) (ι m))) = q)) =
        (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
          (fun m : Fin s => curveEval x r (S' (Fin.castLE hst m))) = q)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfn : (fun m : Fin s => curveEval x r (canonicalAlpha p (d * t + 1) (ι m))) =
          (fun m : Fin s => curveEval x r (S' (Fin.castLE hst m))) := by
        ext m i
        simp [hS'ext m]
      rw [hfn]
    change (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
      (fun m : Fin s => curveEval x r (canonicalAlpha p (d * t + 1) (ι m))) = q)).card *
        (Fintype.card (Fin n → ZMod p)) ^ s = Fintype.card (Fin t → (Fin n → ZMod p))
    rw [hfilt_eq]
    exact hsub
  exact ⟨hunif_s, S.isTPrivate_of_isTPrivateUniform ⟨fun _ => 0⟩ hunif_s⟩

/-- **Local Random Self-Reducibility (`bf90_local_random_self_reducibility`):**
Specializing `bf90_degree_d_t_private_hiding` to `t = 1` shows that every degree-`≤ d` polynomial
`P` over `ZMod p` (`d + 1 < p`) admits a `(d + 1)`-query non-adaptive random self-reduction in
which every single query is identically uniform over `(ZMod p)^n`. -/
theorem bf90_local_random_self_reducibility {p n d : ℕ} [Fact p.Prime]
    (hp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d) :
    let α := canonicalAlpha p (d + 1)
    (∀ (x r : Fin n → ZMod p),
      ∑ j : Fin (d + 1), lagrangeZeroCoeff α j * MvPolynomial.eval (lineEval x r (α j)) P =
        MvPolynomial.eval x P) ∧
    (∀ (x : Fin n → ZMod p) (j : Fin (d + 1)) (q : Fin n → ZMod p),
      (Finset.univ.filter (fun r : Fin n → ZMod p => lineEval x r (α j) = q)).card = 1) := by
  intro α
  refine ⟨?_, fun x j q => bf90_random_line_pointwise_uniform x (canonicalAlpha_ne_zero hp j) q⟩
  intro x r
  let g := restrictPolyToLine P x r
  have hg_deg : g.natDegree ≤ d := (restrictPolyToLine_natDegree_le P x r).trans hdeg
  have hlag := bf90_lagrange_zero_interp α (canonicalAlpha_injective hp) g hg_deg
  have heval_j : ∀ j : Fin (d + 1), g.eval (α j) = MvPolynomial.eval (lineEval x r (α j)) P :=
    fun j => restrictPolyToLine_eval P x r (α j)
  have heval_0 : g.eval 0 = MvPolynomial.eval x P := restrictPolyToLine_eval_zero P x r
  simpa [heval_j, heval_0] using hlag

/-- Set of inputs in `(ZMod p)^n` where an imperfect oracle `O` disagrees with polynomial `P`. -/
noncomputable def oracleErrorSet {p n : ℕ} [Fact p.Prime]
    (O : (Fin n → ZMod p) → ZMod p) (P : MvPolynomial (Fin n) (ZMod p)) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun u => O u ≠ MvPolynomial.eval u P)

/-- **Worst-Case-to-Average-Case Reduction (`bf90_worst_case_to_average_case`):**
Given any degree-`≤ d` polynomial `P : MvPolynomial (Fin n) (ZMod p)` (`d + 1 < p`) and any
imperfect oracle `O : (Fin n → ZMod p) → ZMod p`, for EVERY worst-case input `x ∈ (ZMod p)^n`,
the number of random slopes `r ∈ (ZMod p)^n` on which the `(d + 1)`-query Lagrange reconstruction
returns the exact value `P(x)` is at least `p ^ n - (d + 1) * |Err(O, P)|`. -/
theorem bf90_worst_case_to_average_case {p n d : ℕ} [Fact p.Prime]
    (hp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (O : (Fin n → ZMod p) → ZMod p) (x : Fin n → ZMod p) :
    let α := canonicalAlpha p (d + 1)
    let good := Finset.univ.filter (fun r : Fin n → ZMod p =>
      ∑ j : Fin (d + 1), lagrangeZeroCoeff α j * O (lineEval x r (α j)) = MvPolynomial.eval x P)
    p ^ n ≤ good.card + (d + 1) * (oracleErrorSet O P).card := by
  intro α good
  let badj : Fin (d + 1) → Finset (Fin n → ZMod p) := fun j =>
    Finset.univ.filter (fun r : Fin n → ZMod p => lineEval x r (α j) ∈ oracleErrorSet O P)
  let badUnion : Finset (Fin n → ZMod p) := Finset.univ.biUnion badj
  have hcard_badj : ∀ j : Fin (d + 1), (badj j).card = (oracleErrorSet O P).card := by
    intro j
    have hbij := bf90_random_line_bijective x (canonicalAlpha_ne_zero hp j)
    let e := Equiv.ofBijective (fun r : Fin n → ZMod p => lineEval x r (α j)) hbij
    refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      exact (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h
      exact e.injective h
    · intro u hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      simp only [badj, Finset.mem_filter, Finset.mem_univ, true_and]
      change e (e.symm u) ∈ oracleErrorSet O P
      rw [e.apply_symm_apply]
      exact hu
  have hbad_le : badUnion.card ≤ (d + 1) * (oracleErrorSet O P).card := by
    calc badUnion.card
        ≤ ∑ j : Fin (d + 1), (badj j).card := Finset.card_biUnion_le
      _ = ∑ _j : Fin (d + 1), (oracleErrorSet O P).card :=
          Finset.sum_congr rfl fun j _ => hcard_badj j
      _ = (d + 1) * (oracleErrorSet O P).card := by simp
  have hcover : (Finset.univ : Finset (Fin n → ZMod p)) ⊆ good ∪ badUnion := by
    intro r _
    by_cases hbad : r ∈ badUnion
    · exact Finset.mem_union_right _ hbad
    · apply Finset.mem_union_left
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      have hall_ok : ∀ j : Fin (d + 1),
          O (lineEval x r (α j)) = MvPolynomial.eval (lineEval x r (α j)) P := by
        intro j
        by_contra hne
        apply hbad
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
        simp only [badj, oracleErrorSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hne
      have hrec := (bf90_local_random_self_reducibility hp P hdeg).1 x r
      calc ∑ j : Fin (d + 1), lagrangeZeroCoeff α j * O (lineEval x r (α j))
          = ∑ j : Fin (d + 1),
              lagrangeZeroCoeff α j * MvPolynomial.eval (lineEval x r (α j)) P :=
            Finset.sum_congr rfl fun j _ => by rw [hall_ok j]
        _ = MvPolynomial.eval x P := hrec
  have hcard_univ : (Finset.univ : Finset (Fin n → ZMod p)).card = p ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hle1 : p ^ n ≤ (good ∪ badUnion).card := by
    rw [← hcard_univ]
    exact Finset.card_le_card hcover
  have hle2 : (good ∪ badUnion).card ≤ good.card + badUnion.card := Finset.card_union_le _ _
  omega

/-- **Two-Thirds Worst-Case Amplification Corollary (`bf90_worst_case_two_thirds_amplification`):**
If an imperfect oracle `O` errs on at most a `1 / (3 * (d + 1))` fraction of `(ZMod p)^n`, then for
EVERY worst-case input `x`, the `(d + 1)`-query random self-reduction outputs `P(x)` with
probability at least `2 / 3`. -/
theorem bf90_worst_case_two_thirds_amplification {p n d : ℕ} [Fact p.Prime]
    (hp : d + 1 < p) (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (O : (Fin n → ZMod p) → ZMod p)
    (herr : 3 * (d + 1) * (oracleErrorSet O P).card ≤ p ^ n)
    (x : Fin n → ZMod p) :
    let α := canonicalAlpha p (d + 1)
    let good := Finset.univ.filter (fun r : Fin n → ZMod p =>
      ∑ j : Fin (d + 1), lagrangeZeroCoeff α j * O (lineEval x r (α j)) = MvPolynomial.eval x P)
    2 * p ^ n ≤ 3 * good.card := by
  have hwc := bf90_worst_case_to_average_case hp P hdeg O x
  dsimp only at hwc ⊢
  have herr' : 3 * ((d + 1) * (oracleErrorSet O P).card) ≤ p ^ n := by
    simpa [Nat.mul_assoc] using herr
  omega

/-- The `n × n` permanent polynomial over `ZMod p` on flattened matrix coordinates `Fin (n * n)`. -/
noncomputable def permanentPoly (p n : ℕ) : MvPolynomial (Fin (n * n)) (ZMod p) :=
  ∑ σ : Equiv.Perm (Fin n),
    ∏ i : Fin n, MvPolynomial.X (finProdFinEquiv (i, σ i))

/-- The `n × n` permanent polynomial has total degree at most `n`. -/
theorem permanentPoly_totalDegree_le (p n : ℕ) :
    (permanentPoly p n).totalDegree ≤ n := by
  unfold permanentPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  calc (∏ i : Fin n, (MvPolynomial.X (finProdFinEquiv (i, σ i)) :
          MvPolynomial (Fin (n * n)) (ZMod p))).totalDegree
      ≤ ∑ i : Fin n, (MvPolynomial.X (finProdFinEquiv (i, σ i)) :
          MvPolynomial (Fin (n * n)) (ZMod p)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => mvPoly_totalDegree_X_le _
    _ = n := by simp

/-- **Lipton / Beaver–Feigenbaum Permanent Random Self-Reducibility & `t`-Private Hiding
(`bf90_permanent_random_self_reducible`):**
For every prime `p > n * t + 1`, the `n × n` permanent over `ZMod p` admits a `(n * t + 1)`-oracle
`t`-private zero-error instance-hiding scheme; in particular (`t = 1`, `p > n + 1`), it is
`(n + 1)`-locally random self-reducible with exact worst-case-to-average-case amplification. -/
theorem bf90_permanent_random_self_reducible {p n t : ℕ} [Fact p.Prime]
    (hp : n * t + 1 < p) :
    let S := bf90DegreeDTPrivateScheme hp (permanentPoly p n) (permanentPoly_totalDegree_le p n)
    (∀ x r, S.reconstruct (fun j => S.oracle j (S.query x r j)) =
      MvPolynomial.eval x (permanentPoly p n)) ∧
    S.IsTPrivateUniform t ∧
    S.IsTPrivate t := by
  have h := bf90_degree_d_t_private_hiding hp (permanentPoly p n) (permanentPoly_totalDegree_le p n)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## Section 6: Flagship Theorem 3 — Constant-Error Fault Tolerance & Berlekamp–Welch Decoding -/

/-- Number of evaluation points `α_j` where polynomial `P` agrees with observed answers `y`. -/
def polyAgreementCount {p k : ℕ} (α : Fin k → ZMod p) (P : Polynomial (ZMod p))
    (y : Fin k → ZMod p) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => P.eval (α j) = y j)).card

/-- Number of corrupted evaluation points `α_j` where `y j ≠ P.eval (α j)`. -/
def polyErrorCount {p k : ℕ} (α : Fin k → ZMod p) (P : Polynomial (ZMod p))
    (y : Fin k → ZMod p) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => P.eval (α j) ≠ y j)).card

/-- Agreement count plus error count equals the total number of oracles `k`. -/
theorem polyAgreementCount_add_errorCount {p k : ℕ} (α : Fin k → ZMod p)
    (P : Polynomial (ZMod p)) (y : Fin k → ZMod p) :
    polyAgreementCount α P y + polyErrorCount α P y = k := by
  unfold polyAgreementCount polyErrorCount
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun j : Fin k => P.eval (α j) = y j)
  simpa using h

/-- **Unique Decoding Under `e` Adversarial Corruptions (`bf90_fault_tolerant_unique_poly`):**
Over `k = d + 1 + 2 * e` distinct evaluation points `α`, any two polynomials `P₁, P₂` of degree
`≤ d` that each agree with `y` on at least `d + 1 + e` points are identically equal (`P₁ = P₂`).
-/
theorem bf90_fault_tolerant_unique_poly {p d e : ℕ} [Fact p.Prime]
    (α : Fin (d + 1 + 2 * e) → ZMod p) (hinj : Function.Injective α)
    (y : Fin (d + 1 + 2 * e) → ZMod p)
    (P₁ P₂ : Polynomial (ZMod p)) (hP₁ : P₁.natDegree ≤ d) (hP₂ : P₂.natDegree ≤ d)
    (ha₁ : d + 1 + e ≤ polyAgreementCount α P₁ y)
    (ha₂ : d + 1 + e ≤ polyAgreementCount α P₂ y) :
    P₁ = P₂ := by
  let S₁ := Finset.univ.filter (fun j : Fin (d + 1 + 2 * e) => P₁.eval (α j) = y j)
  let S₂ := Finset.univ.filter (fun j : Fin (d + 1 + 2 * e) => P₂.eval (α j) = y j)
  have hu : (S₁ ∪ S₂).card ≤ d + 1 + 2 * e := by
    calc (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (Fin (d + 1 + 2 * e))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = d + 1 + 2 * e := by simp
  have hinter : d + 1 ≤ (S₁ ∩ S₂).card := by
    have hinc := Finset.card_union_add_card_inter S₁ S₂
    change d + 1 + e ≤ S₁.card at ha₁
    change d + 1 + e ≤ S₂.card at ha₂
    omega
  by_contra hne
  have hdiff_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (S₁ ∩ S₂).image α ⊆ (P₁ - P₂).roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne]
    have h1 : P₁.eval (α j) = y j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    have h2 : P₂.eval (α j) = y j := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    simp [h1, h2]
  have himg_card : ((S₁ ∩ S₂).image α).card = (S₁ ∩ S₂).card :=
    Finset.card_image_of_injective _ hinj
  have hroots_le : (P₁ - P₂).roots.toFinset.card ≤ d := by
    calc (P₁ - P₂).roots.toFinset.card
        ≤ (P₁ - P₂).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P₁ - P₂).natDegree := Polynomial.card_roots' _
      _ ≤ max P₁.natDegree P₂.natDegree := Polynomial.natDegree_sub_le P₁ P₂
      _ ≤ d := max_le hP₁ hP₂
  have hle : d + 1 ≤ d := by
    calc d + 1 ≤ (S₁ ∩ S₂).card := hinter
      _ = ((S₁ ∩ S₂).image α).card := himg_card.symm
      _ ≤ (P₁ - P₂).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ d := hroots_le
  omega

/-- **Berlekamp–Welch Error-Locator Key Equation (`bf90_berlekamp_welch_key_equation`):**
Over `k = d + 1 + 2 * e` distinct evaluation points `α` with `P.natDegree ≤ d` and at most `e`
corruptions in `y`:
1. (**Existence**) There exists a nonzero error-locator polynomial `E` (`E.natDegree ≤ e`,
   `E.eval 0 ≠ 0` when all `α_j ≠ 0`) and `Q = P * E` (`Q.natDegree ≤ d + e`) satisfying the
   linear key equation `Q(α_j) = y_j · E(α_j)` for ALL `j`.
2. (**Soundness / Uniqueness**) Every nonzero solution `(Q', E')` with `Q'.natDegree ≤ d + e`,
   `E'.natDegree ≤ e`, and `∀ j, Q'(α_j) = y_j · E'(α_j)` satisfies `Q' = P * E'` identically!
   In particular, `Q'.eval 0 = P.eval 0 * E'.eval 0` (so `Q'(0) / E'(0) = P(0)` whenever
   `E'(0) ≠ 0`). -/
theorem bf90_berlekamp_welch_key_equation {p d e : ℕ} [Fact p.Prime]
    (α : Fin (d + 1 + 2 * e) → ZMod p) (hinj : Function.Injective α)
    (hnz : ∀ j, α j ≠ 0)
    (P : Polynomial (ZMod p)) (hP : P.natDegree ≤ d)
    (y : Fin (d + 1 + 2 * e) → ZMod p) (herr : polyErrorCount α P y ≤ e) :
    (∃ Q E : Polynomial (ZMod p),
      E ≠ 0 ∧ E.eval 0 ≠ 0 ∧ E.natDegree ≤ e ∧ Q.natDegree ≤ d + e ∧
      (∀ j, Q.eval (α j) = y j * E.eval (α j)) ∧ Q = P * E) ∧
    (∀ Q' E' : Polynomial (ZMod p),
      E' ≠ 0 → E'.natDegree ≤ e → Q'.natDegree ≤ d + e →
      (∀ j, Q'.eval (α j) = y j * E'.eval (α j)) →
      Q' = P * E' ∧ Q'.eval 0 = P.eval 0 * E'.eval 0) := by
  constructor
  · let bad := Finset.univ.filter (fun j : Fin (d + 1 + 2 * e) => P.eval (α j) ≠ y j)
    let E : Polynomial (ZMod p) := ∏ j ∈ bad, (Polynomial.X - Polynomial.C (α j))
    let Q : Polynomial (ZMod p) := P * E
    have hE_ne : E ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact Polynomial.X_sub_C_ne_zero (α j)
    have hE_zero : E.eval 0 ≠ 0 := by
      unfold E
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro j _
      simp [hnz j]
    have hE_deg : E.natDegree ≤ e := by
      calc E.natDegree
          ≤ ∑ j ∈ bad, (Polynomial.X - Polynomial.C (α j)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ bad, 1 := by
            apply Finset.sum_le_sum
            intro j _
            rw [Polynomial.natDegree_X_sub_C]
        _ = bad.card := by simp
        _ ≤ e := herr
    have hQ_deg : Q.natDegree ≤ d + e :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hE_deg)
    refine ⟨Q, E, hE_ne, hE_zero, hE_deg, hQ_deg, ?_, rfl⟩
    intro j
    by_cases hj : j ∈ bad
    · have hEj : E.eval (α j) = 0 := by
        unfold E
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hj (by simp)
      simp [Q, hEj]
    · have heq : P.eval (α j) = y j := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [Q, heq]
  · intro Q' E' _ hE'deg hQ'deg hkey
    let good := Finset.univ.filter (fun j : Fin (d + 1 + 2 * e) => P.eval (α j) = y j)
    have hgood_ge : d + 1 + e ≤ good.card := by
      have htot := polyAgreementCount_add_errorCount α P y
      change good.card + polyErrorCount α P y = d + 1 + 2 * e at htot
      omega
    have hdiff_deg : (Q' - P * E').natDegree ≤ d + e := by
      refine (Polynomial.natDegree_sub_le Q' (P * E')).trans (max_le hQ'deg ?_)
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hE'deg)
    have hEq : Q' = P * E' := by
      by_contra hne
      have hdiff_ne : Q' - P * E' ≠ 0 := sub_ne_zero.mpr hne
      have hsub : good.image α ⊆ (Q' - P * E').roots.toFinset := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne]
        have hPj : P.eval (α j) = y j := (Finset.mem_filter.mp hj).2
        simp [hkey j, hPj]
      have himg : (good.image α).card = good.card := Finset.card_image_of_injective _ hinj
      have hle : d + 1 + e ≤ d + e := by
        calc d + 1 + e ≤ good.card := hgood_ge
          _ = (good.image α).card := himg.symm
          _ ≤ (Q' - P * E').roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (Q' - P * E').roots.card := Multiset.toFinset_card_le _
          _ ≤ (Q' - P * E').natDegree := Polynomial.card_roots' _
          _ ≤ d + e := hdiff_deg
      omega
    exact ⟨hEq, by rw [hEq, Polynomial.eval_mul]⟩

/-- Computable Lagrange interpolation evaluation at an arbitrary point `z : ZMod p` from `m`
distinct nodes `β : Fin m → ZMod p` and values `v : Fin m → ZMod p`. -/
def lagrangeEvalAt {p m : ℕ} (β v : Fin m → ZMod p) (z : ZMod p) : ZMod p :=
  ∑ j : Fin m, v j * ∏ i ∈ Finset.univ.erase j, zmodInv p (β j - β i) * (z - β i)

/-- `lagrangeEvalAt β v z` agrees identically with `(lagrangeInterpPoly β v).eval z`. -/
theorem lagrangeEvalAt_eq_eval {p m : ℕ} (β v : Fin m → ZMod p) (z : ZMod p) :
    lagrangeEvalAt β v z = (lagrangeInterpPoly β v).eval z := by
  unfold lagrangeEvalAt lagrangeInterpPoly lagrangeBasisPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp

/-- Helper indexing into a list `L : List (Fin k)` of length `m` as a function `Fin m → Fin k`. -/
def listToFinFn {k m : ℕ} (L : List (Fin k)) (hL : L.length = m) : Fin m → Fin k :=
  fun i => L[i.val]'(by omega)

/-- Check whether a candidate `(d + 1)`-subset `L` of `Fin (d + 1 + 2 * e)` interpolates to a
degree-`≤ d` polynomial agreeing with `y` on at least `d + 1 + e` points. -/
def isConsistentSubset {p d e : ℕ} (α y : Fin (d + 1 + 2 * e) → ZMod p)
    (L : List (Fin (d + 1 + 2 * e))) : Bool :=
  if hL : L.length = d + 1 then
    let idx := listToFinFn L hL
    let β : Fin (d + 1) → ZMod p := fun i => α (idx i)
    let v : Fin (d + 1) → ZMod p := fun i => y (idx i)
    let agrees := (Finset.univ.filter (fun j : Fin (d + 1 + 2 * e) =>
      lagrangeEvalAt β v (α j) = y j)).card
    decide (d + 1 + e ≤ agrees)
  else
    false

/-- **Computable Fault-Tolerant Decoder (`bf90FaultTolerantDecode`):**
Searches all `(d + 1)`-element sublists of `Fin (d + 1 + 2 * e)` for one whose degree-`≤ d`
Lagrange interpolant agrees with `y` on at least `d + 1 + e` points, and returns its value at
`0`. Returns `0` if no consistent degree-`≤ d` polynomial exists. -/
def bf90FaultTolerantDecode {p d e : ℕ} (α y : Fin (d + 1 + 2 * e) → ZMod p) : ZMod p :=
  match (List.sublistsLen (d + 1) (List.finRange (d + 1 + 2 * e))).find?
      (isConsistentSubset α y) with
  | none => 0
  | some L =>
    if hL : L.length = d + 1 then
      let idx := listToFinFn L hL
      lagrangeEvalAt (fun i => α (idx i)) (fun i => y (idx i)) 0
    else
      0

/-- **Exact Correctness of `bf90FaultTolerantDecode` (`bf90_fault_tolerant_decode_correct`):**
Whenever `P : Polynomial (ZMod p)` has degree `≤ d` and at most `e` of the `d + 1 + 2 * e`
entries of `y` are corrupted, `bf90FaultTolerantDecode α y = P.eval 0` deterministically! -/
theorem bf90_fault_tolerant_decode_correct {p d e : ℕ} [Fact p.Prime]
    (α : Fin (d + 1 + 2 * e) → ZMod p) (hinj : Function.Injective α)
    (P : Polynomial (ZMod p)) (hP : P.natDegree ≤ d)
    (y : Fin (d + 1 + 2 * e) → ZMod p) (herr : polyErrorCount α P y ≤ e) :
    bf90FaultTolerantDecode α y = P.eval 0 := by
  let cands := List.sublistsLen (d + 1) (List.finRange (d + 1 + 2 * e))
  have hgood_card : d + 1 + e ≤ polyAgreementCount α P y := by
    have htot := polyAgreementCount_add_errorCount α P y
    omega
  -- Extract a `(d + 1)`-element sublist of `List.finRange (d + 1 + 2 * e)` of uncorrupted indices.
  let goodList := (List.finRange (d + 1 + 2 * e)).filter (fun j => decide (P.eval (α j) = y j))
  have hgoodList_nodup : goodList.Nodup := (List.nodup_finRange _).filter _
  have hgoodList_len : d + 1 ≤ goodList.length := by
    have hcard_eq : goodList.length = polyAgreementCount α P y := by
      rw [← List.toFinset_card_of_nodup hgoodList_nodup]
      unfold polyAgreementCount
      congr 1
      ext j
      simp [goodList]
    omega
  let L₀ := goodList.take (d + 1)
  have hL₀_sub_good : List.Sublist L₀ goodList := List.take_sublist _ _
  have hL₀_sub : List.Sublist L₀ (List.finRange (d + 1 + 2 * e)) :=
    hL₀_sub_good.trans (List.filter_sublist)
  have hL₀_len : L₀.length = d + 1 := by
    simp [L₀, Nat.min_eq_left hgoodList_len]
  have hL₀_mem : L₀ ∈ cands :=
    List.mem_sublistsLen.mpr ⟨hL₀_sub, hL₀_len⟩
  have hL₀_nodup : L₀.Nodup := hL₀_sub.nodup (List.nodup_finRange _)
  have hL₀_ok : isConsistentSubset α y L₀ = true := by
    unfold isConsistentSubset
    simp only [hL₀_len, ↓reduceDIte]
    have hidx_inj : Function.Injective (listToFinFn L₀ hL₀_len) := by
      intro i₁ i₂ heq
      have hnd := List.nodup_iff_injective_get.mp hL₀_nodup
      have hget : L₀.get ⟨i₁.val, by omega⟩ = L₀.get ⟨i₂.val, by omega⟩ := heq
      have hfin := hnd hget
      have hval : i₁.val = i₂.val := congrArg (fun k : Fin L₀.length => k.val) hfin
      exact Fin.ext hval
    have hβ_inj : Function.Injective (fun i => α (listToFinFn L₀ hL₀_len i)) :=
      hinj.comp hidx_inj
    have hv_eq : ∀ i : Fin (d + 1),
        y (listToFinFn L₀ hL₀_len i) = P.eval (α (listToFinFn L₀ hL₀_len i)) := by
      intro i
      have hmem : listToFinFn L₀ hL₀_len i ∈ L₀ := List.getElem_mem _
      have hmem_good : listToFinFn L₀ hL₀_len i ∈ goodList := hL₀_sub_good.subset hmem
      have hdec := (List.mem_filter.mp hmem_good).2
      exact (of_decide_eq_true hdec).symm
    have hinterp_eq :
        lagrangeInterpPoly (fun i => α (listToFinFn L₀ hL₀_len i))
          (fun i => y (listToFinFn L₀ hL₀_len i)) = P := by
      have hfn : (fun i => y (listToFinFn L₀ hL₀_len i)) =
          (fun i => P.eval (α (listToFinFn L₀ hL₀_len i))) := funext hv_eq
      rw [hfn]
      exact lagrange_interp_eq_of_natDegree_le _ hβ_inj P hP
    have hev : ∀ j : Fin (d + 1 + 2 * e),
        lagrangeEvalAt (fun i => α (listToFinFn L₀ hL₀_len i))
          (fun i => y (listToFinFn L₀ hL₀_len i)) (α j) = P.eval (α j) := by
      intro j
      rw [lagrangeEvalAt_eq_eval, hinterp_eq]
    simp only [decide_eq_true_eq]
    have hfilt_eq :
        (Finset.univ.filter (fun j : Fin (d + 1 + 2 * e) =>
          lagrangeEvalAt (fun i => α (listToFinFn L₀ hL₀_len i))
            (fun i => y (listToFinFn L₀ hL₀_len i)) (α j) = y j)) =
        (Finset.univ.filter (fun j : Fin (d + 1 + 2 * e) => P.eval (α j) = y j)) := by
      ext j
      simp [hev j]
    rw [hfilt_eq]
    exact hgood_card
  have hfind_isSome : (cands.find? (isConsistentSubset α y)).isSome :=
    List.find?_isSome.mpr ⟨L₀, hL₀_mem, hL₀_ok⟩
  obtain ⟨L, hL_find⟩ := Option.isSome_iff_exists.mp hfind_isSome
  have hL_mem : L ∈ cands := List.mem_of_find?_eq_some hL_find
  have hL_ok : isConsistentSubset α y L = true := List.find?_some hL_find
  obtain ⟨_, hL_len⟩ := List.mem_sublistsLen.mp hL_mem
  unfold bf90FaultTolerantDecode
  change (match cands.find? (isConsistentSubset α y) with
    | none => 0
    | some M =>
      if hM : M.length = d + 1 then
        let idx := listToFinFn M hM
        lagrangeEvalAt (fun i => α (idx i)) (fun i => y (idx i)) 0
      else 0) = P.eval 0
  rw [hL_find]
  dsimp only
  simp only [hL_len, ↓reduceDIte]
  let idx := listToFinFn L hL_len
  let Q := lagrangeInterpPoly (fun i => α (idx i)) (fun i => y (idx i))
  have hQ_deg : Q.natDegree ≤ d := by
    simpa [Q] using lagrangeInterpPoly_natDegree_le (fun i => α (idx i)) (fun i => y (idx i))
  have hQ_agree : d + 1 + e ≤ polyAgreementCount α Q y := by
    unfold isConsistentSubset at hL_ok
    simp only [hL_len, ↓reduceDIte] at hL_ok
    have hdec := of_decide_eq_true hL_ok
    simpa [polyAgreementCount, Q, idx, lagrangeEvalAt_eq_eval] using hdec
  have hQP : Q = P := bf90_fault_tolerant_unique_poly α hinj y Q P hQ_deg hP hQ_agree hgood_card
  rw [lagrangeEvalAt_eq_eval]
  exact congrArg (fun R => R.eval 0) hQP

/-- **Flagship Theorem 3 (Constant-Error Fault-Tolerant Oversampling & Berlekamp–Welch Decoding
— `bf90_fault_tolerant_oversampling`):**
For every degree-`≤ d` multivariate polynomial `P : MvPolynomial (Fin n) (ZMod p)`, privacy
threshold `t`, and adversarial corruption budget `e` with `d * t + 1 + 2 * e < p`:
Using `k = d * t + 1 + 2 * e` non-communicating oracles queried on a random degree-`t` curve
`curveEval x r (α_j)`,
1. (**Exact `e`-Fault-Tolerant Recovery**) For EVERY input `x`, EVERY randomness `r`, and EVERY
   adversarially corrupted oracle response vector `y` differing from the honest answers
   `P(curveEval x r (α_j))` in at most `e` coordinates, `bf90FaultTolerantDecode α y = P(x)`
   deterministically!
2. (**Unique Polynomial & Berlekamp–Welch Recovery**) The underlying univariate degree-`≤ d * t`
   curve polynomial `g(z) = P(curveEval x r z)` is uniquely determined by `y` and satisfies the
   Berlekamp–Welch error-locator key equation `Q(α_j) = y_j · E(α_j)`;
3. (**Uncompromised `t`-Privacy**) Every coalition of `t` distinct oracles sees the exact uniform
   distribution over `((ZMod p)^n)^t`, leaking `0` bits about `x`. -/
theorem bf90_fault_tolerant_oversampling {p n d t e : ℕ} [Fact p.Prime]
    (hp : d * t + 1 + 2 * e < p)
    (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d) :
    let k := d * t + 1 + 2 * e
    let α := canonicalAlpha p k
    (∀ (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p)) (y : Fin k → ZMod p),
      (Finset.univ.filter (fun j : Fin k => MvPolynomial.eval (curveEval x r (α j)) P ≠ y j)).card ≤ e →
      bf90FaultTolerantDecode (d := d * t) (e := e) α y = MvPolynomial.eval x P) ∧
    (∀ (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p)) (y : Fin k → ZMod p),
      (Finset.univ.filter (fun j : Fin k => MvPolynomial.eval (curveEval x r (α j)) P ≠ y j)).card ≤ e →
      ∃ Q E : Polynomial (ZMod p),
        E ≠ 0 ∧ E.eval 0 ≠ 0 ∧ E.natDegree ≤ e ∧ Q.natDegree ≤ d * t + e ∧
        (∀ j, Q.eval (α j) = y j * E.eval (α j)) ∧ Q.eval 0 = MvPolynomial.eval x P * E.eval 0) ∧
    (∀ (x : Fin n → ZMod p) (ι : Fin t → Fin k), Function.Injective ι →
      ∀ (q : Fin t → (Fin n → ZMod p)),
        (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
          (fun m => curveEval x r (α (ι m))) = q)).card = 1) := by
  intro k α
  have hα_inj : Function.Injective α := canonicalAlpha_injective hp
  have hα_nz : ∀ j : Fin k, α j ≠ 0 := canonicalAlpha_ne_zero hp
  refine ⟨?_, ?_, ?_⟩
  · intro x r y herr
    let g := restrictPolyToCurve P x r
    have hg_deg : g.natDegree ≤ d * t :=
      (restrictPolyToCurve_natDegree_le P x r).trans (Nat.mul_le_mul_right t hdeg)
    have herr' : polyErrorCount α g y ≤ e := by
      unfold polyErrorCount
      simpa [g, restrictPolyToCurve_eval] using herr
    have hdec := bf90_fault_tolerant_decode_correct α hα_inj g hg_deg y herr'
    rw [restrictPolyToCurve_eval_zero] at hdec
    exact hdec
  · intro x r y herr
    let g := restrictPolyToCurve P x r
    have hg_deg : g.natDegree ≤ d * t :=
      (restrictPolyToCurve_natDegree_le P x r).trans (Nat.mul_le_mul_right t hdeg)
    have herr' : polyErrorCount α g y ≤ e := by
      unfold polyErrorCount
      simpa [g, restrictPolyToCurve_eval] using herr
    obtain ⟨Q, E, hEne, hE0, hEdeg, hQdeg, hkey, hQeq⟩ :=
      (bf90_berlekamp_welch_key_equation α hα_inj hα_nz g hg_deg y herr').1
    refine ⟨Q, E, hEne, hE0, hEdeg, hQdeg, hkey, ?_⟩
    rw [hQeq, Polynomial.eval_mul, restrictPolyToCurve_eval_zero]
  · intro x ι hinj q
    exact bf90_degree_t_curve_t_private x (fun m => α (ι m)) (hα_inj.comp hinj)
      (fun m => hα_nz (ι m)) q

end PNP.BF90UniversalHidingAndRandomSelfRedCore
