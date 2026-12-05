/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# Formal Power Series and Weighted Finite Automata Core (Schützenberger 1961)

This module develops the foundational algebra of noncommutative formal power series over a field `K`
and Weighted Finite Automata (`WFA α K n`), following M. P. Schützenberger, *"On the definition of a
family of automata"*, *Information and Control* **4**(2–3):245–270 (1961),
`doi:10.1016/s0019-9958(61)80020-x`.

## Main Definitions and Results

1. **Formal Power Series (`WordSeries α K := List α → K`):**
   - Operations `seriesZero`, `seriesOne`, `seriesWord`, `seriesLetter`, `seriesSmul`, `seriesAdd`,
     `seriesSub`, `seriesHadamard`, `seriesCauchy`, and `seriesStar` (for proper series `S [] = 0`).
   - Exact Cauchy-product algebra (`seriesCauchy_assoc`, distributivity, units) and fixed-point
     characterizations (`seriesStar_eq_one_add_left`, `seriesStar_eq_one_add_right`,
     `linear_fixed_point_eq_star_cauchy`, `seriesStar_unique_right`).
2. **Weighted Finite Automata (`WFA α K n`):**
   - Linear representations `(init, trans, final)` over `Fin n → K`, multi-symbol matrix product
     `transWord`, forward state vector `stateVec`, backward final vector `finalVec`, realized formal
     power series `wfaSeries`, and similarity invariance (`wfaSeries_conjugate`).
3. **Exact Algebraic Closure Constructions:**
   - Zero (`wfaZero`), unit (`wfaOne`), letter (`wfaLetter`), scalar multiple (`wfaSmul`), direct
     sum (`wfaAdd`, size `n₁ + n₂`), difference (`wfaSub`, size `n₁ + n₂`), Kronecker Hadamard
     product (`wfaHadamard`, size `n₁ * n₂`), Cauchy concatenation (`wfaConcat`, size `n₁ + n₂`),
     and Kleene star (`wfaStar`, size `n + 1` for proper series).
4. **Exact Embeddings of `DFA` and `NFA` into `WFA`:**
   - Deterministic indicator embedding (`dfaToWFA`, `dfaToWFAEquiv`) realizing `{0, 1}` indicator
     series over any field `K` (including `ℚ`).
   - Nondeterministic path-counting embedding (`nfaToWFA`) realizing exact accepting-path counts
     `nfaPathCount N w` over `K`, whose support over `ℚ` matches `N.accepts`.
-/

namespace PNP.Schutz61WeightedAutomataCore

open scoped Matrix BigOperators

/-! ## Section 1: Formal Power Series over a Field -/

/-- A noncommutative formal power series over alphabet `α` with coefficients in `K`. -/
abbrev WordSeries (α K : Type*) := List α → K

/-- Predicate asserting that a formal power series has zero constant term (`S [] = 0`). -/
def IsProper {α K : Type*} [Zero K] (S : WordSeries α K) : Prop :=
  S [] = 0

/-- The identically zero formal power series. -/
def seriesZero {α K : Type*} [Zero K] : WordSeries α K :=
  fun _ => 0

/-- The unit formal power series (`1` on the empty word `[]`, `0` elsewhere). -/
def seriesOne {α K : Type*} [Zero K] [One K] : WordSeries α K :=
  fun w => match w with
    | [] => 1
    | _ :: _ => 0

/-- The indicator formal power series of a single word `u`. -/
def seriesWord {α K : Type*} [DecidableEq α] [Zero K] [One K] (u : List α) : WordSeries α K :=
  fun w => if w = u then 1 else 0

/-- The indicator formal power series of a single letter `a`. -/
def seriesLetter {α K : Type*} [DecidableEq α] [Zero K] [One K] (a : α) : WordSeries α K :=
  seriesWord [a]

/-- Scalar multiplication of a formal power series by `c : K`. -/
def seriesSmul {α K : Type*} [Mul K] (c : K) (S : WordSeries α K) : WordSeries α K :=
  fun w => c * S w

/-- Pointwise sum of two formal power series. -/
def seriesAdd {α K : Type*} [Add K] (S T : WordSeries α K) : WordSeries α K :=
  fun w => S w + T w

/-- Pointwise difference of two formal power series. -/
def seriesSub {α K : Type*} [Sub K] (S T : WordSeries α K) : WordSeries α K :=
  fun w => S w - T w

/-- Pointwise (Hadamard) product of two formal power series. -/
def seriesHadamard {α K : Type*} [Mul K] (S T : WordSeries α K) : WordSeries α K :=
  fun w => S w * T w

/-- Cauchy (convolution) product of two formal power series:
`(seriesCauchy S T) w = ∑_{u ++ v = w} S u * T v`. -/
def seriesCauchy {α K : Type*} [AddCommMonoid K] [Mul K]
    (S T : WordSeries α K) : WordSeries α K :=
  fun w => ∑ i : Fin (w.length + 1), S (w.take i.1) * T (w.drop i.1)

/-- Kleene star of a formal power series, defined by length recursion (`S* [] = 1` and
`S* (a :: u) = ∑_{i ≤ |u|} S (a :: u.take i) * S* (u.drop i)`). For proper series (`S [] = 0`),
this is the unique solution to both `X = 1 + S · X` and `X = 1 + X · S`. -/
def seriesStar {α K : Type*} [Semiring K] (S : WordSeries α K) : WordSeries α K
  | [] => 1
  | a :: u =>
      ∑ i : Fin (u.length + 1),
        S (a :: u.take i.1) * seriesStar S (u.drop i.1)
termination_by w => w.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- `seriesZero` is proper. -/
@[simp] theorem isProper_seriesZero {α K : Type*} [Zero K] :
    IsProper (seriesZero (α := α) (K := K)) := rfl

/-- `seriesLetter a` is proper. -/
@[simp] theorem isProper_seriesLetter {α K : Type*} [DecidableEq α] [Zero K] [One K] (a : α) :
    IsProper (seriesLetter (K := K) a) := by
  simp [IsProper, seriesLetter, seriesWord]

/-- Value of `seriesOne` on `[]`. -/
@[simp] theorem seriesOne_nil {α K : Type*} [Zero K] [One K] :
    seriesOne (α := α) (K := K) [] = 1 := rfl

/-- Value of `seriesOne` on a nonempty word. -/
@[simp] theorem seriesOne_cons {α K : Type*} [Zero K] [One K] (a : α) (u : List α) :
    seriesOne (K := K) (a :: u) = 0 := rfl

/-- Value of `seriesStar S` on `[]`. -/
@[simp] theorem seriesStar_nil {α K : Type*} [Semiring K] (S : WordSeries α K) :
    seriesStar S [] = 1 := by
  simp [seriesStar]

/-- Value of `seriesStar S` on a nonempty word `a :: u`. -/
theorem seriesStar_cons {α K : Type*} [Semiring K] (S : WordSeries α K) (a : α) (u : List α) :
    seriesStar S (a :: u) =
      ∑ i : Fin (u.length + 1), S (a :: u.take i.1) * seriesStar S (u.drop i.1) := by
  rw [seriesStar]

/-- Cauchy product with `seriesZero` on the left is `seriesZero`. -/
@[simp] theorem seriesCauchy_zero_left {α K : Type*} [Semiring K] (T : WordSeries α K) :
    seriesCauchy seriesZero T = seriesZero := by
  funext w
  simp [seriesCauchy, seriesZero]

/-- Cauchy product with `seriesZero` on the right is `seriesZero`. -/
@[simp] theorem seriesCauchy_zero_right {α K : Type*} [Semiring K] (S : WordSeries α K) :
    seriesCauchy S seriesZero = seriesZero := by
  funext w
  simp [seriesCauchy, seriesZero]

/-- Cauchy product with `seriesOne` on the left is the identity. -/
@[simp] theorem seriesCauchy_one_left {α K : Type*} [Semiring K] (T : WordSeries α K) :
    seriesCauchy seriesOne T = T := by
  funext w
  simp only [seriesCauchy]
  rw [Fin.sum_univ_succ]
  have hrest :
      (∑ i : Fin w.length, seriesOne (w.take i.succ.1) * T (w.drop i.succ.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.1 < w.length := i.isLt
    have hne : w.take i.succ.1 ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_nil, Fin.val_succ] at hlen
      omega
    cases htake : w.take i.succ.1 with
    | nil => exact absurd htake hne
    | cons _ _ => simp [seriesOne]
  rw [hrest, add_zero]
  simp [seriesOne]

/-- Cauchy product with `seriesOne` on the right is the identity. -/
@[simp] theorem seriesCauchy_one_right {α K : Type*} [Semiring K] (S : WordSeries α K) :
    seriesCauchy S seriesOne = S := by
  funext w
  simp only [seriesCauchy]
  rw [Fin.sum_univ_castSucc]
  have hinit :
      (∑ i : Fin w.length, S (w.take i.castSucc.1) * seriesOne (w.drop i.castSucc.1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.1 < w.length := i.isLt
    have hne : w.drop i.castSucc.1 ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil, Fin.val_castSucc] at hlen
      omega
    cases hdrop : w.drop i.castSucc.1 with
    | nil => exact absurd hdrop hne
    | cons _ _ => simp [seriesOne]
  rw [hinit, zero_add]
  simp [seriesOne]

/-- Left distributivity of `seriesCauchy` over `seriesAdd`. -/
theorem seriesCauchy_add_left {α K : Type*} [Semiring K] (R S T : WordSeries α K) :
    seriesCauchy (seriesAdd R S) T = seriesAdd (seriesCauchy R T) (seriesCauchy S T) := by
  funext w
  simp only [seriesCauchy, seriesAdd, add_mul, Finset.sum_add_distrib]

/-- Right distributivity of `seriesCauchy` over `seriesAdd`. -/
theorem seriesCauchy_add_right {α K : Type*} [Semiring K] (R S T : WordSeries α K) :
    seriesCauchy R (seriesAdd S T) = seriesAdd (seriesCauchy R S) (seriesCauchy R T) := by
  funext w
  simp only [seriesCauchy, seriesAdd, mul_add, Finset.sum_add_distrib]

/-- Scalar multiplication pulls out of the left argument of `seriesCauchy`. -/
theorem seriesCauchy_smul_left {α K : Type*} [Semiring K] (c : K) (S T : WordSeries α K) :
    seriesCauchy (seriesSmul c S) T = seriesSmul c (seriesCauchy S T) := by
  funext w
  simp only [seriesCauchy, seriesSmul, Finset.mul_sum, mul_assoc]

/-- Scalar multiplication pulls out of the right argument of `seriesCauchy` over a commutative
semiring. -/
theorem seriesCauchy_smul_right {α K : Type*} [CommSemiring K] (c : K) (S T : WordSeries α K) :
    seriesCauchy S (seriesSmul c T) = seriesSmul c (seriesCauchy S T) := by
  funext w
  simp only [seriesCauchy, seriesSmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Associativity of the Cauchy product `seriesCauchy`. -/
theorem seriesCauchy_assoc {α K : Type*} [Semiring K] (R S T : WordSeries α K) :
    seriesCauchy (seriesCauchy R S) T = seriesCauchy R (seriesCauchy S T) := by
  funext w
  let P : Finset (Fin (w.length + 1) × Fin (w.length + 1)) :=
    Finset.univ.filter (fun p => p.1.1 ≤ p.2.1)
  have hlhs :
      seriesCauchy (seriesCauchy R S) T w =
        ∑ p ∈ P,
          R (w.take p.1.1) * S ((w.drop p.1.1).take (p.2.1 - p.1.1)) * T (w.drop p.2.1) := by
    simp only [seriesCauchy, Finset.sum_mul]
    rw [← Fintype.sum_sigma (f := fun (x : (i : Fin (w.length + 1)) × Fin ((w.take i.1).length + 1)) =>
      R ((w.take x.1.1).take x.2.1) * S ((w.take x.1.1).drop x.2.1) * T (w.drop x.1.1))]
    refine Finset.sum_bij
      (fun (x : (i : Fin (w.length + 1)) × Fin ((w.take i.1).length + 1)) _ =>
        (⟨x.2.1, by
            have h1 : x.2.1 ≤ (w.take x.1.1).length := Nat.lt_succ_iff.mp x.2.2
            have h2 : (w.take x.1.1).length ≤ w.length := by simp
            omega⟩, x.1))
      ?_ ?_ ?_ ?_
    · intro x _
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : x.2.1 ≤ (w.take x.1.1).length := Nat.lt_succ_iff.mp x.2.2
      have h2 : (w.take x.1.1).length = x.1.1 := List.length_take_of_le (Nat.lt_succ_iff.mp x.1.2)
      omega
    · intro x₁ _ x₂ _ heq
      have hfst : x₁.1 = x₂.1 := congrArg Prod.snd heq
      cases x₁ with
      | mk i₁ j₁ =>
        cases x₂ with
        | mk i₂ j₂ =>
          dsimp only at hfst
          subst hfst
          have hsnd : j₁.1 = j₂.1 := congrArg (fun p => p.1.1) heq
          congr 1
          exact Fin.ext hsnd
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hlen : (w.take p.2.1).length = p.2.1 :=
        List.length_take_of_le (Nat.lt_succ_iff.mp p.2.2)
      refine ⟨⟨p.2, ⟨p.1.1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
      ext <;> rfl
    · intro x _
      have hlen : (w.take x.1.1).length = x.1.1 :=
        List.length_take_of_le (Nat.lt_succ_iff.mp x.1.2)
      have hle : x.2.1 ≤ x.1.1 := by
        have h1 : x.2.1 ≤ (w.take x.1.1).length := Nat.lt_succ_iff.mp x.2.2
        omega
      rw [List.take_take, Nat.min_eq_left hle, List.drop_take]
  have hrhs :
      seriesCauchy R (seriesCauchy S T) w =
        ∑ p ∈ P,
          R (w.take p.1.1) * S ((w.drop p.1.1).take (p.2.1 - p.1.1)) * T (w.drop p.2.1) := by
    simp only [seriesCauchy, Finset.mul_sum]
    rw [← Fintype.sum_sigma (f := fun (x : (i : Fin (w.length + 1)) × Fin ((w.drop i.1).length + 1)) =>
      R (w.take x.1.1) * (S ((w.drop x.1.1).take x.2.1) * T ((w.drop x.1.1).drop x.2.1)))]
    refine Finset.sum_bij
      (fun (x : (i : Fin (w.length + 1)) × Fin ((w.drop i.1).length + 1)) _ =>
        (x.1, ⟨x.1.1 + x.2.1, by
            have h1 : x.2.1 ≤ (w.drop x.1.1).length := Nat.lt_succ_iff.mp x.2.2
            have h2 : (w.drop x.1.1).length = w.length - x.1.1 := List.length_drop
            have h3 : x.1.1 ≤ w.length := Nat.lt_succ_iff.mp x.1.2
            omega⟩))
      ?_ ?_ ?_ ?_
    · intro x _
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro x₁ _ x₂ _ heq
      have hfst : x₁.1 = x₂.1 := congrArg Prod.fst heq
      cases x₁ with
      | mk i₁ j₁ =>
        cases x₂ with
        | mk i₂ j₂ =>
          dsimp only at hfst
          subst hfst
          have hsnd : i₁.1 + j₁.1 = i₁.1 + j₂.1 := congrArg (fun p => p.2.1) heq
          congr 1
          exact Fin.ext (Nat.add_left_cancel hsnd)
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hlen : (w.drop p.1.1).length = w.length - p.1.1 := List.length_drop
      have h2 : p.2.1 ≤ w.length := Nat.lt_succ_iff.mp p.2.2
      refine ⟨⟨p.1, ⟨p.2.1 - p.1.1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · rfl
      · apply Fin.ext
        dsimp only
        omega
    · intro x _
      rw [Nat.add_sub_cancel_left, List.drop_drop, mul_assoc]
  rw [hlhs, hrhs]

/-- For a proper series `S`, `seriesStar S` satisfies the left fixed-point equation
`S* = 1 + S · S*`. -/
theorem seriesStar_eq_one_add_left {α K : Type*} [Semiring K] {S : WordSeries α K}
    (hS : IsProper S) :
    seriesStar S = seriesAdd seriesOne (seriesCauchy S (seriesStar S)) := by
  have hS0 : S [] = 0 := hS
  funext w
  cases w with
  | nil =>
      simp [seriesStar_nil, seriesAdd, seriesOne, seriesCauchy, hS0]
  | cons a u =>
      rw [seriesStar_cons]
      simp only [seriesAdd, seriesOne_cons, zero_add, seriesCauchy, List.length_cons]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.take_zero, List.drop_zero, hS0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.val_succ]

/-- For a proper series `S`, the left linear fixed-point equation `X = R + S · X` has at most one
solution. -/
theorem linear_fixed_point_unique_left {α K : Type*} [Semiring K] {S R X Y : WordSeries α K}
    (hS : IsProper S)
    (hX : X = seriesAdd R (seriesCauchy S X))
    (hY : Y = seriesAdd R (seriesCauchy S Y)) : X = Y := by
  have hS0 : S [] = 0 := hS
  funext w
  suffices h : ∀ n (v : List α), v.length = n → X v = Y v from h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    rw [hX, hY]
    simp only [seriesAdd, seriesCauchy]
    congr 1
    cases v with
    | nil =>
        simp [hS0]
    | cons a u =>
        simp only [List.length_cons]
        conv_lhs => rw [Fin.sum_univ_succ]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.take_zero, List.drop_zero, hS0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        apply ih (u.drop i.1).length _ (u.drop i.1) rfl
        simp only [List.length_drop, List.length_cons] at hv ⊢
        omega

/-- For a proper series `S`, any solution to `X = R + S · X` equals `S* · R`. -/
theorem linear_fixed_point_eq_star_cauchy {α K : Type*} [Semiring K] {S R X : WordSeries α K}
    (hS : IsProper S) (hX : X = seriesAdd R (seriesCauchy S X)) :
    X = seriesCauchy (seriesStar S) R := by
  apply linear_fixed_point_unique_left hS hX
  conv_lhs => rw [seriesStar_eq_one_add_left hS]
  rw [seriesCauchy_add_left, seriesCauchy_one_left, seriesCauchy_assoc]

/-- For a proper series `S`, `seriesStar S` also satisfies the right fixed-point equation
`S* = 1 + S* · S`. -/
theorem seriesStar_eq_one_add_right {α K : Type*} [Semiring K] {S : WordSeries α K}
    (hS : IsProper S) :
    seriesStar S = seriesAdd seriesOne (seriesCauchy (seriesStar S) S) := by
  apply linear_fixed_point_unique_left hS (seriesStar_eq_one_add_left hS)
  rw [seriesCauchy_add_right, seriesCauchy_one_right, ← seriesCauchy_assoc]
  have h1 : seriesAdd seriesOne (seriesAdd S (seriesCauchy (seriesCauchy S (seriesStar S)) S)) =
      seriesAdd seriesOne (seriesCauchy (seriesAdd seriesOne (seriesCauchy S (seriesStar S))) S) := by
    rw [seriesCauchy_add_left, seriesCauchy_one_left]
  rw [h1, ← seriesStar_eq_one_add_left hS]

/-- For a proper series `S`, the right linear fixed-point equation `X = R + X · S` has at most one
solution. -/
theorem linear_fixed_point_unique_right {α K : Type*} [Semiring K] {S R X Y : WordSeries α K}
    (hS : IsProper S)
    (hX : X = seriesAdd R (seriesCauchy X S))
    (hY : Y = seriesAdd R (seriesCauchy Y S)) : X = Y := by
  have hS0 : S [] = 0 := hS
  funext w
  suffices h : ∀ n (v : List α), v.length = n → X v = Y v from h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    rw [hX, hY]
    simp only [seriesAdd, seriesCauchy]
    congr 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, List.drop_length, hS0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply ih (v.take i.1).length _ (v.take i.1) rfl
    simp only [List.length_take]
    omega

/-- For a proper series `S`, any solution to `X = 1 + X · S` equals `seriesStar S`. -/
theorem seriesStar_unique_right {α K : Type*} [Semiring K] {S X : WordSeries α K}
    (hS : IsProper S) (hX : X = seriesAdd seriesOne (seriesCauchy X S)) :
    X = seriesStar S :=
  linear_fixed_point_unique_right hS hX (seriesStar_eq_one_add_right hS)

/-! ## Section 2: Weighted Finite Automata (`WFA α K n`) -/

/-- A concrete `n`-state Weighted Finite Automaton over alphabet `α` and coefficient ring/field `K`,
given by an initial row vector `init`, symbol transition matrices `trans`, and final column vector
`final`. -/
structure WFA (α K : Type*) (n : ℕ) where
  -- Initial row weight vector `α ∈ K^n`.
  init : Fin n → K
  -- Per-symbol `n × n` transition matrix `μ(a) ∈ K^{n × n}`.
  trans : α → Matrix (Fin n) (Fin n) K
  -- Final column weight vector `β ∈ K^n`.
  final : Fin n → K

/-- Multi-symbol transition matrix `μ(w) = μ(w₁) · ⋯ · μ(w_m)` of a `WFA`. -/
def WFA.transWord {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) :
    List α → Matrix (Fin n) (Fin n) K
  | [] => 1
  | a :: w => A.trans a * A.transWord w

/-- `transWord` of the empty word is the identity matrix. -/
@[simp] theorem WFA.transWord_nil {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) :
    A.transWord [] = 1 := rfl

/-- `transWord` of `a :: w` factors as `A.trans a * A.transWord w`. -/
@[simp] theorem WFA.transWord_cons {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (a : α) (w : List α) :
    A.transWord (a :: w) = A.trans a * A.transWord w := rfl

/-- `transWord` of a singleton word `[a]` equals `A.trans a`. -/
@[simp] theorem WFA.transWord_singleton {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (a : α) :
    A.transWord [a] = A.trans a := by
  simp [WFA.transWord]

/-- `transWord` is a monoid homomorphism from `List α` to `Matrix (Fin n) (Fin n) K`. -/
theorem WFA.transWord_append {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (u v : List α) :
    A.transWord (u ++ v) = A.transWord u * A.transWord v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Matrix.mul_assoc]

/-- Right-appending a single symbol multiplies `transWord` on the right by `A.trans a`. -/
@[simp] theorem WFA.transWord_concat {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (u : List α) (a : α) :
    A.transWord (u ++ [a]) = A.transWord u * A.trans a := by
  rw [WFA.transWord_append, WFA.transWord_singleton]

/-- Forward state row vector `A.init ᵥ* A.transWord w` reached after reading `w`. -/
def WFA.stateVec {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) (w : List α) : Fin n → K :=
  A.init ᵥ* A.transWord w

/-- Backward final column vector `A.transWord w *ᵥ A.final` for suffix `w`. -/
def WFA.finalVec {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) (w : List α) : Fin n → K :=
  A.transWord w *ᵥ A.final

/-- Formal power series realized by a `WFA`: `w ↦ (A.init ᵥ* A.transWord w) ⬝ᵥ A.final`. -/
def wfaSeries {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) : WordSeries α K :=
  fun w => dotProduct (A.stateVec w) A.final

/-- `stateVec` on `[]` is `A.init`. -/
@[simp] theorem WFA.stateVec_nil {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) :
    A.stateVec [] = A.init := by
  simp [WFA.stateVec]

/-- `stateVec` evolves by right-multiplication on word concatenation. -/
theorem WFA.stateVec_append {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (u v : List α) :
    A.stateVec (u ++ v) = A.stateVec u ᵥ* A.transWord v := by
  simp [WFA.stateVec, WFA.transWord_append, Matrix.vecMul_vecMul]

/-- `stateVec` evolves by right-multiplication by `A.trans a` on a single appended symbol. -/
@[simp] theorem WFA.stateVec_concat {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (u : List α) (a : α) :
    A.stateVec (u ++ [a]) = A.stateVec u ᵥ* A.trans a := by
  rw [WFA.stateVec_append, WFA.transWord_singleton]

/-- `finalVec` on `[]` is `A.final`. -/
@[simp] theorem WFA.finalVec_nil {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) :
    A.finalVec [] = A.final := by
  simp [WFA.finalVec]

/-- `finalVec` evolves by left-multiplication on symbol cons. -/
@[simp] theorem WFA.finalVec_cons {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (a : α) (w : List α) :
    A.finalVec (a :: w) = A.trans a *ᵥ A.finalVec w := by
  simp [WFA.finalVec, Matrix.mulVec_mulVec]

/-- `finalVec` evolves by left-multiplication on word concatenation. -/
theorem WFA.finalVec_append {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (u v : List α) :
    A.finalVec (u ++ v) = A.transWord u *ᵥ A.finalVec v := by
  simp [WFA.finalVec, WFA.transWord_append, Matrix.mulVec_mulVec]

/-- Constant term of `wfaSeries A` is `dotProduct A.init A.final`. -/
@[simp] theorem wfaSeries_nil {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) :
    wfaSeries A [] = dotProduct A.init A.final := by
  simp [wfaSeries]

/-- Alternative backward factorization `wfaSeries A w = dotProduct A.init (A.finalVec w)`. -/
theorem wfaSeries_eq_init_dot_finalVec {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (w : List α) :
    wfaSeries A w = dotProduct A.init (A.finalVec w) := by
  simp [wfaSeries, WFA.stateVec, WFA.finalVec, Matrix.dotProduct_mulVec]

/-- Bilateral Hankel factorization `wfaSeries A (u ++ v) = dotProduct (A.stateVec u) (A.finalVec v)`. -/
theorem wfaSeries_append {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (u v : List α) :
    wfaSeries A (u ++ v) = dotProduct (A.stateVec u) (A.finalVec v) := by
  simp [wfaSeries, WFA.stateVec_append, WFA.finalVec, Matrix.dotProduct_mulVec]

/-- Similarity conjugation of a `WFA` by a pair of matrices `P, Q` (intended as `P, P⁻¹`). -/
def WFA.conjugate {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (P Q : Matrix (Fin n) (Fin n) K) : WFA α K n where
  init := A.init ᵥ* Q
  trans := fun a => P * A.trans a * Q
  final := P *ᵥ A.final

/-- Conjugation by inverse matrices preserves `stateVec` up to right-multiplication by `Q`. -/
theorem WFA.stateVec_conjugate {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    {P Q : Matrix (Fin n) (Fin n) K} (hQP : Q * P = 1) (w : List α) :
    (A.conjugate P Q).stateVec w = A.stateVec w ᵥ* Q := by
  induction w using List.reverseRecOn with
  | nil => simp [WFA.conjugate]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat, WFA.stateVec_concat, ih]
      change (A.stateVec u ᵥ* Q) ᵥ* (P * A.trans a * Q) = (A.stateVec u ᵥ* A.trans a) ᵥ* Q
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Q P _, hQP, Matrix.one_mul]

/-- Similarity invariance: conjugating a `WFA` by inverse matrices `P, Q` leaves `wfaSeries`
unchanged. -/
theorem wfaSeries_conjugate {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    {P Q : Matrix (Fin n) (Fin n) K} (hQP : Q * P = 1) :
    wfaSeries (A.conjugate P Q) = wfaSeries A := by
  funext w
  rw [wfaSeries, WFA.stateVec_conjugate A hQP w]
  change (A.stateVec w ᵥ* Q) ⬝ᵥ (P *ᵥ A.final) = A.stateVec w ⬝ᵥ A.final
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQP, Matrix.vecMul_one]

/-! ## Section 3: Exact Algebraic Closure Constructions for `WFA` -/

/-- The `0`-state `WFA` realizing `seriesZero`. -/
def wfaZero {α K : Type*} [Zero K] : WFA α K 0 where
  init := Fin.elim0
  trans := fun _ i => Fin.elim0 i
  final := Fin.elim0

/-- `wfaZero` realizes `seriesZero`. -/
@[simp] theorem wfaZero_series {α K : Type*} [Semiring K] :
    wfaSeries (wfaZero (α := α) (K := K)) = seriesZero := by
  funext w
  simp [wfaSeries, seriesZero, dotProduct]

/-- The `1`-state `WFA` realizing `seriesOne`. -/
def wfaOne {α K : Type*} [Zero K] [One K] : WFA α K 1 where
  init := fun _ => 1
  trans := fun _ => 0
  final := fun _ => 1

/-- `wfaOne` realizes `seriesOne`. -/
@[simp] theorem wfaOne_series {α K : Type*} [Semiring K] :
    wfaSeries (wfaOne (α := α) (K := K)) = seriesOne := by
  funext w
  cases w with
  | nil => simp [wfaSeries, wfaOne, seriesOne, dotProduct]
  | cons a u =>
      simp [wfaSeries, WFA.stateVec, wfaOne, seriesOne, dotProduct]

/-- The `2`-state `WFA` realizing `seriesLetter a`. -/
def wfaLetter {α K : Type*} [DecidableEq α] [Zero K] [One K] (a : α) : WFA α K 2 where
  init := ![1, 0]
  trans := fun b => if b = a then !![0, 1; 0, 0] else 0
  final := ![0, 1]

/-- `wfaLetter a` realizes `seriesLetter a`. -/
@[simp] theorem wfaLetter_series {α K : Type*} [DecidableEq α] [Semiring K] (a : α) :
    wfaSeries (wfaLetter (K := K) a) = seriesLetter a := by
  funext w
  cases w with
  | nil =>
      simp [wfaSeries, wfaLetter, seriesLetter, seriesWord, dotProduct, Fin.sum_univ_two]
  | cons b u =>
      cases u with
      | nil =>
          by_cases hba : b = a
          · subst hba
            simp [wfaSeries, WFA.stateVec, wfaLetter, seriesLetter, seriesWord, dotProduct,
              Matrix.vecMul, Fin.sum_univ_two]
          · simp [wfaSeries, WFA.stateVec, wfaLetter, seriesLetter, seriesWord, hba, dotProduct,
              Matrix.vecMul]
      | cons c v =>
          have hmul : (wfaLetter (K := K) a).trans b * (wfaLetter (K := K) a).trans c = 0 := by
            by_cases hba : b = a <;> by_cases hca : c = a
            · simp only [wfaLetter, hba, hca, ite_true]
              ext i j
              fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
            · simp [wfaLetter, hba, hca]
            · simp [wfaLetter, hba, hca]
            · simp [wfaLetter, hba, hca]
          simp [wfaSeries, WFA.stateVec, ← Matrix.mul_assoc, hmul, seriesLetter, seriesWord]

/-- Scalar multiplication `c • A` of a `WFA`, preserving the state count `n`. -/
def wfaSmul {α K : Type*} [Mul K] {n : ℕ} (c : K) (A : WFA α K n) : WFA α K n where
  init := fun i => c * A.init i
  trans := A.trans
  final := A.final

/-- `wfaSmul c A` realizes `seriesSmul c (wfaSeries A)`. -/
@[simp] theorem wfaSmul_series {α K : Type*} [Semiring K] {n : ℕ} (c : K) (A : WFA α K n) :
    wfaSeries (wfaSmul c A) = seriesSmul c (wfaSeries A) := by
  funext w
  have htw : (wfaSmul c A).transWord w = A.transWord w := by
    induction w with
    | nil => rfl
    | cons a u ih =>
        rw [WFA.transWord_cons, WFA.transWord_cons, ih]
        rfl
  simp only [seriesSmul]
  rw [wfaSeries_eq_init_dot_finalVec, wfaSeries_eq_init_dot_finalVec]
  change (fun i => c * A.init i) ⬝ᵥ ((wfaSmul c A).transWord w *ᵥ A.final) =
    c * (A.init ⬝ᵥ (A.transWord w *ᵥ A.final))
  rw [htw]
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

/-- Block-diagonal direct sum of two `WFA`s of dimensions `n₁` and `n₂`, having dimension `n₁ + n₂`. -/
def wfaAdd {α K : Type*} [Zero K] {n₁ n₂ : ℕ} (A : WFA α K n₁) (B : WFA α K n₂) :
    WFA α K (n₁ + n₂) where
  init := fun k => Sum.elim A.init B.init (finSumFinEquiv.symm k)
  trans := fun a k₁ k₂ =>
    match finSumFinEquiv.symm k₁, finSumFinEquiv.symm k₂ with
    | Sum.inl i₁, Sum.inl i₂ => A.trans a i₁ i₂
    | Sum.inr j₁, Sum.inr j₂ => B.trans a j₁ j₂
    | _, _ => 0
  final := fun k => Sum.elim A.final B.final (finSumFinEquiv.symm k)

private theorem wfaAdd_stateVec_inl {α K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) (w : List α) (i : Fin n₁) :
    (wfaAdd A B).stateVec w (finSumFinEquiv (Sum.inl i)) = A.stateVec w i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp [wfaAdd]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat, WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hright :
          (∑ x : Fin n₂,
            (wfaAdd A B).stateVec u (finSumFinEquiv (Sum.inr x)) *
              (wfaAdd A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inl i))) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have ht : (wfaAdd A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inl i)) = 0 := by
          simp [wfaAdd]
        rw [ht, mul_zero]
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih x]
      have ht : (wfaAdd A B).trans a (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl i)) =
          A.trans a x i := by
        simp [wfaAdd]
      rw [ht]

private theorem wfaAdd_stateVec_inr {α K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) (w : List α) (j : Fin n₂) :
    (wfaAdd A B).stateVec w (finSumFinEquiv (Sum.inr j)) = B.stateVec w j := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [wfaAdd]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat, WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hleft :
          (∑ x : Fin n₁,
            (wfaAdd A B).stateVec u (finSumFinEquiv (Sum.inl x)) *
              (wfaAdd A B).trans a (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr j))) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have ht : (wfaAdd A B).trans a (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr j)) = 0 := by
          simp [wfaAdd]
        rw [ht, mul_zero]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih x]
      have ht : (wfaAdd A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr j)) =
          B.trans a x j := by
        simp [wfaAdd]
      rw [ht]

/-- `wfaAdd A B` realizes `seriesAdd (wfaSeries A) (wfaSeries B)`. -/
@[simp] theorem wfaAdd_series {α K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) :
    wfaSeries (wfaAdd A B) = seriesAdd (wfaSeries A) (wfaSeries B) := by
  funext w
  simp only [wfaSeries, seriesAdd, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [wfaAdd_stateVec_inl]
    have hf : (wfaAdd A B).final (finSumFinEquiv (Sum.inl i)) = A.final i := by simp [wfaAdd]
    rw [hf]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [wfaAdd_stateVec_inr]
    have hf : (wfaAdd A B).final (finSumFinEquiv (Sum.inr j)) = B.final j := by simp [wfaAdd]
    rw [hf]

/-- Difference of two `WFA`s (`wfaAdd A (wfaSmul (-1) B)`), having dimension `n₁ + n₂`. -/
def wfaSub {α K : Type*} [Ring K] {n₁ n₂ : ℕ} (A : WFA α K n₁) (B : WFA α K n₂) :
    WFA α K (n₁ + n₂) :=
  wfaAdd A (wfaSmul (-1) B)

/-- `wfaSub A B` realizes `seriesSub (wfaSeries A) (wfaSeries B)`. -/
@[simp] theorem wfaSub_series {α K : Type*} [Ring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) :
    wfaSeries (wfaSub A B) = seriesSub (wfaSeries A) (wfaSeries B) := by
  funext w
  simp [wfaSub, seriesAdd, seriesSmul, seriesSub, sub_eq_add_neg]

/-- Kronecker (tensor) product of two `WFA`s of dimensions `n₁` and `n₂`, having dimension
`n₁ * n₂` and realizing the Hadamard product of their series. -/
def wfaHadamard {α K : Type*} [Mul K] {n₁ n₂ : ℕ} (A : WFA α K n₁) (B : WFA α K n₂) :
    WFA α K (n₁ * n₂) where
  init := fun k =>
    let p := finProdFinEquiv.symm k
    A.init p.1 * B.init p.2
  trans := fun a k₁ k₂ =>
    let p₁ := finProdFinEquiv.symm k₁
    let p₂ := finProdFinEquiv.symm k₂
    A.trans a p₁.1 p₂.1 * B.trans a p₁.2 p₂.2
  final := fun k =>
    let p := finProdFinEquiv.symm k
    A.final p.1 * B.final p.2

private theorem wfaHadamard_stateVec {α K : Type*} [CommSemiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) (w : List α) (i : Fin n₁) (j : Fin n₂) :
    (wfaHadamard A B).stateVec w (finProdFinEquiv (i, j)) = A.stateVec w i * B.stateVec w j := by
  induction w using List.reverseRecOn generalizing i j with
  | nil => simp only [WFA.stateVec_nil, wfaHadamard, Equiv.symm_apply_apply]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat, WFA.stateVec_concat, WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [ih i' j']
      have ht : (wfaHadamard A B).trans a (finProdFinEquiv (i', j')) (finProdFinEquiv (i, j)) =
          A.trans a i' i * B.trans a j' j := by
        simp only [wfaHadamard, Equiv.symm_apply_apply]
      rw [ht]
      ring

/-- `wfaHadamard A B` realizes `seriesHadamard (wfaSeries A) (wfaSeries B)` over any commutative
semiring `K`. -/
@[simp] theorem wfaHadamard_series {α K : Type*} [CommSemiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) :
    wfaSeries (wfaHadamard A B) = seriesHadamard (wfaSeries A) (wfaSeries B) := by
  funext w
  simp only [wfaSeries, seriesHadamard, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wfaHadamard_stateVec]
  have hf : (wfaHadamard A B).final (finProdFinEquiv (i, j)) = A.final i * B.final j := by
    simp only [wfaHadamard, Equiv.symm_apply_apply]
  rw [hf]
  ring

/-- Upper-triangular block Cauchy concatenation of two `WFA`s of dimensions `n₁` and `n₂`, having
exact dimension `n₁ + n₂` and realizing `seriesCauchy (wfaSeries A) (wfaSeries B)`. -/
def wfaConcat {α K : Type*} [Semiring K] {n₁ n₂ : ℕ} (A : WFA α K n₁) (B : WFA α K n₂) :
    WFA α K (n₁ + n₂) where
  init := fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl i => A.init i
    | Sum.inr j => dotProduct A.init A.final * B.init j
  trans := fun a k₁ k₂ =>
    match finSumFinEquiv.symm k₁, finSumFinEquiv.symm k₂ with
    | Sum.inl i₁, Sum.inl i₂ => A.trans a i₁ i₂
    | Sum.inl i₁, Sum.inr j₂ => (A.trans a *ᵥ A.final) i₁ * B.init j₂
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr j₁, Sum.inr j₂ => B.trans a j₁ j₂
  final := fun k =>
    match finSumFinEquiv.symm k with
    | Sum.inl _ => 0
    | Sum.inr j => B.final j

private theorem wfaConcat_stateVec_inl {α K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) (w : List α) (i : Fin n₁) :
    (wfaConcat A B).stateVec w (finSumFinEquiv (Sum.inl i)) = A.stateVec w i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp [wfaConcat]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat, WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hright :
          (∑ x : Fin n₂,
            (wfaConcat A B).stateVec u (finSumFinEquiv (Sum.inr x)) *
              (wfaConcat A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inl i))) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have ht : (wfaConcat A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inl i)) = 0 := by
          simp [wfaConcat]
        rw [ht, mul_zero]
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih x]
      have ht : (wfaConcat A B).trans a (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl i)) =
          A.trans a x i := by
        simp [wfaConcat]
      rw [ht]

private theorem wfaConcat_stateVec_inr {α K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) (w : List α) (j : Fin n₂) :
    (wfaConcat A B).stateVec w (finSumFinEquiv (Sum.inr j)) =
      ∑ i : Fin (w.length + 1), wfaSeries A (w.take i.1) * B.stateVec (w.drop i.1) j := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
      simp [wfaConcat, wfaSeries]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hleft :
          (∑ x : Fin n₁,
            (wfaConcat A B).stateVec u (finSumFinEquiv (Sum.inl x)) *
              (wfaConcat A B).trans a (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr j))) =
            wfaSeries A (u ++ [a]) * B.init j := by
        have hterm : ∀ x : Fin n₁,
            (wfaConcat A B).stateVec u (finSumFinEquiv (Sum.inl x)) *
              (wfaConcat A B).trans a (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr j)) =
              (A.stateVec u x * (A.trans a *ᵥ A.final) x) * B.init j := by
          intro x
          rw [wfaConcat_stateVec_inl]
          have ht : (wfaConcat A B).trans a (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr j)) =
              (A.trans a *ᵥ A.final) x * B.init j := by
            simp [wfaConcat]
          rw [ht, mul_assoc]
        simp_rw [hterm, ← Finset.sum_mul]
        congr 1
        rw [wfaSeries, WFA.stateVec_concat]
        change A.stateVec u ⬝ᵥ (A.trans a *ᵥ A.final) = A.stateVec u ᵥ* A.trans a ⬝ᵥ A.final
        exact Matrix.dotProduct_mulVec _ _ _
      have hright :
          (∑ x : Fin n₂,
            (wfaConcat A B).stateVec u (finSumFinEquiv (Sum.inr x)) *
              (wfaConcat A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr j))) =
            ∑ i : Fin (u.length + 1),
              wfaSeries A (u.take i.1) * B.stateVec (u.drop i.1 ++ [a]) j := by
        have hterm : ∀ x : Fin n₂,
            (wfaConcat A B).stateVec u (finSumFinEquiv (Sum.inr x)) *
              (wfaConcat A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr j)) =
              (∑ i : Fin (u.length + 1), wfaSeries A (u.take i.1) * B.stateVec (u.drop i.1) x) *
                B.trans a x j := by
          intro x
          rw [ih x]
          have ht : (wfaConcat A B).trans a (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr j)) =
              B.trans a x j := by
            simp [wfaConcat]
          rw [ht]
        simp_rw [hterm, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [WFA.stateVec_concat]
        rfl
      rw [hleft, hright]
      have hlen : (u ++ [a]).length = u.length + 1 := by simp
      let e : Fin (u.length + 1 + 1) ≃ Fin ((u ++ [a]).length + 1) := finCongr (by rw [hlen])
      conv_rhs =>
        rw [← Equiv.sum_comp e (fun i : Fin ((u ++ [a]).length + 1) =>
          wfaSeries A ((u ++ [a]).take i.1) * B.stateVec ((u ++ [a]).drop i.1) j)]
        rw [Fin.sum_univ_castSucc]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.1 ≤ u.length := Nat.lt_succ_iff.mp i.2
        have hval : (e i.castSucc).1 = i.1 := rfl
        rw [hval, List.take_append_of_le_length hi, List.drop_append_of_le_length hi]
      · have hval : (e (Fin.last (u.length + 1))).1 = (u ++ [a]).length := by
          simp [e, hlen]
        rw [hval, List.take_length, List.drop_length, WFA.stateVec_nil]

/-- `wfaConcat A B` realizes `seriesCauchy (wfaSeries A) (wfaSeries B)`. -/
@[simp] theorem wfaConcat_series {α K : Type*} [Semiring K] {n₁ n₂ : ℕ}
    (A : WFA α K n₁) (B : WFA α K n₂) :
    wfaSeries (wfaConcat A B) = seriesCauchy (wfaSeries A) (wfaSeries B) := by
  funext w
  conv_lhs => rw [wfaSeries]
  simp only [seriesCauchy, dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hleft :
      (∑ x : Fin n₁,
        (wfaConcat A B).stateVec w (finSumFinEquiv (Sum.inl x)) *
          (wfaConcat A B).final (finSumFinEquiv (Sum.inl x))) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hf : (wfaConcat A B).final (finSumFinEquiv (Sum.inl x)) = 0 := by simp [wfaConcat]
    rw [hf, mul_zero]
  rw [hleft, zero_add]
  have hterm : ∀ x : Fin n₂,
      (wfaConcat A B).stateVec w (finSumFinEquiv (Sum.inr x)) *
        (wfaConcat A B).final (finSumFinEquiv (Sum.inr x)) =
        (∑ i : Fin (w.length + 1), wfaSeries A (w.take i.1) * B.stateVec (w.drop i.1) x) *
          B.final x := by
    intro x
    rw [wfaConcat_stateVec_inr]
    have hf : (wfaConcat A B).final (finSumFinEquiv (Sum.inr x)) = B.final x := by simp [wfaConcat]
    rw [hf]
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rfl

/-- Kleene star construction `wfaStar A` of dimension `n + 1` (with state `0` as the fresh
start/accept state and `i.succ` indexing the `n` states of `A`), realizing `seriesStar (wfaSeries A)`
whenever `wfaSeries A` is proper. -/
def wfaStar {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n) : WFA α K (n + 1) where
  init := Fin.cases 1 (fun _ => 0)
  trans := fun a i j =>
    Fin.cases
      (Fin.cases (dotProduct (A.init ᵥ* A.trans a) A.final)
        (fun j' => (A.init ᵥ* A.trans a) j') j)
      (fun i' =>
        Fin.cases ((A.trans a *ᵥ A.final) i')
          (fun j' => A.trans a i' j') j)
      i
  final := Fin.cases 1 (fun _ => 0)

private theorem wfaStar_series_eq_zero_coord {α K : Type*} [Semiring K] {n : ℕ}
    (A : WFA α K n) (w : List α) :
    wfaSeries (wfaStar A) w = (wfaStar A).stateVec w 0 := by
  rw [wfaSeries]
  simp only [dotProduct, Fin.sum_univ_succ]
  have hf0 : (wfaStar A).final 0 = 1 := by simp [wfaStar]
  have hfs : ∀ i : Fin n, (wfaStar A).final i.succ = 0 := fun i => by simp [wfaStar]
  simp_rw [hf0, hfs, mul_one, mul_zero, Finset.sum_const_zero, add_zero]

private theorem wfaStar_step_succ {α K : Type*} [Semiring K] {n : ℕ}
    (A : WFA α K n) (u : List α) (a : α) (j : Fin n) :
    (wfaStar A).stateVec (u ++ [a]) j.succ =
      (wfaStar A).stateVec u 0 * (A.init ᵥ* A.trans a) j +
        ∑ i : Fin n, (wfaStar A).stateVec u i.succ * A.trans a i j := by
  rw [WFA.stateVec_concat]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have ht0 : (wfaStar A).trans a 0 j.succ = (A.init ᵥ* A.trans a) j := by simp [wfaStar]
  have hts : ∀ i : Fin n, (wfaStar A).trans a i.succ j.succ = A.trans a i j := fun i => by
    simp [wfaStar]
  simp_rw [ht0, hts]
  rfl

private theorem wfaStar_step_zero {α K : Type*} [Semiring K] {n : ℕ}
    (A : WFA α K n) (u : List α) (a : α) :
    (wfaStar A).stateVec (u ++ [a]) 0 =
      ∑ j : Fin n, (wfaStar A).stateVec (u ++ [a]) j.succ * A.final j := by
  have hrhs :
      (∑ j : Fin n, (wfaStar A).stateVec (u ++ [a]) j.succ * A.final j) =
        (wfaStar A).stateVec u 0 * (dotProduct (A.init ᵥ* A.trans a) A.final) +
          ∑ i : Fin n, (wfaStar A).stateVec u i.succ * ((A.trans a *ᵥ A.final) i) := by
    calc
      (∑ j : Fin n, (wfaStar A).stateVec (u ++ [a]) j.succ * A.final j)
          = ∑ j : Fin n,
              ((wfaStar A).stateVec u 0 * (A.init ᵥ* A.trans a) j +
                ∑ i : Fin n, (wfaStar A).stateVec u i.succ * A.trans a i j) * A.final j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [wfaStar_step_succ]
      _ = (∑ j : Fin n, (wfaStar A).stateVec u 0 * (A.init ᵥ* A.trans a) j * A.final j) +
            ∑ j : Fin n, (∑ i : Fin n, (wfaStar A).stateVec u i.succ * A.trans a i j) * A.final j := by
            simp only [add_mul, Finset.sum_add_distrib]
      _ = (wfaStar A).stateVec u 0 * (dotProduct (A.init ᵥ* A.trans a) A.final) +
            ∑ i : Fin n, (wfaStar A).stateVec u i.succ * ((A.trans a *ᵥ A.final) i) := by
            congr 1
            · simp only [dotProduct, Finset.mul_sum, mul_assoc]
            · simp only [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hrhs, WFA.stateVec_concat]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  have ht0 : (wfaStar A).trans a 0 0 = dotProduct (A.init ᵥ* A.trans a) A.final := by simp [wfaStar]
  have hts : ∀ i : Fin n, (wfaStar A).trans a i.succ 0 = (A.trans a *ᵥ A.final) i := fun i => by
    simp [wfaStar]
  simp_rw [ht0, hts]
  rfl

private theorem wfaStar_stateVec_succ {α K : Type*} [Semiring K] {n : ℕ}
    (A : WFA α K n) (w : List α) (j : Fin n) :
    (wfaStar A).stateVec w j.succ =
      ∑ i : Fin w.length, (wfaStar A).stateVec (w.take i.1) 0 * A.stateVec (w.drop i.1) j := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [wfaStar]
  | append_singleton u a ih =>
      rw [wfaStar_step_succ]
      have hsum :
          (∑ x : Fin n, (wfaStar A).stateVec u x.succ * A.trans a x j) =
            ∑ i : Fin u.length,
              (wfaStar A).stateVec (u.take i.1) 0 * A.stateVec (u.drop i.1 ++ [a]) j := by
        simp_rw [ih, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [WFA.stateVec_concat]
        rfl
      rw [hsum]
      have hlen : (u ++ [a]).length = u.length + 1 := by simp
      let e : Fin (u.length + 1) ≃ Fin (u ++ [a]).length := finCongr hlen.symm
      rw [← Equiv.sum_comp e (fun i : Fin (u ++ [a]).length =>
        (wfaStar A).stateVec ((u ++ [a]).take i.1) 0 * A.stateVec ((u ++ [a]).drop i.1) j)]
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.1 ≤ u.length := Nat.le_of_lt i.2
        have hval : (e i.castSucc).1 = i.1 := rfl
        rw [hval, List.take_append_of_le_length hi, List.drop_append_of_le_length hi]
      · have hval : (e (Fin.last u.length)).1 = u.length := rfl
        rw [hval, List.take_left, List.drop_left]
        simp [WFA.stateVec]

/-- For any `WFA` whose realized series is proper (`wfaSeries A [] = 0`), `wfaStar A` realizes
`seriesStar (wfaSeries A)`. -/
theorem wfaStar_series {α K : Type*} [Semiring K] {n : ℕ} (A : WFA α K n)
    (hproper : IsProper (wfaSeries A)) :
    wfaSeries (wfaStar A) = seriesStar (wfaSeries A) := by
  have hprop0 : wfaSeries A [] = 0 := hproper
  apply seriesStar_unique_right hproper
  funext w
  cases w using List.reverseRecOn with
  | nil =>
      rw [wfaStar_series_eq_zero_coord, WFA.stateVec_nil]
      simp [wfaStar, seriesAdd, seriesOne, seriesCauchy, hprop0]
  | append_singleton u a =>
      rw [wfaStar_series_eq_zero_coord, wfaStar_step_zero]
      simp_rw [wfaStar_stateVec_succ, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hne : (u ++ [a]) ≠ [] := by simp
      have h1 : seriesOne (K := K) (u ++ [a]) = 0 := by
        cases h : u ++ [a] with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      simp only [seriesAdd, h1, zero_add, seriesCauchy]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, List.drop_length, hprop0, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← wfaStar_series_eq_zero_coord]
      simp only [mul_assoc, ← Finset.mul_sum]
      rfl

/-! ## Section 4: Exact Embeddings of `DFA` and `NFA` into `WFA` -/

/-- The `{0, 1}`-valued indicator formal power series of a `DFA` over `K`. -/
noncomputable def dfaIndicatorSeries {α Q K : Type*} [Zero K] [One K] (D : DFA α Q) :
    WordSeries α K :=
  fun w => by classical exact if w ∈ D.accepts then 1 else 0

/-- Embeds a `DFA α (Fin n)` into a `{0, 1}`-weighted `WFA α K n`. -/
noncomputable def dfaToWFA {α K : Type*} [Zero K] [One K] {n : ℕ} (D : DFA α (Fin n)) :
    WFA α K n where
  init := fun i => if i = D.start then 1 else 0
  trans := fun a i j => if D.step i a = j then 1 else 0
  final := fun i => by classical exact if i ∈ D.accept then 1 else 0

/-- The forward state vector of `dfaToWFA D` on `w` is the standard basis vector at `D.eval w`. -/
theorem dfaToWFA_stateVec {α K : Type*} [Semiring K] {n : ℕ} (D : DFA α (Fin n))
    (w : List α) (j : Fin n) :
    (dfaToWFA (K := K) D).stateVec w j = if D.eval w = j then 1 else 0 := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
      simp [dfaToWFA, DFA.eval, DFA.evalFrom, eq_comm]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      simp_rw [ih]
      have ht : ∀ x : Fin n, (dfaToWFA (K := K) D).trans a x j = if D.step x a = j then 1 else 0 :=
        fun _ => rfl
      simp_rw [ht]
      have heval : D.eval (u ++ [a]) = D.step (D.eval u) a := by
        simp [DFA.eval, DFA.evalFrom_of_append]
      rw [heval, Finset.sum_eq_single (D.eval u)]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- `dfaToWFA D` realizes the exact `{0, 1}` indicator series `dfaIndicatorSeries D`. -/
theorem dfaToWFA_series {α K : Type*} [Semiring K] {n : ℕ} (D : DFA α (Fin n)) :
    wfaSeries (dfaToWFA (K := K) D) = dfaIndicatorSeries D := by
  classical
  funext w
  rw [wfaSeries]
  simp only [dfaIndicatorSeries, dotProduct]
  simp_rw [dfaToWFA_stateVec]
  have hf : ∀ x : Fin n, (dfaToWFA (K := K) D).final x = if x ∈ D.accept then 1 else 0 :=
    fun _ => rfl
  simp_rw [hf]
  rw [Finset.sum_eq_single (D.eval w)]
  · simp [DFA.mem_accepts]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Reindexes a `DFA α Q` with `[Fintype Q]` onto `Fin (Fintype.card Q)`. -/
noncomputable def reindexDFA {α Q : Type*} [Fintype Q] (D : DFA α Q) :
    DFA α (Fin (Fintype.card Q)) :=
  let e := (Fintype.equivFin Q).symm
  { step := fun q a => e.symm (D.step (e q) a)
    start := e.symm D.start
    accept := { q | e q ∈ D.accept } }

/-- `reindexDFA D` evaluates identically to `D` under `Fintype.equivFin Q`. -/
theorem reindexDFA_evalFrom {α Q : Type*} [Fintype Q] (D : DFA α Q)
    (q : Fin (Fintype.card Q)) (w : List α) :
    (reindexDFA D).evalFrom q w =
      Fintype.equivFin Q (D.evalFrom ((Fintype.equivFin Q).symm q) w) := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom]
  | cons a u ih =>
      simp only [DFA.evalFrom_cons]
      rw [ih]
      change Fintype.equivFin Q (D.evalFrom ((Fintype.equivFin Q).symm
        (Fintype.equivFin Q (D.step ((Fintype.equivFin Q).symm q) a))) u) = _
      rw [Equiv.symm_apply_apply]

/-- `reindexDFA D` accepts the exact same language as `D`. -/
@[simp] theorem reindexDFA_accepts {α Q : Type*} [Fintype Q] (D : DFA α Q) :
    (reindexDFA D).accepts = D.accepts := by
  ext w
  simp only [DFA.mem_accepts, DFA.eval, reindexDFA_evalFrom]
  change (Fintype.equivFin Q).symm
      (Fintype.equivFin Q (D.evalFrom ((Fintype.equivFin Q).symm (Fintype.equivFin Q D.start)) w)) ∈
      D.accept ↔ D.evalFrom D.start w ∈ D.accept
  simp only [Equiv.symm_apply_apply]

/-- Embeds any finite-state `DFA α Q` into a `WFA α K (Fintype.card Q)`. -/
noncomputable def dfaToWFAEquiv {α Q K : Type*} [Fintype Q] [Zero K] [One K] (D : DFA α Q) :
    WFA α K (Fintype.card Q) :=
  dfaToWFA (reindexDFA D)

/-- `dfaToWFAEquiv D` realizes the exact `{0, 1}` indicator series `dfaIndicatorSeries D`. -/
theorem dfaToWFAEquiv_series {α Q K : Type*} [Fintype Q] [Semiring K] (D : DFA α Q) :
    wfaSeries (dfaToWFAEquiv (K := K) D) = dfaIndicatorSeries D := by
  classical
  rw [dfaToWFAEquiv, dfaToWFA_series]
  funext w
  simp only [dfaIndicatorSeries, reindexDFA_accepts]

/-- Exact count of accepting paths of an `NFA α (Fin n)` starting from state `q` on suffix `w`. -/
noncomputable def nfaPathCountFrom {α : Type*} {n : ℕ} (N : NFA α (Fin n)) :
    Fin n → List α → ℕ
  | q, [] => by classical exact if q ∈ N.accept then 1 else 0
  | q, a :: w => by classical exact ∑ q' : Fin n, if q' ∈ N.step q a then nfaPathCountFrom N q' w else 0

/-- Exact total count of accepting paths of an `NFA α (Fin n)` on word `w`. -/
noncomputable def nfaPathCount {α : Type*} {n : ℕ} (N : NFA α (Fin n)) (w : List α) : ℕ := by
  classical exact ∑ q : Fin n, if q ∈ N.start then nfaPathCountFrom N q w else 0

private theorem nfaPathCountFrom_pos_iff {α : Type*} {n : ℕ} (N : NFA α (Fin n))
    (q : Fin n) (w : List α) :
    0 < nfaPathCountFrom N q w ↔ ∃ r ∈ N.evalFrom {q} w, r ∈ N.accept := by
  classical
  induction w generalizing q with
  | nil =>
      simp only [nfaPathCountFrom, NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_left]
      by_cases hq : q ∈ N.accept <;> simp [hq]
  | cons a u ih =>
      simp only [nfaPathCountFrom]
      rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      constructor
      · rintro ⟨q', _, hpos⟩
        by_cases hstep : q' ∈ N.step q a
        · simp only [hstep, ite_true] at hpos
          obtain ⟨r, hr_eval, hr_acc⟩ := (ih q').mp hpos
          refine ⟨r, ?_, hr_acc⟩
          rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
          exact ⟨q', hstep, hr_eval⟩
        · simp only [hstep, ite_false] at hpos
          exact absurd hpos (Nat.lt_irrefl 0)
      · rintro ⟨r, hr_eval, hr_acc⟩
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at hr_eval
        obtain ⟨q', hstep, hr_from⟩ := hr_eval
        refine ⟨q', Finset.mem_univ _, ?_⟩
        simp only [hstep, ite_true]
        exact (ih q').mpr ⟨r, hr_from, hr_acc⟩

/-- A word `w` is accepted by an `NFA` iff it has strictly positive accepting-path count. -/
theorem nfaPathCount_pos_iff_mem_accepts {α : Type*} {n : ℕ} (N : NFA α (Fin n)) (w : List α) :
    0 < nfaPathCount N w ↔ w ∈ N.accepts := by
  classical
  simp only [nfaPathCount]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), NFA.mem_accepts]
  constructor
  · rintro ⟨q, _, hpos⟩
    by_cases hstart : q ∈ N.start
    · simp only [hstart, ite_true] at hpos
      obtain ⟨r, hr_eval, hr_acc⟩ := (nfaPathCountFrom_pos_iff N q w).mp hpos
      refine ⟨r, hr_acc, ?_⟩
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨q, hstart, hr_eval⟩
    · simp only [hstart, ite_false] at hpos
      exact absurd hpos (Nat.lt_irrefl 0)
  · rintro ⟨r, hr_acc, hr_eval⟩
    rw [NFA.mem_evalFrom_iff_exists] at hr_eval
    obtain ⟨q, hq_start, hr_from⟩ := hr_eval
    refine ⟨q, Finset.mem_univ _, ?_⟩
    simp only [hq_start, ite_true]
    exact (nfaPathCountFrom_pos_iff N q w).mpr ⟨r, hr_from, hr_acc⟩

/-- Embeds an `NFA α (Fin n)` into a `{0, 1}`-transition `WFA α K n` whose realized series counts
accepting paths in `K`. -/
noncomputable def nfaToWFA {α K : Type*} [Zero K] [One K] {n : ℕ} (N : NFA α (Fin n)) :
    WFA α K n where
  init := fun i => by classical exact if i ∈ N.start then 1 else 0
  trans := fun a i j => by classical exact if j ∈ N.step i a then 1 else 0
  final := fun i => by classical exact if i ∈ N.accept then 1 else 0

private theorem nfaToWFA_finalVec {α K : Type*} [Semiring K] {n : ℕ} (N : NFA α (Fin n))
    (w : List α) (q : Fin n) :
    (nfaToWFA (K := K) N).finalVec w q = (nfaPathCountFrom N q w : K) := by
  classical
  induction w generalizing q with
  | nil =>
      rw [WFA.finalVec_nil]
      change (if q ∈ N.accept then (1 : K) else 0) = _
      by_cases hq : q ∈ N.accept <;> simp [nfaPathCountFrom, hq]
  | cons a u ih =>
      rw [WFA.finalVec_cons]
      simp only [Matrix.mulVec, dotProduct, nfaPathCountFrom, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [ih q']
      change (if q' ∈ N.step q a then (1 : K) else 0) * (nfaPathCountFrom N q' u : K) = _
      by_cases hstep : q' ∈ N.step q a <;> simp [hstep]

/-- `nfaToWFA N` realizes the exact accepting-path counting series `(nfaPathCount N w : K)`. -/
theorem nfaToWFA_series {α K : Type*} [Semiring K] {n : ℕ} (N : NFA α (Fin n)) (w : List α) :
    wfaSeries (nfaToWFA (K := K) N) w = (nfaPathCount N w : K) := by
  classical
  rw [wfaSeries_eq_init_dot_finalVec]
  simp only [dotProduct, nfaPathCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [nfaToWFA_finalVec]
  change (if q ∈ N.start then (1 : K) else 0) * (nfaPathCountFrom N q w : K) = _
  by_cases hstart : q ∈ N.start <;> simp [hstart]

/-- Over `ℚ`, the support of `wfaSeries (nfaToWFA N)` coincides exactly with `N.accepts`. -/
theorem nfaToWFA_rat_ne_zero_iff {α : Type*} {n : ℕ} (N : NFA α (Fin n)) (w : List α) :
    wfaSeries (nfaToWFA (K := ℚ) N) w ≠ 0 ↔ w ∈ N.accepts := by
  rw [nfaToWFA_series, ← nfaPathCount_pos_iff_mem_accepts]
  constructor
  · intro hne
    exact Nat.pos_of_ne_zero (fun h0 => hne (by simp [h0]))
  · intro hpos h0
    have hnat : nfaPathCount N w = 0 := Nat.cast_eq_zero.mp h0
    omega

end PNP.Schutz61WeightedAutomataCore
