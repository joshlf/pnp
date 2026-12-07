/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Lipton91PermRandomSelfRedCore

/-!
# Lipton (1991) Line Random Self-Reduction and GLRSW / Berlekamp–Welch Decoding Core

This module proves the two algorithmic self-correction engines of Richard J. Lipton,
*New directions in testing*, DIMACS Vol. 2, pp. 191–202 (1991), `doi:10.1090/dimacs/002/13`,
and its error-resilient Berlekamp–Welch / Gemmell–Lipton–Rubinfeld–Sudan–Wigderson (GLRSW)
strengthening:

1. **Lipton (1991) Basic Line Random Self-Reduction (`lipton91_line_rsr_perm`,
   `lipton91_line_rsr_poly`, `lipton91_line_rsr_perm_two_thirds`):**
   - Given ANY oracle `O : Matrix (Fin n) (Fin n) F → F` whose error count on
     `Matrix (Fin n) (Fin n) F` is `errCount`, querying `O` at `n + 1` distinct nonzero points
     `A + α j • R` on a random affine line and applying `lagrangeEvalZero` fails on at most
     `(n + 1) * errCount` directions `R` — i.e. failure probability `≤ (n + 1) · ε` and success
     probability `≥ 1 - (n + 1) · ε` (`≥ 2/3` whenever `ε ≤ 1 / (3 * (n + 1))`).
   - Proved identically for any multivariate polynomial `P : MvPolynomial (Fin m) F` of total
     degree `≤ d` (`lipton91_line_rsr_poly`).
2. **Exact Berlekamp–Welch Unique Decoding Theorem (`bw_error_locator_exists`,
   `bw_key_eq_unique_quotient`, `bw_unique_decode_exact`):**
   - Over any field `F`, given `m` distinct nodes `α : Fin m → F`, a target degree-`≤ d`
     polynomial `f`, and received values `y : Fin m → F` with at most `e` errors where
     `2 * e + d < m`:
     * Constructs explicitly the nonzero error-locator polynomial `E(X) = ∏_{j ∈ bad} (X - α j)`
       of degree `≤ e` and `Q(X) = E(X) * f(X)` of degree `≤ d + e`, satisfying the key equations
       `Q.eval (α j) = y j * E.eval (α j)` for every `j`.
     * Proves that ANY nonzero pair `(E', Q')` with `E'.natDegree ≤ e`, `Q'.natDegree ≤ d + e`,
       and `Q'.eval (α j) = y j * E'.eval (α j)` for all `j` satisfies `Q' = E' * f`, hence
       `Q' / E' = f` uniquely!
     * Packages the resulting exact decoder `bwDecode` (`bwDecode_eq_of_errors_le`), proving
       exact recovery of `f` and `f.eval 0` whenever the error count is `≤ e`.
3. **Pairwise-Independent Chebyshev Concentration on Quadratic Curves
   (`quadCurve_chebyshev_error_bound`, `lipton91_bw_noisy_rsr`, `lipton91_bw_noisy_rsr_perm`,
   `lipton91_bw_noisy_rsr_perm_two_thirds`):**
   - Uses exact pairwise independence on quadratic curves `A + t • R₁ + t² • R₂` from
     `Lipton91PermRandomSelfRedCore` to prove exact variance `Var(Z) = m · ε (1 - ε)` for the
     number of oracle errors `Z` along `m` distinct nonzero points of a random quadratic curve.
   - Applies Chebyshev's inequality to bound the probability that `Z > e`, yielding recovery
     probability `≥ 1 - m · ε · (1 - ε) / (e + 1 - m · ε)²`.
   - Specializes directly to the **`3/4 + δ`** agreement regime: whenever `ε = 1/4 - δ`
     (`δ > 0`) and `m` satisfies `(2 * n + 1) < 2 * δ * m` and `m` is large enough
     (`(3 : ℚ) / (4 * δ ^ 2) ≤ m` with `m < |F|`), Berlekamp–Welch decoding on a random quadratic
     curve recovers `permMat A` with probability `≥ 2/3`!
4. **Majority-Vote Amplification (`majority_amplification_bound`):**
   - Proves that taking the majority vote of `2 * k + 1` independent trials each succeeding with
     probability `≥ 1 - η` (`η ≤ 1/3`) fails with probability at most `(4 * η * (1 - η)) ^ k`
     (in particular `≤ (8/9) ^ k`, and `< 2^{-t}` for `O(t)` repetitions).
-/

namespace PNP.Lipton91AvgToWorstPermCore

open scoped BigOperators
open PNP.Lipton91PermRandomSelfRedCore

/-! ## Section 1: Lipton (1991) Basic Line Random Self-Reduction -/

/-- The oracle-based affine-line self-corrector at target point `x : V` along direction `r : V`
using distinct nonzero nodes `α : Fin (d + 1) → F`. -/
def lineSelfCorrect {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}
    (O : V → F) (α : Fin (d + 1) → F) (x r : V) : F :=
  lagrangeEvalZero α (fun j => O (x + α j • r))

/-- Deterministic correctness of `lineSelfCorrect`: if `O` agrees with a function `g : V → F` at
all `d + 1` queried points `x + α j • r`, and `t ↦ g (x + t • r)` is given by a degree-`≤ d`
polynomial `f` with `f.eval 0 = g x`, then `lineSelfCorrect` returns `g x` exactly. -/
theorem lineSelfCorrect_eq_of_all_agree {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] {d : ℕ}
    (g O : V → F) {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (x r : V) (f : Polynomial F) (hf_deg : f.natDegree ≤ d)
    (hf_eval : ∀ t : F, f.eval t = g (x + t • r))
    (hagree : ∀ j : Fin (d + 1), O (x + α j • r) = g (x + α j • r)) :
    lineSelfCorrect O α x r = g x := by
  unfold lineSelfCorrect
  have hfun : (fun j : Fin (d + 1) => O (x + α j • r)) = (fun j => f.eval (α j)) := by
    funext j
    rw [hagree j, hf_eval (α j)]
  rw [hfun, lagrangeEvalZero_eq_eval_zero hα hf_deg, hf_eval 0, zero_smul, add_zero]

/-- **Generic Line RSR Failure-Count Bound (`lineSelfCorrect_fail_card_le`):**
For any function `g : V → F` whose restriction to every line through `x` is a polynomial of
degree `≤ d`, and any oracle `O : V → F`, the number of random directions `r : V` on which
`lineSelfCorrect O α x r ≠ g x` is at most `(d + 1) * #{y : V | O y ≠ g y}`. -/
theorem lineSelfCorrect_fail_card_le {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] {d : ℕ}
    (g O : V → F) {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (hα_ne : ∀ j : Fin (d + 1), α j ≠ 0) (x : V)
    (hpoly : ∀ r : V, ∃ f : Polynomial F,
      f.natDegree ≤ d ∧ ∀ t : F, f.eval t = g (x + t • r)) :
    (Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x).card ≤
      (d + 1) * (Finset.univ.filter fun y : V => O y ≠ g y).card := by
  let badDir : Finset V := Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x
  let badAt (j : Fin (d + 1)) : Finset V :=
    Finset.univ.filter fun r : V => O (x + α j • r) ≠ g (x + α j • r)
  have hsub : badDir ⊆ Finset.univ.biUnion badAt := by
    intro r hr
    simp only [badDir, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, badAt, Finset.mem_filter,
      not_exists, not_not] at hnot
    obtain ⟨f, hf_deg, hf_eval⟩ := hpoly r
    exact hr (lineSelfCorrect_eq_of_all_agree g O hα x r f hf_deg hf_eval hnot)
  calc
    badDir.card ≤ (Finset.univ.biUnion badAt).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin (d + 1), (badAt j).card := Finset.card_biUnion_le
    _ = ∑ _j : Fin (d + 1), (Finset.univ.filter fun y : V => O y ≠ g y).card := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact affineLine_marginal_uniform x (hα_ne j) (fun y => O y ≠ g y)
    _ = (d + 1) * (Finset.univ.filter fun y : V => O y ≠ g y).card := by simp

/-- Rational-probability form of `lineSelfCorrect_fail_card_le`:
if `O` errs on at most an `ε` fraction of `V`, then `lineSelfCorrect O α x r` recovers `g x` with
probability at least `1 - (d + 1) * ε`. -/
theorem lineSelfCorrect_success_prob_ge {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] {d : ℕ}
    (g O : V → F) {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (hα_ne : ∀ j : Fin (d + 1), α j ≠ 0) (x : V)
    (hpoly : ∀ r : V, ∃ f : Polynomial F,
      f.natDegree ≤ d ∧ ∀ t : F, f.eval t = g (x + t • r))
    {ε : ℚ}
    (herr : ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) / (Fintype.card V : ℚ) ≤ ε) :
    1 - ((d + 1 : ℕ) : ℚ) * ε ≤
      ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r = g x).card : ℚ) /
        (Fintype.card V : ℚ) := by
  have hV_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by
    have : Nonempty V := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hpart :
      (Finset.univ.filter fun r : V => lineSelfCorrect O α x r = g x).card +
        (Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x).card =
        Fintype.card V := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun r => lineSelfCorrect O α x r = g x)
    simpa only [Finset.card_univ] using h
  have hpartQ :
      ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r = g x).card : ℚ) +
        ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x).card : ℚ) =
        (Fintype.card V : ℚ) := by
    exact_mod_cast hpart
  have hfail : ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x).card : ℚ) ≤
      ((d + 1 : ℕ) : ℚ) * ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) := by
    exact_mod_cast lineSelfCorrect_fail_card_le g O hα hα_ne x hpoly
  have hfail_prob :
      ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x).card : ℚ) /
          (Fintype.card V : ℚ) ≤
        ((d + 1 : ℕ) : ℚ) * ε := by
    calc
      ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x).card : ℚ) /
          (Fintype.card V : ℚ)
          ≤ (((d + 1 : ℕ) : ℚ) * ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ)) /
              (Fintype.card V : ℚ) := div_le_div_of_nonneg_right hfail hV_pos.le
      _ = ((d + 1 : ℕ) : ℚ) *
            (((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) / (Fintype.card V : ℚ)) := by
            ring
      _ ≤ ((d + 1 : ℕ) : ℚ) * ε :=
            mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)
  have hsum_prob :
      ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r = g x).card : ℚ) /
          (Fintype.card V : ℚ) +
        ((Finset.univ.filter fun r : V => lineSelfCorrect O α x r ≠ g x).card : ℚ) /
          (Fintype.card V : ℚ) = 1 := by
    rw [← add_div, hpartQ, div_self (ne_of_gt hV_pos)]
  linarith

/-- **Lipton (1991) Basic Line Random Self-Reduction for Permanent (`lipton91_line_rsr_perm`):**
Over any finite field `F` with `n + 1 < |F|`, for any oracle `O : Matrix (Fin n) (Fin n) F → F`
with global error rate `≤ ε`, querying `O` at `n + 1` distinct nonzero points on a random affine
line through `A` and applying `lagrangeEvalZero` recovers `permMat A` with probability at least
`1 - (n + 1) * ε`. -/
theorem lipton91_line_rsr_perm {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : n + 1 < Fintype.card F) (O : Matrix (Fin n) (Fin n) F → F) {ε : ℚ}
    (herr : ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
        O M ≠ permMat M).card : ℚ) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ ε) :
    ∃ α : Fin (n + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) F,
        1 - ((n + 1 : ℕ) : ℚ) * ε ≤
          ((Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
              lineSelfCorrect O α A R = permMat A).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) := by
  obtain ⟨α, hα, hα_ne⟩ := exists_distinct_nonzero_points (F := F) hq
  refine ⟨α, hα, hα_ne, fun A => ?_⟩
  exact lineSelfCorrect_success_prob_ge permMat O hα hα_ne A
    (fun R => ⟨permLinePoly A R, natDegree_permLinePoly_le A R, eval_permLinePoly A R⟩) herr

/-- **Lipton (1991) `2/3`-Success Specialization for Permanent (`lipton91_line_rsr_perm_two_thirds`):**
Whenever `ε ≤ 1 / (3 * (n + 1))`, the line self-corrector recovers `permMat A` with probability
at least `2 / 3` on every `n × n` matrix `A`. -/
theorem lipton91_line_rsr_perm_two_thirds {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : n + 1 < Fintype.card F) (O : Matrix (Fin n) (Fin n) F → F)
    (herr : ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
        O M ≠ permMat M).card : ℚ) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤
        (1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ))) :
    ∃ α : Fin (n + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) F,
        (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
              lineSelfCorrect O α A R = permMat A).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) := by
  obtain ⟨α, hα, hα_ne, hbound⟩ := lipton91_line_rsr_perm hq O herr
  refine ⟨α, hα, hα_ne, fun A => ?_⟩
  have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h23 : (2 : ℚ) / 3 = 1 - ((n + 1 : ℕ) : ℚ) * ((1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ))) := by
    field_simp
    ring
  rw [h23]
  exact hbound A

/-- **Lipton (1991) Basic Line Random Self-Reduction for Multivariate Polynomials
(`lipton91_line_rsr_poly`):**
For any `P : MvPolynomial (Fin m) F` of total degree `≤ d` over a finite field `F` with
`d + 1 < |F|`, any oracle `O` with error rate `≤ ε` yields a `(d + 1)`-query line self-corrector
recovering `MvPolynomial.eval x P` on every `x : Fin m → F` with probability `≥ 1 - (d + 1) * ε`. -/
theorem lipton91_line_rsr_poly {m d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : MvPolynomial (Fin m) F) (hdeg : P.totalDegree ≤ d)
    (hq : d + 1 < Fintype.card F) (O : (Fin m → F) → F) {ε : ℚ}
    (herr : ((Finset.univ.filter fun y : Fin m → F =>
        O y ≠ MvPolynomial.eval y P).card : ℚ) /
        (Fintype.card (Fin m → F) : ℚ) ≤ ε) :
    ∃ α : Fin (d + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      ∀ x : Fin m → F,
        1 - ((d + 1 : ℕ) : ℚ) * ε ≤
          ((Finset.univ.filter fun r : Fin m → F =>
              lineSelfCorrect O α x r = MvPolynomial.eval x P).card : ℚ) /
            (Fintype.card (Fin m → F) : ℚ) := by
  obtain ⟨α, hα, hα_ne⟩ := exists_distinct_nonzero_points (F := F) hq
  refine ⟨α, hα, hα_ne, fun x => ?_⟩
  exact lineSelfCorrect_success_prob_ge (fun y => MvPolynomial.eval y P) O hα hα_ne x
    (fun r => ⟨mvPolyLinePoly P x r, (natDegree_mvPolyLinePoly_le P x r).trans hdeg,
      eval_mvPolyLinePoly P x r⟩) herr

/-! ## Section 2: Exact Berlekamp–Welch Unique Decoding Theorem -/

/-- A valid Berlekamp–Welch key-equation witness `(E, Q)` for nodes `α`, received values `y`,
message degree bound `d`, and error budget `e`: `E` is nonzero of degree `≤ e`, `Q` has degree
`≤ d + e`, and `Q(α_j) = y_j * E(α_j)` holds at every sample node `j`. -/
structure BWKeySolution {m : ℕ} {F : Type*} [Field F]
    (α y : Fin m → F) (d e : ℕ) where
  -- Error-locator polynomial `E(X)`.
  E : Polynomial F
  -- Product polynomial `Q(X) = E(X) * f(X)`.
  Q : Polynomial F
  -- `E` is nonzero.
  E_ne_zero : E ≠ 0
  -- `deg(E) ≤ e`.
  E_deg : E.natDegree ≤ e
  -- `deg(Q) ≤ d + e`.
  Q_deg : Q.natDegree ≤ d + e
  -- Key equations `Q(α_j) = y_j * E(α_j)` at every sample node `j`.
  key_eq : ∀ j : Fin m, Q.eval (α j) = y j * E.eval (α j)

/-- **Existence of the Berlekamp–Welch Error-Locator Pair (`bw_error_locator_exists`):**
If `y` disagrees with `f.eval ∘ α` on at most `e` indices and `f.natDegree ≤ d`, then
`E(X) = ∏_{j : y j ≠ f(α j)} (X - α j)` and `Q(X) = E(X) * f(X)` form a valid `BWKeySolution`. -/
noncomputable def bw_error_locator_exists {m d e : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (α y : Fin m → F) (f : Polynomial F) (hf : f.natDegree ≤ d)
    (herr : (Finset.univ.filter fun j : Fin m => y j ≠ f.eval (α j)).card ≤ e) :
    BWKeySolution α y d e := by
  let bad : Finset (Fin m) := Finset.univ.filter fun j : Fin m => y j ≠ f.eval (α j)
  let E : Polynomial F := ∏ j ∈ bad, (Polynomial.X - Polynomial.C (α j))
  have hE_ne : E ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact Polynomial.X_sub_C_ne_zero (α j)
  have hE_deg : E.natDegree ≤ e := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ j ∈ bad, (Polynomial.X - Polynomial.C (α j)).natDegree
          = ∑ _j ∈ bad, 1 := Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C (α j)
      _ = bad.card := by simp
      _ ≤ e := herr
  have hQ_deg : (E * f).natDegree ≤ d + e := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    omega
  refine ⟨E, E * f, hE_ne, hE_deg, hQ_deg, fun j => ?_⟩
  rw [Polynomial.eval_mul]
  by_cases hj : y j = f.eval (α j)
  · rw [hj, mul_comm]
  · have hmem : j ∈ bad := by
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    have hE0 : E.eval (α j) = 0 := by
      dsimp only [E]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    rw [hE0, zero_mul, mul_zero]

/-- **Berlekamp–Welch Key-Equation Uniqueness (`bw_key_eq_unique_quotient`):**
Whenever `2 * e + d < m`, `α` is injective, `f.natDegree ≤ d`, and `y` differs from `f.eval ∘ α`
on at most `e` positions, EVERY `BWKeySolution α y d e` satisfies `sol.Q = sol.E * f` and
`sol.Q / sol.E = f`. -/
theorem bw_key_eq_unique_quotient {m d e : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {α y : Fin m → F} (hα : Function.Injective α)
    {f : Polynomial F} (hf : f.natDegree ≤ d)
    (herr : (Finset.univ.filter fun j : Fin m => y j ≠ f.eval (α j)).card ≤ e)
    (hgap : 2 * e + d < m) (sol : BWKeySolution α y d e) :
    sol.Q = sol.E * f ∧ sol.Q / sol.E = f := by
  have hEq : sol.Q = sol.E * f := by
    by_contra hne
    let R : Polynomial F := sol.Q - sol.E * f
    have hR_ne : R ≠ 0 := sub_ne_zero.mpr hne
    have hR_deg : R.natDegree ≤ d + e := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      refine max_le sol.Q_deg ?_
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hE_deg := sol.E_deg
      omega
    let good : Finset (Fin m) := Finset.univ.filter fun j : Fin m => y j = f.eval (α j)
    let bad : Finset (Fin m) := Finset.univ.filter fun j : Fin m => y j ≠ f.eval (α j)
    have hbad_le : bad.card ≤ e := herr
    have hpart : good.card + bad.card = m := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun j => y j = f.eval (α j))
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    let S : Finset F := good.image α
    have hS_card : S.card = good.card := Finset.card_image_of_injective good hα
    have hS_roots : S.filter (fun a => R.eval a = 0) = S := by
      rw [Finset.filter_eq_self]
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, sol.key_eq j, hj, mul_comm, sub_self]
    have hroots := card_filter_eval_zero_le_natDegree hR_ne S
    rw [hS_roots, hS_card] at hroots
    omega
  refine ⟨hEq, ?_⟩
  rw [hEq, mul_div_cancel_left₀ f sol.E_ne_zero]

/-- Unique Berlekamp–Welch polynomial decoder: chooses any `BWKeySolution` and returns `Q / E`
(defaulting to `0` if no key-equation solution exists). -/
noncomputable def bwDecode {m : ℕ} {F : Type*} [Field F]
    (α y : Fin m → F) (d e : ℕ) : Polynomial F :=
  letI := Classical.dec (Nonempty (BWKeySolution α y d e))
  if h : Nonempty (BWKeySolution α y d e) then
    let sol := Classical.choice h
    sol.Q / sol.E
  else
    0

/-- **Berlekamp–Welch Unique Decoding Theorem (`bw_unique_decode_exact`):**
If `α : Fin m → F` is injective, `f.natDegree ≤ d`, `2 * e + d < m`, and `y` disagrees with
`f.eval ∘ α` on at most `e` coordinates, then `bwDecode α y d e = f` (and in particular
`(bwDecode α y d e).eval 0 = f.eval 0`). -/
theorem bw_unique_decode_exact {m d e : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {α y : Fin m → F} (hα : Function.Injective α)
    {f : Polynomial F} (hf : f.natDegree ≤ d)
    (herr : (Finset.univ.filter fun j : Fin m => y j ≠ f.eval (α j)).card ≤ e)
    (hgap : 2 * e + d < m) :
    bwDecode α y d e = f ∧ (bwDecode α y d e).eval 0 = f.eval 0 := by
  have hnonempty : Nonempty (BWKeySolution α y d e) :=
    ⟨bw_error_locator_exists α y f hf herr⟩
  have hdec : bwDecode α y d e = f := by
    unfold bwDecode
    simp only [hnonempty, ↓reduceDIte]
    exact (bw_key_eq_unique_quotient hα hf herr hgap (Classical.choice hnonempty)).2
  exact ⟨hdec, by rw [hdec]⟩

/-- Quadratic-curve Berlekamp–Welch self-corrector at target point `x : V` with random curve
coefficients `(r₁, r₂) : V × V`, querying `O` at `m` distinct nonzero points `α j` and decoding a
degree-`≤ d` curve polynomial with error budget `e`. -/
noncomputable def quadBWSelfCorrect {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m : ℕ} (O : V → F) (α : Fin m → F) (d e : ℕ) (x r₁ r₂ : V) : F :=
  (bwDecode α (fun j => O (quadCurvePoint x r₁ r₂ (α j))) d e).eval 0

/-! ## Section 3: Pairwise-Independent Chebyshev Concentration on Quadratic Curves -/

/-- Indicator count of oracle errors along the `m` curve points `quadCurvePoint x r₁ r₂ (α j)`. -/
def quadErrorCount {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
    {m : ℕ} (g O : V → F) (α : Fin m → F) (x : V) (p : V × V) : ℕ :=
  (Finset.univ.filter fun j : Fin m =>
    O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j))).card

/-- Exact first moment (expectation sum) of `quadErrorCount` over all `(r₁, r₂) ∈ V × V`. -/
theorem sum_quadErrorCount {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {m : ℕ}
    (g O : V → F) {α : Fin m → F} (hα_ne : ∀ j : Fin m, α j ≠ 0) (x : V) :
    ∑ p : V × V, (quadErrorCount g O α x p : ℚ) =
      (m : ℚ) * (Fintype.card V : ℚ) *
        ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) := by
  have hnat :
      ∑ p : V × V, quadErrorCount g O α x p =
        m * Fintype.card V * (Finset.univ.filter fun y : V => O y ≠ g y).card := by
    unfold quadErrorCount
    have hcard_f : ∀ p : V × V,
        (Finset.univ.filter fun j : Fin m =>
          O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j))).card =
          ∑ j : Fin m,
            if O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j))
            then 1 else 0 := fun p => Finset.card_filter _ _
    simp_rw [hcard_f]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin m,
        (∑ p : V × V,
          if O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j)) then 1 else 0) =
          Fintype.card V * (Finset.univ.filter fun y : V => O y ≠ g y).card := by
      intro j
      rw [← Finset.card_filter]
      exact quadCurve_marginal_uniform x (hα_ne j) (fun y => O y ≠ g y)
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  exact_mod_cast hnat

/-- Exact second moment of `quadErrorCount` over all `(r₁, r₂) ∈ V × V` via pairwise independence. -/
theorem sum_sq_quadErrorCount {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {m : ℕ}
    (g O : V → F) {α : Fin m → F} (hα : Function.Injective α)
    (hα_ne : ∀ j : Fin m, α j ≠ 0) (x : V) :
    let B : ℚ := (Finset.univ.filter fun y : V => O y ≠ g y).card
    let N : ℚ := Fintype.card V
    ∑ p : V × V, (quadErrorCount g O α x p : ℚ) ^ 2 =
      (m : ℚ) * N * B + (m : ℚ) * ((m : ℚ) - 1) * B ^ 2 := by
  intro B N
  let I : Fin m → V × V → ℚ := fun j p =>
    if O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j)) then 1 else 0
  have hcount : ∀ p : V × V, (quadErrorCount g O α x p : ℚ) = ∑ j : Fin m, I j p := by
    intro p
    unfold quadErrorCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [I]
    split_ifs <;> simp
  have hsq : ∀ p : V × V,
      (quadErrorCount g O α x p : ℚ) ^ 2 = ∑ j : Fin m, ∑ l : Fin m, I j p * I l p := by
    intro p
    rw [hcount p, sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ j : Fin m,
      ∑ p : V × V, ∑ l : Fin m, I j p * I l p = ∑ l : Fin m, ∑ p : V × V, I j p * I l p :=
    fun j => Finset.sum_comm
  simp_rw [hswap]
  have hdiag : ∀ j : Fin m, ∑ p : V × V, I j p * I j p = N * B := by
    intro j
    have hprod : ∀ p : V × V, I j p * I j p = I j p := by
      intro p
      dsimp only [I]
      split_ifs <;> simp
    simp_rw [hprod]
    have hcast :
        (∑ p : V × V, I j p) =
          ((Finset.univ.filter fun p : V × V =>
            O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j))).card : ℚ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [I]
      split_ifs <;> simp
    rw [hcast, quadCurve_marginal_uniform x (hα_ne j) (fun y => O y ≠ g y)]
    push_cast
    rfl
  have hoff : ∀ j l : Fin m, j ≠ l → ∑ p : V × V, I j p * I l p = B ^ 2 := by
    intro j l hjl
    have hne : α j ≠ α l := fun h => hjl (hα h)
    have hpair : ∀ p : V × V, I j p * I l p =
        if O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j)) ∧
            O (quadCurvePoint x p.1 p.2 (α l)) ≠ g (quadCurvePoint x p.1 p.2 (α l))
        then 1 else 0 := by
      intro p
      dsimp only [I]
      by_cases h1 : O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j)) <;>
        by_cases h2 : O (quadCurvePoint x p.1 p.2 (α l)) ≠ g (quadCurvePoint x p.1 p.2 (α l)) <;>
        simp [h1, h2]
    simp_rw [hpair]
    have hnat := quadCurve_pairwise_uniform x (hα_ne j) (hα_ne l) hne
      (fun y => O y ≠ g y) (fun y => O y ≠ g y)
    have hcast :
        (∑ p : V × V,
          if O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j)) ∧
              O (quadCurvePoint x p.1 p.2 (α l)) ≠ g (quadCurvePoint x p.1 p.2 (α l))
          then (1 : ℚ) else 0) =
          ((Finset.univ.filter fun p : V × V =>
              O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j)) ∧
              O (quadCurvePoint x p.1 p.2 (α l)) ≠ g (quadCurvePoint x p.1 p.2 (α l))).card : ℚ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [hcast, hnat]
    push_cast
    ring
  have hinner : ∀ j : Fin m,
      ∑ l : Fin m, ∑ p : V × V, I j p * I l p = N * B + ((m : ℚ) - 1) * B ^ 2 := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdiag j]
    congr 1
    have herase : ∑ l ∈ Finset.univ.erase j, ∑ p : V × V, I j p * I l p =
        ∑ _l ∈ Finset.univ.erase j, B ^ 2 :=
      Finset.sum_congr rfl fun l hl => hoff j l (Finset.ne_of_mem_erase hl).symm
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
    rw [nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one]
  simp_rw [hinner]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Exact Pairwise-Independent Variance Identity on Quadratic Curves (`sum_var_quadErrorCount`):**
Let `p₀ = #{y | O y ≠ g y} / |V|` be the oracle error rate. Then
`∑_{(r₁, r₂) ∈ V × V} (Z(r₁, r₂) - m · p₀)² = |V|² · m · p₀ · (1 - p₀)`. -/
theorem sum_var_quadErrorCount {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {m : ℕ}
    (g O : V → F) {α : Fin m → F} (hα : Function.Injective α)
    (hα_ne : ∀ j : Fin m, α j ≠ 0) (x : V) :
    let N : ℚ := Fintype.card V
    let p₀ : ℚ := ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) / N
    ∑ p : V × V, ((quadErrorCount g O α x p : ℚ) - (m : ℚ) * p₀) ^ 2 =
      N ^ 2 * (m : ℚ) * p₀ * (1 - p₀) := by
  intro N p₀
  have hN_pos : 0 < N := by
    have : Nonempty V := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  let B : ℚ := (Finset.univ.filter fun y : V => O y ≠ g y).card
  have hp₀ : p₀ = B / N := rfl
  have hB : B = N * p₀ := by rw [hp₀]; field_simp
  have hexpand : ∀ p : V × V,
      ((quadErrorCount g O α x p : ℚ) - (m : ℚ) * p₀) ^ 2 =
        (quadErrorCount g O α x p : ℚ) ^ 2 -
          2 * ((m : ℚ) * p₀) * (quadErrorCount g O α x p : ℚ) + ((m : ℚ) * p₀) ^ 2 := by
    intro p; ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sq_quadErrorCount g O hα hα_ne x, sum_quadErrorCount g O hα_ne x]
  have hcard : (Finset.univ : Finset (V × V)).card = Fintype.card V * Fintype.card V := by
    rw [Finset.card_univ, Fintype.card_prod]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  change (m : ℚ) * N * B + (m : ℚ) * ((m : ℚ) - 1) * B ^ 2 -
      2 * ((m : ℚ) * p₀) * ((m : ℚ) * N * B) +
      ((Fintype.card V * Fintype.card V : ℕ) : ℚ) * ((m : ℚ) * p₀) ^ 2 =
    N ^ 2 * (m : ℚ) * p₀ * (1 - p₀)
  have hNsq : ((Fintype.card V * Fintype.card V : ℕ) : ℚ) = N ^ 2 := by
    push_cast
    ring
  rw [hNsq, hB]
  ring

/-- **Pairwise-Independent Chebyshev Tail Bound on Quadratic Curves
(`quadCurve_chebyshev_error_bound`):**
Whenever `O` has error rate `p₀ ≤ ε` with `(m : ℚ) * ε < (e + 1 : ℕ)`, the fraction of quadratic
curves `(r₁, r₂) ∈ V × V` experiencing strictly more than `e` errors among the `m` points `α j` is
at most `(m : ℚ) * p₀ * (1 - p₀) / ((e + 1 : ℕ) - (m : ℚ) * p₀) ^ 2` and therefore at most
`(m : ℚ) / (4 * ((e + 1 : ℕ) - (m : ℚ) * ε) ^ 2)`. -/
theorem quadCurve_chebyshev_error_bound {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {m e : ℕ}
    (g O : V → F) {α : Fin m → F} (hα : Function.Injective α)
    (hα_ne : ∀ j : Fin m, α j ≠ 0) (x : V) {ε : ℚ}
    (herr : ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) / (Fintype.card V : ℚ) ≤ ε)
    (hgap : (m : ℚ) * ε < ((e + 1 : ℕ) : ℚ)) :
    ((Finset.univ.filter fun p : V × V => e < quadErrorCount g O α x p).card : ℚ) /
        (Fintype.card (V × V) : ℚ) ≤
      (m : ℚ) / (4 * (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ε) ^ 2) := by
  let N : ℚ := Fintype.card V
  have hN_pos : 0 < N := by
    have : Nonempty V := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let p₀ : ℚ := ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) / N
  have hp₀_le : p₀ ≤ ε := herr
  have hp₀_nonneg : 0 ≤ p₀ := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hp₀_le_one : p₀ ≤ 1 := by
    have hcard : (Finset.univ.filter fun y : V => O y ≠ g y).card ≤ Fintype.card V := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun y : V => O y ≠ g y)
    exact (div_le_one hN_pos).mpr (Nat.cast_le.mpr hcard)
  have hmp₀_lt : (m : ℚ) * p₀ < ((e + 1 : ℕ) : ℚ) := by
    have h1 : (m : ℚ) * p₀ ≤ (m : ℚ) * ε := mul_le_mul_of_nonneg_left hp₀_le (Nat.cast_nonneg m)
    linarith
  let Δ : ℚ := ((e + 1 : ℕ) : ℚ) - (m : ℚ) * ε
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  let badCurves : Finset (V × V) := Finset.univ.filter fun p : V × V => e < quadErrorCount g O α x p
  have hmarkov : (badCurves.card : ℚ) * Δ ^ 2 ≤
      ∑ p : V × V, ((quadErrorCount g O α x p : ℚ) - (m : ℚ) * p₀) ^ 2 := by
    calc
      (badCurves.card : ℚ) * Δ ^ 2 = ∑ _p ∈ badCurves, Δ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ badCurves, ((quadErrorCount g O α x p : ℚ) - (m : ℚ) * p₀) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [badCurves, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hge : ((e + 1 : ℕ) : ℚ) ≤ (quadErrorCount g O α x p : ℚ) := by
          exact_mod_cast (Nat.succ_le_of_lt hp)
        have hdiff : Δ ≤ (quadErrorCount g O α x p : ℚ) - (m : ℚ) * p₀ := by
          have hmul : (m : ℚ) * p₀ ≤ (m : ℚ) * ε :=
            mul_le_mul_of_nonneg_left hp₀_le (Nat.cast_nonneg m)
          dsimp only [Δ]
          linarith
        nlinarith
      _ ≤ ∑ p : V × V, ((quadErrorCount g O α x p : ℚ) - (m : ℚ) * p₀) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun p => sq_nonneg _
  rw [sum_var_quadErrorCount g O hα hα_ne x] at hmarkov
  have hp_quad : p₀ * (1 - p₀) ≤ (1 : ℚ) / 4 := by
    nlinarith [sq_nonneg (p₀ - (1 : ℚ) / 2)]
  have hvar_le : N ^ 2 * (m : ℚ) * p₀ * (1 - p₀) ≤ N ^ 2 * (m : ℚ) / 4 := by
    have hnonneg : 0 ≤ N ^ 2 * (m : ℚ) := by positivity
    calc
      N ^ 2 * (m : ℚ) * p₀ * (1 - p₀) = (N ^ 2 * (m : ℚ)) * (p₀ * (1 - p₀)) := by ring
      _ ≤ (N ^ 2 * (m : ℚ)) * ((1 : ℚ) / 4) := mul_le_mul_of_nonneg_left hp_quad hnonneg
      _ = N ^ 2 * (m : ℚ) / 4 := by ring
  have hcomb : (badCurves.card : ℚ) * Δ ^ 2 ≤ N ^ 2 * (m : ℚ) / 4 := hmarkov.trans hvar_le
  have hcard_prod : (Fintype.card (V × V) : ℚ) = N ^ 2 := by
    rw [Fintype.card_prod]
    push_cast
    ring
  rw [hcard_prod]
  have hden_pos : 0 < 4 * Δ ^ 2 := by positivity
  rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hden_pos]
  linarith

/-- **General GLRSW / Berlekamp–Welch Error-Resilient Self-Correction (`lipton91_bw_noisy_rsr`):**
For any function `g : V → F` whose restriction to every quadratic curve `t ↦ x + t • r₁ + t² • r₂`
is a univariate polynomial of degree `≤ d_curve`, and any oracle `O` with error rate `≤ ε`:
given `m` distinct nonzero nodes `α` and error budget `e` with `2 * e + d_curve < m` and
`m * ε < e + 1`, `quadBWSelfCorrect O α d_curve e x r₁ r₂` recovers `g x` with probability at least
`1 - m / (4 * (e + 1 - m * ε)²)`. -/
theorem lipton91_bw_noisy_rsr {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {m d_curve e : ℕ}
    (g O : V → F) {α : Fin m → F} (hα : Function.Injective α)
    (hα_ne : ∀ j : Fin m, α j ≠ 0) (x : V)
    (hpoly : ∀ r₁ r₂ : V, ∃ f : Polynomial F,
      f.natDegree ≤ d_curve ∧ ∀ t : F, f.eval t = g (quadCurvePoint x r₁ r₂ t))
    (hbw : 2 * e + d_curve < m) {ε : ℚ}
    (herr : ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) / (Fintype.card V : ℚ) ≤ ε)
    (hgap : (m : ℚ) * ε < ((e + 1 : ℕ) : ℚ)) :
    1 - (m : ℚ) / (4 * (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ε) ^ 2) ≤
      ((Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 = g x).card : ℚ) /
        (Fintype.card (V × V) : ℚ) := by
  have hprod_pos : (0 : ℚ) < (Fintype.card (V × V) : ℚ) := by
    have : Nonempty V := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsub :
      (Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 ≠ g x) ⊆
        (Finset.univ.filter fun p : V × V => e < quadErrorCount g O α x p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hnot
    have hle : quadErrorCount g O α x p ≤ e := Nat.le_of_not_lt hnot
    obtain ⟨f, hf_deg, hf_eval⟩ := hpoly p.1 p.2
    have herr_f : (Finset.univ.filter fun j : Fin m =>
        O (quadCurvePoint x p.1 p.2 (α j)) ≠ f.eval (α j)).card ≤ e := by
      have heq : (Finset.univ.filter fun j : Fin m =>
          O (quadCurvePoint x p.1 p.2 (α j)) ≠ f.eval (α j)) =
          (Finset.univ.filter fun j : Fin m =>
            O (quadCurvePoint x p.1 p.2 (α j)) ≠ g (quadCurvePoint x p.1 p.2 (α j))) := by
        congr 1
        funext j
        rw [hf_eval (α j)]
      rw [heq]
      exact hle
    have hdec := (bw_unique_decode_exact hα hf_deg herr_f hbw).2
    have h0 : f.eval 0 = g x := by
      rw [hf_eval 0]
      simp [quadCurvePoint]
    exact hp (hdec.trans h0)
  have hfail_le :
      ((Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 ≠ g x).card : ℚ) /
          (Fintype.card (V × V) : ℚ) ≤
        (m : ℚ) / (4 * (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ε) ^ 2) := by
    calc
      ((Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 ≠ g x).card : ℚ) /
          (Fintype.card (V × V) : ℚ)
          ≤ ((Finset.univ.filter fun p : V × V => e < quadErrorCount g O α x p).card : ℚ) /
              (Fintype.card (V × V) : ℚ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hprod_pos.le
      _ ≤ (m : ℚ) / (4 * (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ε) ^ 2) :=
            quadCurve_chebyshev_error_bound g O hα hα_ne x herr hgap
  have hpart :
      (Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 = g x).card +
        (Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 ≠ g x).card =
        Fintype.card (V × V) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (V × V)))
      (p := fun p => quadBWSelfCorrect O α d_curve e x p.1 p.2 = g x)
    simpa only [Finset.card_univ] using h
  have hpartQ :
      ((Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 = g x).card : ℚ) +
        ((Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 ≠ g x).card : ℚ) =
        (Fintype.card (V × V) : ℚ) := by
    exact_mod_cast hpart
  have hsum_prob :
      ((Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 = g x).card : ℚ) /
          (Fintype.card (V × V) : ℚ) +
        ((Finset.univ.filter fun p : V × V =>
          quadBWSelfCorrect O α d_curve e x p.1 p.2 ≠ g x).card : ℚ) /
          (Fintype.card (V × V) : ℚ) = 1 := by
    rw [← add_div, hpartQ, div_self (ne_of_gt hprod_pos)]
  linarith

/-- **Noisy `3/4 + δ` Agreement Specialization (`lipton91_bw_noisy_rsr_three_quarters`):**
For any function `g : V → F` whose quadratic-curve restrictions have degree `≤ d_curve`, and any
oracle `O` with error rate `≤ 1/4 - δ` (`0 < δ`, i.e. agreement `≥ 3/4 + δ`):
choosing `m` distinct nonzero points with `m < |F|`, `((d_curve + 1 : ℕ) : ℚ) ≤ (m : ℚ) * δ`,
and `3 ≤ (m : ℚ) * δ ^ 2`, Berlekamp–Welch decoding with budget `e = (m - d_curve - 1) / 2`
recovers `g x` with probability at least `2 / 3` on every `x : V`! -/
theorem lipton91_bw_noisy_rsr_three_quarters {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] {m d_curve : ℕ}
    (g O : V → F)
    (hpoly : ∀ x r₁ r₂ : V, ∃ f : Polynomial F,
      f.natDegree ≤ d_curve ∧ ∀ t : F, f.eval t = g (quadCurvePoint x r₁ r₂ t))
    (hm_lt : m < Fintype.card F) {δ : ℚ} (hδ : 0 < δ)
    (herr : ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) / (Fintype.card V : ℚ) ≤
        (1 : ℚ) / 4 - δ)
    (hm_deg : ((d_curve + 1 : ℕ) : ℚ) ≤ (m : ℚ) * δ)
    (hm_var : (3 : ℚ) ≤ (m : ℚ) * δ ^ 2) :
    ∃ α : Fin m → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      ∀ x : V,
        (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun p : V × V =>
              quadBWSelfCorrect O α d_curve ((m - d_curve - 1) / 2) x p.1 p.2 = g x).card : ℚ) /
            (Fintype.card (V × V) : ℚ) := by
  have hδ_le : δ ≤ (1 : ℚ) / 4 := by
    have h0 : (0 : ℚ) ≤ ((Finset.univ.filter fun y : V => O y ≠ g y).card : ℚ) /
        (Fintype.card V : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hm_gt_d : d_curve + 1 ≤ m := by
    have h1 : ((d_curve + 1 : ℕ) : ℚ) ≤ (m : ℚ) * ((1 : ℚ) / 4) := by
      have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_left hδ_le hm_nn
      linarith
    have h2 : ((d_curve + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by linarith
    exact_mod_cast h2
  let e : ℕ := (m - d_curve - 1) / 2
  have hbw : 2 * e + d_curve < m := by
    dsimp only [e]
    omega
  have he_lower_nat : m - d_curve ≤ 2 * (e + 1) := by
    dsimp only [e]
    omega
  have he_lower : ((m : ℚ) - (d_curve : ℚ)) / 2 ≤ ((e + 1 : ℕ) : ℚ) := by
    have hcast : ((m - d_curve : ℕ) : ℚ) ≤ ((2 * (e + 1) : ℕ) : ℚ) :=
      Nat.cast_le.mpr he_lower_nat
    have hsub : ((m - d_curve : ℕ) : ℚ) = (m : ℚ) - (d_curve : ℚ) :=
      Nat.cast_sub (by omega)
    rw [hsub] at hcast
    have hmul2 : ((2 * (e + 1) : ℕ) : ℚ) = 2 * ((e + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hmul2] at hcast
    linarith
  have hmargin : (m : ℚ) * δ / 2 ≤ ((e + 1 : ℕ) : ℚ) - (m : ℚ) * ((1 : ℚ) / 4 - δ) := by
    have hd_le : (d_curve : ℚ) ≤ (m : ℚ) * δ := by
      have : ((d_curve : ℚ) + 1) ≤ (m : ℚ) * δ := by exact_mod_cast hm_deg
      linarith
    have hm_pos : (0 : ℚ) < (m : ℚ) := by
      have : (0 : ℚ) < (m : ℚ) * δ := by
        have : (0 : ℚ) < ((d_curve + 1 : ℕ) : ℚ) := by positivity
        linarith
      exact pos_of_mul_pos_left this hδ.le
    linarith
  have hm_pos : (0 : ℚ) < (m : ℚ) := by
    have : (0 : ℚ) < (m : ℚ) * δ := by
      have : (0 : ℚ) < ((d_curve + 1 : ℕ) : ℚ) := by positivity
      linarith
    exact pos_of_mul_pos_left this hδ.le
  have hgap : (m : ℚ) * ((1 : ℚ) / 4 - δ) < ((e + 1 : ℕ) : ℚ) := by
    have : 0 < (m : ℚ) * δ / 2 := by positivity
    linarith
  obtain ⟨α, hα, hα_ne⟩ := exists_distinct_nonzero_points (F := F) hm_lt
  refine ⟨α, hα, hα_ne, fun x => ?_⟩
  have hmain := lipton91_bw_noisy_rsr g O hα hα_ne x (hpoly x) hbw herr hgap
  have htail :
      (m : ℚ) / (4 * (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ((1 : ℚ) / 4 - δ)) ^ 2) ≤ (1 : ℚ) / 3 := by
    have hsq_ge : ((m : ℚ) * δ / 2) ^ 2 ≤
        (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ((1 : ℚ) / 4 - δ)) ^ 2 := by
      have hpos_lhs : 0 ≤ (m : ℚ) * δ / 2 := by positivity
      nlinarith
    have hden_ge : (m : ℚ) ^ 2 * δ ^ 2 ≤
        4 * (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ((1 : ℚ) / 4 - δ)) ^ 2 := by
      have : 4 * ((m : ℚ) * δ / 2) ^ 2 = (m : ℚ) ^ 2 * δ ^ 2 := by ring
      linarith
    have hden_pos : 0 < 4 * (((e + 1 : ℕ) : ℚ) - (m : ℚ) * ((1 : ℚ) / 4 - δ)) ^ 2 := by
      have : 0 < (m : ℚ) ^ 2 * δ ^ 2 := by positivity
      linarith
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 3)]
    nlinarith
  linarith

/-- **Noisy `3/4 + δ` Agreement Specialization for the `n × n` Permanent
(`lipton91_bw_noisy_rsr_perm`):**
Any oracle `O : Matrix (Fin n) (Fin n) F → F` agreeing with `permMat` on at least a `3/4 + δ`
fraction of `Matrix (Fin n) (Fin n) F` (`0 < δ`) yields an `m`-query quadratic-curve
Berlekamp–Welch self-corrector recovering `permMat A` with probability `≥ 2/3` on EVERY matrix `A`
whenever `m < |F|`, `2 * n + 1 ≤ m * δ`, and `3 ≤ m * δ²`. -/
theorem lipton91_bw_noisy_rsr_perm {n m : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (O : Matrix (Fin n) (Fin n) F → F) (hm_lt : m < Fintype.card F) {δ : ℚ} (hδ : 0 < δ)
    (herr : ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F =>
        O M ≠ permMat M).card : ℚ) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ (1 : ℚ) / 4 - δ)
    (hm_deg : ((2 * n + 1 : ℕ) : ℚ) ≤ (m : ℚ) * δ)
    (hm_var : (3 : ℚ) ≤ (m : ℚ) * δ ^ 2) :
    ∃ α : Fin m → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) F,
        (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
              quadBWSelfCorrect O α (2 * n) ((m - 2 * n - 1) / 2) A p.1 p.2 =
                permMat A).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) : ℚ) :=
  lipton91_bw_noisy_rsr_three_quarters permMat O
    (fun A R₁ R₂ => ⟨permQuadPoly A R₁ R₂, natDegree_permQuadPoly_le A R₁ R₂,
      eval_permQuadPoly A R₁ R₂⟩)
    hm_lt hδ herr hm_deg hm_var

/-! ## Section 4: Majority-Vote Amplification (`2/3` → `1 - (8/9)^k`) -/

/-- Exact majority-vote failure predicate over `2 * k + 1` independent trials: the tuple fails if
strictly more than `k` (i.e. at least `k + 1`) coordinates fail. -/
def majorityFails {Ω : Type*} {k : ℕ} (good : Ω → Prop) [DecidablePred good]
    (ω : Fin (2 * k + 1) → Ω) : Prop :=
  k + 1 ≤ (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ good (ω i)).card

instance {Ω : Type*} {k : ℕ} (good : Ω → Prop) [DecidablePred good] :
    DecidablePred (majorityFails (k := k) good) := fun ω =>
  inferInstanceAs (Decidable (k + 1 ≤ (Finset.univ.filter fun i => ¬ good (ω i)).card))

/-- **Exact Independent Majority-Vote Error Bound (`majority_amplification_bound`):**
If a single trial succeeds on `Ω` with failure rate `p₀ ≤ η` (`0 ≤ η ≤ 1/2`), then the fraction of
`(2 * k + 1)`-tuples on which majority vote fails is at most `(4 * η * (1 - η)) ^ k`
(in particular `≤ (8/9) ^ k` when `η = 1/3`). -/
theorem majority_amplification_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (good : Ω → Prop) [DecidablePred good] (k : ℕ) {η : ℚ}
    (hη_nn : 0 ≤ η) (hη_half : η ≤ (1 : ℚ) / 2)
    (hfail : ((Finset.univ.filter fun ω : Ω => ¬ good ω).card : ℚ) / (Fintype.card Ω : ℚ) ≤ η) :
    ((Finset.univ.filter fun ω : Fin (2 * k + 1) → Ω => majorityFails good ω).card : ℚ) /
        (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) ≤
      (4 * η * (1 - η)) ^ k := by
  let N : ℚ := Fintype.card Ω
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let B : ℚ := (Finset.univ.filter fun ω : Ω => ¬ good ω).card
  let G : ℚ := (Finset.univ.filter fun ω : Ω => good ω).card
  let p₀ : ℚ := B / N
  have hBG : G + B = N := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Ω)) (p := good)
    rw [Finset.card_univ] at h
    have hq := congrArg (fun m : ℕ => (m : ℚ)) h
    simpa only [Nat.cast_add, G, B, N] using hq
  have hp₀_nn : 0 ≤ p₀ := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hp₀_le : p₀ ≤ η := hfail
  have h1mp₀ : G / N = 1 - p₀ := by
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    dsimp only [p₀]
    field_simp [hN_ne]
    linarith
  -- Case split on whether `p₀ = 0` (trivial) or `p₀ > 0` (exponential tilting).
  by_cases hp0 : p₀ = 0
  · have hB0 : (Finset.univ.filter fun ω : Ω => ¬ good ω).card = 0 := by
      have hB_q : B = 0 := by
        dsimp only [p₀] at hp0
        exact (div_eq_zero_iff.mp hp0).resolve_right (ne_of_gt hN_pos)
      exact Nat.cast_eq_zero.mp hB_q
    have hnone : ∀ ω : Ω, good ω := by
      intro ω
      by_contra hng
      have hmem : ω ∈ Finset.univ.filter fun ω : Ω => ¬ good ω := by simp [hng]
      have hpos := Finset.card_pos.mpr ⟨ω, hmem⟩
      omega
    have hzero : (Finset.univ.filter fun ω : Fin (2 * k + 1) → Ω => majorityFails good ω).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ω _
      unfold majorityFails
      have hempty : (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ good (ω i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        exact not_not.mpr (hnone (ω i))
      rw [hempty, Finset.card_empty]
      omega
    rw [hzero, Nat.cast_zero, zero_div]
    have hbase : 0 ≤ 4 * η * (1 - η) := by nlinarith
    exact pow_nonneg hbase k
  · have hp₀_pos : 0 < p₀ := lt_of_le_of_ne hp₀_nn (Ne.symm hp0)
    have hp₀_lt1 : p₀ < 1 := by linarith
    have h1mp₀_pos : 0 < 1 - p₀ := by linarith
    let w : Ω → ℚ := fun ω => if good ω then p₀ else 1 - p₀
    have hw_nn : ∀ ω : Ω, 0 ≤ w ω := by
      intro ω
      dsimp only [w]
      split_ifs <;> linarith
    have hprod_sum :
        ∑ ω : Fin (2 * k + 1) → Ω, (∏ i : Fin (2 * k + 1), w (ω i)) =
          (∑ x : Ω, w x) ^ (2 * k + 1) := by
      exact (Fintype.sum_pow w (2 * k + 1)).symm
    have hsum_w : ∑ x : Ω, w x = N * (2 * p₀ * (1 - p₀)) := by
      have hsplit : ∑ x : Ω, w x =
          (∑ _x ∈ Finset.univ.filter good, p₀) +
            (∑ _x ∈ Finset.univ.filter (fun x => ¬ good x), (1 - p₀)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ good w]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_filter] at hx
          simp [w, hx.2]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_filter] at hx
          simp [w, hx.2]
      rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hG_eq : G = N * (1 - p₀) := by
        have hN_ne : N ≠ 0 := ne_of_gt hN_pos
        have := congrArg (· * N) h1mp₀
        field_simp [hN_ne] at this ⊢
        linarith
      have hB_eq : B = N * p₀ := by
        dsimp only [p₀]
        field_simp [ne_of_gt hN_pos]
      change G * p₀ + B * (1 - p₀) = N * (2 * p₀ * (1 - p₀))
      rw [hG_eq, hB_eq]
      ring
    have hlower : ∀ ω : Fin (2 * k + 1) → Ω, majorityFails good ω →
        (1 - p₀) ^ (k + 1) * p₀ ^ k ≤ ∏ i : Fin (2 * k + 1), w (ω i) := by
      intro ω hfail_ω
      let badIdx : Finset (Fin (2 * k + 1)) :=
        Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ good (ω i)
      let goodIdx : Finset (Fin (2 * k + 1)) :=
        Finset.univ.filter fun i : Fin (2 * k + 1) => good (ω i)
      have hprod_split : ∏ i : Fin (2 * k + 1), w (ω i) =
          (1 - p₀) ^ badIdx.card * p₀ ^ goodIdx.card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ¬ good (ω i))
          (fun i => w (ω i))]
        congr 1
        · calc
            ∏ i ∈ badIdx, w (ω i) = ∏ _i ∈ badIdx, (1 - p₀) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              simp only [badIdx, Finset.mem_filter] at hi
              simp [w, hi.2]
            _ = (1 - p₀) ^ badIdx.card := Finset.prod_const _
        · have hgood_eq :
              Finset.univ.filter (fun i : Fin (2 * k + 1) => ¬ ¬ good (ω i)) = goodIdx := by
            ext i; simp [goodIdx]
          rw [hgood_eq]
          calc
            ∏ i ∈ goodIdx, w (ω i) = ∏ _i ∈ goodIdx, p₀ := by
              refine Finset.prod_congr rfl fun i hi => ?_
              simp only [goodIdx, Finset.mem_filter] at hi
              simp [w, hi.2]
            _ = p₀ ^ goodIdx.card := Finset.prod_const _
      rw [hprod_split]
      have hsum_idx : goodIdx.card + badIdx.card = 2 * k + 1 := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * k + 1)))) (p := fun i => good (ω i))
        simpa only [Finset.card_univ, Fintype.card_fin] using h
      have hbad_ge : k + 1 ≤ badIdx.card := hfail_ω
      have hgood_le : goodIdx.card ≤ k := by omega
      have hextra : badIdx.card = (k + 1) + (k - goodIdx.card) := by omega
      have hksplit : k = goodIdx.card + (k - goodIdx.card) := by omega
      have hple : p₀ ≤ 1 - p₀ := by linarith
      have hpow_le : p₀ ^ (k - goodIdx.card) ≤ (1 - p₀) ^ (k - goodIdx.card) :=
        pow_le_pow_left₀ hp₀_nn hple _
      have hfactor_nn : 0 ≤ (1 - p₀) ^ (k + 1) * p₀ ^ goodIdx.card :=
        mul_nonneg (pow_nonneg h1mp₀_pos.le _) (pow_nonneg hp₀_nn _)
      calc
        (1 - p₀) ^ (k + 1) * p₀ ^ k
            = (1 - p₀) ^ (k + 1) * p₀ ^ (goodIdx.card + (k - goodIdx.card)) := by
              rw [← hksplit]
        _ = ((1 - p₀) ^ (k + 1) * p₀ ^ goodIdx.card) * p₀ ^ (k - goodIdx.card) := by
              rw [pow_add]; ring
        _ ≤ ((1 - p₀) ^ (k + 1) * p₀ ^ goodIdx.card) * (1 - p₀) ^ (k - goodIdx.card) :=
              mul_le_mul_of_nonneg_left hpow_le hfactor_nn
        _ = (1 - p₀) ^ ((k + 1) + (k - goodIdx.card)) * p₀ ^ goodIdx.card := by
              rw [pow_add]; ring
        _ = (1 - p₀) ^ badIdx.card * p₀ ^ goodIdx.card := by rw [← hextra]
    let badTuples : Finset (Fin (2 * k + 1) → Ω) :=
      Finset.univ.filter fun ω => majorityFails good ω
    have hmarkov : (badTuples.card : ℚ) * ((1 - p₀) ^ (k + 1) * p₀ ^ k) ≤
        (N * (2 * p₀ * (1 - p₀))) ^ (2 * k + 1) := by
      calc
        (badTuples.card : ℚ) * ((1 - p₀) ^ (k + 1) * p₀ ^ k)
            = ∑ _ω ∈ badTuples, ((1 - p₀) ^ (k + 1) * p₀ ^ k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ badTuples, (∏ i : Fin (2 * k + 1), w (ω i)) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              simp only [badTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hω
              exact hlower ω hω
        _ ≤ ∑ ω : Fin (2 * k + 1) → Ω, (∏ i : Fin (2 * k + 1), w (ω i)) := by
              refine Finset.sum_le_univ_sum_of_nonneg fun ω =>
                Finset.prod_nonneg fun i _ => hw_nn (ω i)
        _ = (N * (2 * p₀ * (1 - p₀))) ^ (2 * k + 1) := by rw [hprod_sum, hsum_w]
    have hcard_fun : (Fintype.card (Fin (2 * k + 1) → Ω) : ℚ) = N ^ (2 * k + 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      push_cast
      rfl
    rw [hcard_fun]
    have hNpow_pos : 0 < N ^ (2 * k + 1) := pow_pos hN_pos _
    have hden_pos : 0 < (1 - p₀) ^ (k + 1) * p₀ ^ k := by positivity
    have hbound_p0 :
        (badTuples.card : ℚ) / N ^ (2 * k + 1) ≤ (4 * p₀ * (1 - p₀)) ^ k := by
      rw [div_le_iff₀ hNpow_pos]
      have h1 : (badTuples.card : ℚ) ≤
          (N * (2 * p₀ * (1 - p₀))) ^ (2 * k + 1) / ((1 - p₀) ^ (k + 1) * p₀ ^ k) :=
        (le_div_iff₀ hden_pos).mpr hmarkov
      have hsimp :
          (N * (2 * p₀ * (1 - p₀))) ^ (2 * k + 1) / ((1 - p₀) ^ (k + 1) * p₀ ^ k) =
            (2 * p₀) * (4 * p₀ * (1 - p₀)) ^ k * N ^ (2 * k + 1) := by
        have h1mp_ne : (1 - p₀) ≠ 0 := ne_of_gt h1mp₀_pos
        have hp_ne : p₀ ≠ 0 := ne_of_gt hp₀_pos
        have hpow2 : (2 * p₀ * (1 - p₀)) ^ (2 * k + 1) =
            (2 * p₀) * (4 * p₀ * (1 - p₀)) ^ k * ((1 - p₀) ^ (k + 1) * p₀ ^ k) := by
          have hsq : ((2 * p₀ * (1 - p₀)) ^ 2) ^ k =
              (4 * p₀ * (1 - p₀)) ^ k * ((1 - p₀) ^ k * p₀ ^ k) := by
            have hbase : (2 * p₀ * (1 - p₀)) ^ 2 = (4 * p₀ * (1 - p₀)) * ((1 - p₀) * p₀) := by ring
            rw [hbase, mul_pow, mul_pow (1 - p₀) p₀]
          rw [pow_succ, pow_mul, hsq, pow_succ]
          ring
        rw [mul_pow, hpow2]
        have hden_ne : (1 - p₀) ^ (k + 1) * p₀ ^ k ≠ 0 := ne_of_gt hden_pos
        rw [div_eq_iff hden_ne]
        ring
      rw [hsimp] at h1
      have h2p0_le : 2 * p₀ ≤ 1 := by linarith
      have hnonneg : 0 ≤ (4 * p₀ * (1 - p₀)) ^ k * N ^ (2 * k + 1) := by positivity
      calc
        (badTuples.card : ℚ) ≤ (2 * p₀) * ((4 * p₀ * (1 - p₀)) ^ k * N ^ (2 * k + 1)) := by
          linarith
        _ ≤ 1 * ((4 * p₀ * (1 - p₀)) ^ k * N ^ (2 * k + 1)) :=
          mul_le_mul_of_nonneg_right h2p0_le hnonneg
        _ = (4 * p₀ * (1 - p₀)) ^ k * N ^ (2 * k + 1) := one_mul _
    have hmono : 4 * p₀ * (1 - p₀) ≤ 4 * η * (1 - η) := by
      have : 4 * η * (1 - η) - 4 * p₀ * (1 - p₀) = 4 * (η - p₀) * (1 - (η + p₀)) := by ring
      have h1 : 0 ≤ η - p₀ := by linarith
      have h2 : 0 ≤ 1 - (η + p₀) := by linarith
      nlinarith
    exact hbound_p0.trans (pow_le_pow_left₀ (by positivity) hmono k)

end PNP.Lipton91AvgToWorstPermCore
