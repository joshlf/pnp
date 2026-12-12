/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.MultipartyNOFAndLSProtocolCore
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovDirectionalDerivNOFDisjCore
import PNP.PS17CylinderAndGIPCore

/-!
# Beyond-`log n` Multiparty NOF Discrepancy Core (`Fact 2.1`, `Prop 2.7`, `Thm 2.2`, `Thm 4.2`)

This module formalizes Section 2 (`Fact 2.1`, `Proposition 2.7`, `Theorem 2.2`) and Section 4
(`Theorem 4.2`) of Vladimir V. Podolskii and Alexander A. Sherstov, *"Inner Product and Set
Disjointness: Beyond Logarithmically Many Parties"* (ECCC Report No. 184, 2017; *ACM
Transactions on Computation Theory* 12(4):24, 2020, `doi:10.1145/3428671`); `Theorem 4.3` and
Section 4 composition/bounds live in `PNP.PS17BeyondLogDisjTheorem`:

1. **Binomial Inverse-Square-Root & Deviation Moments (`Section 1`):**
   - Proves all three estimates of `Fact 2.1` `(2.2)–(2.4)`: `E[(n - s)^{-1/2}] ≤ ((1 - p) n)^{-1/2}`,
     `E[(s + 1)^{-1/2}] ≤ (q n)^{-1/2}`, and `E[|s - p n|] ≤ √(p (1 - p) n)`.

2. **`L₁` Discrepancy Continuity & Partial-Function Approximate Degree (`Section 2`):**
   - Proves the `m`-fold tensor `L₁` continuity theorem for `ℓ`-discrepancy (`Proposition 2.7`,
     Eq. `(2.12)`).
   - Defines partial approximate degree `HasPartialApproxDegLe` `(2.5)` and `andTildeBool` (`AND̃_n`),
     proving `deg_ε(AND̃_n) ≥ √(n (1 - 2 ε) / 6)` (`Theorem 2.2`).

3. **Symmetric & Truncated-Weight Discrepancy for `DISJ_{n,k}` (`Section 3`):**
   - Defines `σ_{n,k}` and `σ_{n,k,ℓ}` (`sigmaDist`) on `n × k` Boolean matrices and proves the
     tensor `k`-party discrepancy bound (`Theorem 4.2`) via
     `PNP.SherstovDirectionalDerivNOFDisjCore.mu_parity_discrepancy`, `Fact 2.1`, and
     `Proposition 2.7`.
-/

set_option autoImplicit false

namespace PNP.PS17BeyondLogDisjCore

open scoped BigOperators
open Finset
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovDirectionalDerivNOFDisjCore
open PNP.PS17CylinderAndGIPCore

/-- Simplifies an `if` expression whose condition holds. -/
theorem ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

/-- Simplifies an `if` expression whose condition fails. -/
theorem ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- `{0, 1}` real encoding of a Boolean (`false ↦ 0`, `true ↦ 1`). -/
def bool01 (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Set of rows of `X : n × k` that are all `true`. -/
def allOnesRows (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : Finset (Fin n) :=
  Finset.univ.filter fun r => ∀ j : Fin k, X j r = true

/-- Set disjointness `DISJ_{n,k}` (`true` iff no row is all `true`). -/
def disjPS17 (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : Bool :=
  !disj k n X

/-- Partial unique set disjointness `UDISJ_{n,k}` (`some (DISJ_{n,k} X)` when at most one row is
all `true`, and `none` otherwise). -/
def udisjPS17 (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : Option Bool :=
  if (allOnesRows k n X).card ≤ 1 then some (disjPS17 k n X) else none

/-- Characterization of `disjPS17 k n X = true`: no row is all-`true`. -/
theorem disjPS17_eq_true_iff (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) :
    disjPS17 k n X = true ↔ allOnesRows k n X = ∅ := by
  dsimp only [disjPS17, allOnesRows]
  rw [BPSNOFDiscrepancyAndGIPBounds.disj]
  simp [Finset.eq_empty_iff_forall_notMem]

/-! ## Section 1: Binomial Inverse-Square-Root & Deviation Moments (`Fact 2.1`) -/

/-- Binomial probability mass `C(N, s) p^s (1 - p)^(N - s)`. -/
noncomputable def binomProb (N : Nat) (p : ℝ) (s : Nat) : ℝ :=
  (N.choose s : ℝ) * p ^ s * (1 - p) ^ (N - s)

private theorem sum_binomProb {N : Nat} {p : ℝ} :
    (∑ s ∈ range (N + 1), binomProb N p s) = 1 := by
  have hbin : (∑ s ∈ range (N + 1), p ^ s * (1 - p) ^ (N - s) * (N.choose s : ℝ)) = 1 := by
    simpa [add_sub_cancel] using (add_pow p (1 - p) N).symm
  rw [← hbin]
  exact sum_congr rfl fun _ _ => by dsimp only [binomProb]; ring

private theorem sum_binom_terms_eq_one (N : Nat) (p : ℝ) :
    (∑ s ∈ range (N + 1), (N.choose s : ℝ) * p ^ s * (1 - p) ^ (N - s)) = 1 :=
  sum_binomProb

private theorem mul_choose_eq_sub_mul_choose {n s : Nat} (hn : 1 ≤ n) (hs : s < n) :
    n * (n - 1).choose s = (n - s) * n.choose s := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ n - 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ n)
  have hpos : 0 < s.factorial * (n - 1 - s).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hf1 : (n - s).factorial = (n - s) * (n - 1 - s).factorial := by
    have hns : n - s = (n - 1 - s) + 1 := by omega
    rw [hns, Nat.factorial_succ]
  have hf2 : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  calc n * (n - 1).choose s * (s.factorial * (n - 1 - s).factorial)
      = n * ((n - 1).choose s * s.factorial * (n - 1 - s).factorial) := by ring
    _ = n * (n - 1).factorial := by rw [h1]
    _ = n.factorial := hf2.symm
    _ = n.choose s * s.factorial * (n - s).factorial := h2.symm
    _ = (n - s) * n.choose s * (s.factorial * (n - 1 - s).factorial) := by rw [hf1]; ring

/-- Identity `s * C(n, s) = n * C(n - 1, s - 1)` for `1 ≤ s ≤ n`. -/
theorem mul_choose_eq_left_choose {n s : Nat} (hn : 1 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n) :
    s * n.choose s = n * (n - 1).choose (s - 1) := by
  have h1 := mul_choose_eq_sub_mul_choose hn (by omega : n - s < n)
  rw [Nat.choose_symm hsn, show n - (n - s) = s by omega] at h1
  rw [show n - s = (n - 1) - (s - 1) by omega, Nat.choose_symm (by omega : s - 1 ≤ n - 1)] at h1
  exact h1.symm

/-- **Fact 2.1, Eq. `(2.2)` (`ps17_fact2_1_inv_sub`):**
For `n ≥ 1` and `0 ≤ p < 1`, `E_{s ~ Bin(n - 1, p)}[(n - s)^{-1/2}] ≤ 1 / √((1 - p) n)`. -/
theorem ps17_fact2_1_inv_sub {n : Nat} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∑ s ∈ range n, ((n - 1).choose s : ℝ) * p ^ s * (1 - p) ^ (n - 1 - s) /
        Real.sqrt ((n - s : Nat) : ℝ)) ≤
      1 / Real.sqrt ((1 - p) * (n : ℝ)) := by
  let w : Fin n → ℝ := fun s => ((n - 1).choose s.val : ℝ) * p ^ s.val * (1 - p) ^ (n - 1 - s.val)
  let f : Fin n → ℝ := fun s => (Real.sqrt ((n - s.val : Nat) : ℝ))⁻¹
  have hw_nn (s : Fin n) : 0 ≤ w s :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
  have hw_sum : (∑ s : Fin n, w s) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun s => ((n - 1).choose s : ℝ) * p ^ s * (1 - p) ^ (n - 1 - s)),
      show n = (n - 1) + 1 by omega]
    exact sum_binom_terms_eq_one (n - 1) p
  have hsq : (∑ s : Fin n, w s * (f s) ^ 2) ≤ 1 / ((1 - p) * (n : ℝ)) := by
    have h1p : (0 : ℝ) < (1 - p) * (n : ℝ) := mul_pos (by linarith) (by exact_mod_cast hn)
    have hterm (s : Fin n) :
        w s * (f s) ^ 2 = ((n.choose s.val : ℝ) * p ^ s.val * (1 - p) ^ (n - s.val)) /
          ((1 - p) * (n : ℝ)) := by
      have hns_pos : (0 : ℝ) < ((n - s.val : Nat) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt s.isLt
      have hfsq : (f s) ^ 2 = (((n - s.val : Nat) : ℝ))⁻¹ := by
        dsimp only [f]; rw [inv_pow, Real.sq_sqrt (le_of_lt hns_pos)]
      have hch : (n : ℝ) * ((n - 1).choose s.val : ℝ) = ((n - s.val : Nat) : ℝ) * (n.choose s.val : ℝ) := by
        exact_mod_cast mul_choose_eq_sub_mul_choose hn s.isLt
      have hpow : (1 - p) ^ (n - s.val) = (1 - p) * (1 - p) ^ (n - 1 - s.val) := by
        rw [show n - s.val = (n - 1 - s.val) + 1 by have := s.isLt; omega, pow_succ']
      have hne3 : ((n - s.val : Nat) : ℝ) ≠ 0 := ne_of_gt hns_pos
      rw [eq_div_iff (ne_of_gt h1p)]
      dsimp only [w]
      rw [hfsq, hpow]
      have hmul : (((n - 1).choose s.val : ℝ) * p ^ s.val * (1 - p) ^ (n - 1 - s.val) *
          ((n - s.val : Nat) : ℝ)⁻¹ * ((1 - p) * (n : ℝ))) * ((n - s.val : Nat) : ℝ) =
          ((n.choose s.val : ℝ) * p ^ s.val * ((1 - p) * (1 - p) ^ (n - 1 - s.val))) *
            ((n - s.val : Nat) : ℝ) := by
        have hinv : (((n - s.val : Nat) : ℝ))⁻¹ * ((n - s.val : Nat) : ℝ) = 1 := inv_mul_cancel₀ hne3
        linear_combination (p ^ s.val * (1 - p) ^ (n - 1 - s.val) * (1 - p)) * hch +
          (((n - 1).choose s.val : ℝ) * p ^ s.val * (1 - p) ^ (n - 1 - s.val) *
            ((1 - p) * (n : ℝ))) * hinv
      exact mul_right_cancel₀ hne3 hmul
    simp_rw [hterm, ← sum_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt h1p)
    rw [Fin.sum_univ_eq_sum_range (fun s => (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s))]
    have hfull := sum_binom_terms_eq_one n p
    rw [sum_range_succ] at hfull
    have hlast : 0 ≤ (n.choose n : ℝ) * p ^ n * (1 - p) ^ (n - n) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
    linarith
  have hcs := sq_weighted_sum_le hw_nn (f := f)
  rw [hw_sum, one_mul] at hcs
  have hsq' : (∑ s : Fin n, w s * f s) ^ 2 ≤ (1 / Real.sqrt ((1 - p) * (n : ℝ))) ^ 2 := by
    refine (hcs.trans hsq).trans_eq ?_
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (mul_pos (by linarith) (by exact_mod_cast hn)))]
  have hle : ∑ s : Fin n, w s * f s ≤ 1 / Real.sqrt ((1 - p) * (n : ℝ)) := by
    have hsum_nn : 0 ≤ ∑ s : Fin n, w s * f s :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn s) (by dsimp only [f]; positivity)
    nlinarith [Real.sqrt_nonneg ((1 - p) * (n : ℝ)), hsum_nn,
      show (0 : ℝ) ≤ 1 / Real.sqrt ((1 - p) * (n : ℝ)) by positivity]
  refine hle.trans_eq' ?_
  rw [← Fin.sum_univ_eq_sum_range (fun s =>
    ((n - 1).choose s : ℝ) * p ^ s * (1 - p) ^ (n - 1 - s) / Real.sqrt ((n - s : Nat) : ℝ))]
  exact sum_congr rfl fun s _ => by simp [w, f, div_eq_mul_inv]

/-- **Fact 2.1, Eq. `(2.3)` (`ps17_fact2_1_inv_succ`):**
For `n ≥ 1` and `0 < q ≤ 1`, `E_{s ~ Bin(n - 1, q)}[(s + 1)^{-1/2}] ≤ 1 / √(q n)`. -/
theorem ps17_fact2_1_inv_succ {n : Nat} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ s ∈ range n, ((n - 1).choose s : ℝ) * q ^ s * (1 - q) ^ (n - 1 - s) /
        Real.sqrt ((s + 1 : Nat) : ℝ)) ≤
      1 / Real.sqrt (q * (n : ℝ)) := by
  have hsub := ps17_fact2_1_inv_sub hn (p := 1 - q) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hsub
  refine hsub.trans_eq' ?_
  rw [← sum_range_reflect (fun s => ((n - 1).choose s : ℝ) * q ^ s * (1 - q) ^ (n - 1 - s) /
      Real.sqrt ((s + 1 : Nat) : ℝ)) n]
  refine sum_congr rfl fun s hs => ?_
  have hlt : s < n := mem_range.mp hs
  rw [Nat.choose_symm (by omega : s ≤ n - 1),
    show n - 1 - (n - 1 - s) = s by omega,
    show n - 1 - s + 1 = n - s by omega]
  ring

/-- **Fact 2.1, Eq. `(2.4)` (`ps17_fact2_1_abs_dev`):**
For `n ≥ 0` and `0 ≤ p ≤ 1`, `E_{s ~ Bin(n, p)}[|s - p n|] ≤ √(p (1 - p) n)`. -/
theorem ps17_fact2_1_abs_dev (n : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * |((s : ℝ) - p * (n : ℝ))|) ≤
      Real.sqrt (p * (1 - p) * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · let w : Fin (n + 1) → ℝ := fun s => (n.choose s.val : ℝ) * p ^ s.val * (1 - p) ^ (n - s.val)
    let f : Fin (n + 1) → ℝ := fun s => |((s.val : ℝ) - p * (n : ℝ))|
    have hw_nn (s : Fin (n + 1)) : 0 ≤ w s :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
    have hw_sum : (∑ s : Fin (n + 1), w s) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun s => (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s))]
      exact sum_binom_terms_eq_one n p
    have hmean : (∑ s : Fin (n + 1), w s * (s.val : ℝ)) = p * (n : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun s => (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * (s : ℝ)),
        sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hpt (s : Nat) (hs : s ∈ range n) :
          (n.choose (s + 1) : ℝ) * p ^ (s + 1) * (1 - p) ^ (n - (s + 1)) * ((s + 1 : Nat) : ℝ) =
            (p * (n : ℝ)) * (((n - 1).choose s : ℝ) * p ^ s * (1 - p) ^ (n - 1 - s)) := by
        have hch : ((s + 1 : Nat) : ℝ) * (n.choose (s + 1) : ℝ) =
            (n : ℝ) * ((n - 1).choose s : ℝ) := by
          exact_mod_cast mul_choose_eq_left_choose hn_pos (Nat.succ_pos s) (by have := mem_range.mp hs; omega)
        have hsub : n - (s + 1) = n - 1 - s := by omega
        rw [hsub, pow_succ]
        linear_combination (p ^ s * (1 - p) ^ (n - 1 - s) * p) * hch
      rw [sum_congr rfl hpt, ← mul_sum]
      have hr : range n = range ((n - 1) + 1) := by congr 1; omega
      rw [hr, sum_binom_terms_eq_one (n - 1) p, mul_one]
    have hsecond : (∑ s : Fin (n + 1), w s * ((s.val : ℝ) * ((s.val : ℝ) - 1))) =
        p ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by
      rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · have hn1 : n = 1 := by omega
        subst hn1
        simp [Fin.sum_univ_two, w]
      · rw [Fin.sum_univ_eq_sum_range (fun s =>
            (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * ((s : ℝ) * ((s : ℝ) - 1))),
          show n + 1 = (n - 1) + 1 + 1 by omega, sum_range_succ', sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.cast_one, sub_self]
        have hpt (s : Nat) (hs : s ∈ range (n - 1)) :
            (n.choose (s + 1 + 1) : ℝ) * p ^ (s + 1 + 1) * (1 - p) ^ (n - (s + 1 + 1)) *
              (((s + 1 + 1 : Nat) : ℝ) * (((s + 1 + 1 : Nat) : ℝ) - 1)) =
            (p ^ 2 * ((n : ℝ) * ((n : ℝ) - 1))) *
              (((n - 2).choose s : ℝ) * p ^ s * (1 - p) ^ (n - 2 - s)) := by
          have hslt : s < n - 1 := mem_range.mp hs
          have hc1 : ((s + 2 : Nat) : ℝ) * (n.choose (s + 2) : ℝ) =
              (n : ℝ) * ((n - 1).choose (s + 1) : ℝ) := by
            exact_mod_cast mul_choose_eq_left_choose hn_pos (by omega) (by omega)
          have hc2 : (((s + 1 : Nat) : ℝ)) * ((n - 1).choose (s + 1) : ℝ) =
              ((n - 1 : Nat) : ℝ) * ((n - 2).choose s : ℝ) := by
            exact_mod_cast mul_choose_eq_left_choose (by omega) (by omega) (by omega)
          have hsub : n - (s + 2) = n - 2 - s := by omega
          have hn_cast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by zify [hn_pos]
          have hs_cast : ((s + 2 : Nat) : ℝ) - 1 = ((s + 1 : Nat) : ℝ) := by push_cast; ring
          rw [show s + 1 + 1 = s + 2 by omega, hsub, hs_cast]
          have hpow : p ^ (s + 2) = p ^ 2 * p ^ s := by ring
          rw [hpow]
          calc (n.choose (s + 2) : ℝ) * (p ^ 2 * p ^ s) * (1 - p) ^ (n - 2 - s) *
                (((s + 2 : Nat) : ℝ) * ((s + 1 : Nat) : ℝ))
              = (((s + 2 : Nat) : ℝ) * (n.choose (s + 2) : ℝ)) * ((s + 1 : Nat) : ℝ) *
                  (p ^ 2 * p ^ s * (1 - p) ^ (n - 2 - s)) := by ring
            _ = (n : ℝ) * (((s + 1 : Nat) : ℝ) * ((n - 1).choose (s + 1) : ℝ)) *
                  (p ^ 2 * p ^ s * (1 - p) ^ (n - 2 - s)) := by rw [hc1]; ring
            _ = (n : ℝ) * (((n - 1 : Nat) : ℝ) * ((n - 2).choose s : ℝ)) *
                  (p ^ 2 * p ^ s * (1 - p) ^ (n - 2 - s)) := by rw [hc2]
            _ = (p ^ 2 * ((n : ℝ) * ((n : ℝ) - 1))) *
                  (((n - 2).choose s : ℝ) * p ^ s * (1 - p) ^ (n - 2 - s)) := by
                rw [hn_cast]; ring
        rw [sum_congr rfl hpt, ← mul_sum]
        have hr : range (n - 1) = range ((n - 2) + 1) := by congr 1; omega
        rw [hr, sum_binom_terms_eq_one (n - 2) p, mul_one]
    have hvar : (∑ s : Fin (n + 1), w s * (f s) ^ 2) = p * (1 - p) * (n : ℝ) := by
      have hpt (s : Fin (n + 1)) :
          w s * (f s) ^ 2 = w s * ((s.val : ℝ) * ((s.val : ℝ) - 1)) +
            (1 - 2 * p * (n : ℝ)) * (w s * (s.val : ℝ)) + (p * (n : ℝ)) ^ 2 * w s := by
        dsimp only [f]; rw [sq_abs]; ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum]
      rw [hsecond, hmean, hw_sum]
      ring
    have hcs := sq_weighted_sum_le hw_nn (f := f)
    rw [hw_sum, one_mul, hvar] at hcs
    have hsum_nn : 0 ≤ ∑ s : Fin (n + 1), w s * f s :=
      sum_nonneg fun s _ => mul_nonneg (hw_nn s) (abs_nonneg _)
    have hle : ∑ s : Fin (n + 1), w s * f s ≤ Real.sqrt (p * (1 - p) * (n : ℝ)) := by
      have hsq' := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq hsum_nn] at hsq'
    refine hle.trans_eq' ?_
    rw [Fin.sum_univ_eq_sum_range (fun s =>
      (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * |((s : ℝ) - p * (n : ℝ))|)]

/-! ## Section 2: `L₁` Discrepancy Continuity & Partial `AND̃_n` Approximate Degree -/

/-- `L₁` statistical distance `‖μ₁ - μ₂‖₁ = ∑ x, |μ₁ x - μ₂ x|`. -/
def l1Dist {Ω : Type*} [Fintype Ω] (μ₁ μ₂ : Ω → ℝ) : ℝ :=
  ∑ x : Ω, |μ₁ x - μ₂ x|

/-- Currying equivalence between `m` `k`-party inputs and a single `k`-party input of `m`-tuples. -/
def nofMultiEquiv {k : Nat} {ι : Type} (X : ι → Fin k → Type) :
    ((i : ι) → NOFDomain k (X i)) ≃ NOFDomain k (fun j => (i : ι) → X i j) where
  toFun x j i := x i j
  invFun y i j := y j i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Partial XOR composition `⊕_{i ∈ A} F_i` over subset `A : Finset ι`. -/
def xorPartialFun {k : Nat} {ι : Type} {X : ι → Fin k → Type}
    (F : (i : ι) → NOFDomain k (X i) → Option Bool) (A : Finset ι)
    (y : NOFDomain k (fun j => (i : A) → X i.1 j)) : Option Bool :=
  if h : ∀ i : A, ((F i.1) (fun j => y j i)).isSome then
    some (xorFinset Finset.univ fun i : A => ((F i.1) (fun j => y j i)).get (h i))
  else none

/-- Product measure `⊗_{i ∈ A} μ_i` on `A`-indexed tuples. -/
def prodDist {k : Nat} {ι : Type} {X : ι → Fin k → Type}
    (μ : (i : ι) → NOFDomain k (X i) → ℝ) (A : Finset ι)
    (y : NOFDomain k (fun j => (i : A) → X i.1 j)) : ℝ :=
  ∏ i : A, μ i.1 (fun j => y j i)

private theorem sgn_xorFinset_ps17 {α : Type} (s : Finset α) (f : α → Bool) :
    ps17Sgn (xorFinset s f) = ∏ a ∈ s, ps17Sgn (f a) := by
  rw [← int_sgn_cast_eq_ps17Sgn, sgn_xorFinset, Int.cast_prod]
  exact prod_congr rfl fun a _ => int_sgn_cast_eq_ps17Sgn (f a)

/-- Multiplicativity of `ps17SgnOpt` over partial XOR `xorPartialFun`. -/
theorem ps17SgnOpt_xorPartialFun {k : Nat} {ι : Type} [DecidableEq ι]
    {X : ι → Fin k → Type} (F : (i : ι) → NOFDomain k (X i) → Option Bool)
    (A : Finset ι) (y : NOFDomain k (fun j => (i : A) → X i.1 j)) :
    ps17SgnOpt (xorPartialFun F A y) = ∏ i : A, ps17SgnOpt (F i.1 (fun j => y j i)) := by
  dsimp only [xorPartialFun]
  split_ifs with h
  · rw [ps17SgnOpt, sgn_xorFinset_ps17]
    refine prod_congr rfl fun i _ => ?_
    rcases Option.isSome_iff_exists.mp (h i) with ⟨b, hb⟩
    simp [hb, ps17SgnOpt]
  · rw [ps17SgnOpt]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    symm
    refine prod_eq_zero (mem_univ i₀) ?_
    cases hb : F i₀.1 (fun j => y j i₀) with
    | none => rfl
    | some _ => simp [hb] at hi₀


/-- `m`-fold tensor `L₁` continuity of `S`-cylinder discrepancy (`Proposition 2.7`, Eq. `(2.12)`). -/
theorem ps17_discrepancy_l1_continuity_S {k : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Fin k → Type} [∀ i j, Fintype (X i j)]
    (F : (i : ι) → NOFDomain k (X i) → Option Bool)
    (μ μtilde : (i : ι) → NOFDomain k (X i) → ℝ)
    (S : Finset (Fin k)) (D : Finset ι → ℝ)
    (hD_nn : ∀ A : Finset ι, 0 ≤ D A)
    (hD : ∀ A : Finset ι,
      HasSDiscrepancyBound (xorPartialFun F A) (prodDist μtilde A) S (D A)) :
    HasSDiscrepancyBound (xorPartialFun F Finset.univ) (prodDist μ Finset.univ) S
      (∑ A : Finset ι, D A * ∏ i ∈ Finset.univ \ A, l1Dist (μ i) (μtilde i)) := by
  intro C hC
  let DomAll := NOFDomain k (fun j => (i : (Finset.univ : Finset ι)) → X i.1 j)
  let eAll : ((i : ι) → NOFDomain k (X i)) ≃ DomAll :=
    { toFun := fun x j i => x i.1 j
      invFun := fun y i j => y j ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrew_corr :
      cylCorrReal (xorPartialFun F Finset.univ) (prodDist μ Finset.univ) C =
        ∑ A : Finset ι, ∑ x : (i : ι) → NOFDomain k (X i),
          (if cylInterEval C (eAll x) = true then (1 : ℝ) else 0) *
            ((∏ i ∈ A, μtilde i (x i) * ps17SgnOpt (F i (x i))) *
              (∏ i ∈ Finset.univ \ A, (μ i (x i) - μtilde i (x i)) * ps17SgnOpt (F i (x i)))) := by
    rw [cylCorrReal, Fintype.sum_equiv eAll.symm
      (fun y : DomAll => if cylInterEval C y = true
        then prodDist μ Finset.univ y * ps17SgnOpt (xorPartialFun F Finset.univ y) else 0)
      (fun x : (i : ι) → NOFDomain k (X i) => if cylInterEval C (eAll x) = true
        then prodDist μ Finset.univ (eAll x) * ps17SgnOpt (xorPartialFun F Finset.univ (eAll x)) else 0)
      (fun _ => rfl)]
    have hterm (x : (i : ι) → NOFDomain k (X i)) :
        (if cylInterEval C (eAll x) = true
          then prodDist μ Finset.univ (eAll x) * ps17SgnOpt (xorPartialFun F Finset.univ (eAll x))
          else 0) =
        ∑ A : Finset ι,
          (if cylInterEval C (eAll x) = true then (1 : ℝ) else 0) *
            ((∏ i ∈ A, μtilde i (x i) * ps17SgnOpt (F i (x i))) *
              (∏ i ∈ Finset.univ \ A, (μ i (x i) - μtilde i (x i)) * ps17SgnOpt (F i (x i)))) := by
      have hprod_μ : prodDist μ Finset.univ (eAll x) =
          ∑ A : Finset ι, (∏ i ∈ A, μtilde i (x i)) * (∏ i ∈ Finset.univ \ A, (μ i (x i) - μtilde i (x i))) := by
        dsimp only [prodDist]
        have hmu : (∏ i : (Finset.univ : Finset ι), μ i.1 (x i.1)) =
            ∏ i : ι, (μtilde i (x i) + (μ i (x i) - μtilde i (x i))) := by
          rw [Finset.prod_coe_sort (Finset.univ : Finset ι) (fun i => μ i (x i))]
          exact prod_congr rfl fun i _ => by ring
        rw [show (∏ i : (Finset.univ : Finset ι), μ i.1 (fun j => eAll x j i)) =
          ∏ i : (Finset.univ : Finset ι), μ i.1 (x i.1) from rfl, hmu, Finset.prod_add]
        exact sum_congr rfl fun A _ => by rw [show Finset.univ \ A = Finset.univ \ A from rfl]
      have hsgn : ps17SgnOpt (xorPartialFun F Finset.univ (eAll x)) = ∏ i : ι, ps17SgnOpt (F i (x i)) := by
        rw [ps17SgnOpt_xorPartialFun]
        exact Finset.prod_coe_sort (Finset.univ : Finset ι) (fun i => ps17SgnOpt (F i (x i)))
      rw [hprod_μ, hsgn, Finset.sum_mul]
      by_cases hc : cylInterEval C (eAll x) = true
      · simp only [hc, ↓reduceIte, one_mul]
        refine sum_congr rfl fun A _ => ?_
        have hsA : (∏ i : ι, ps17SgnOpt (F i (x i))) =
            (∏ i ∈ A, ps17SgnOpt (F i (x i))) * (∏ i ∈ Finset.univ \ A, ps17SgnOpt (F i (x i))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ A)]
          congr 1
          · exact prod_congr (by ext i; simp) fun _ _ => rfl
          · exact prod_congr (by ext i; simp) fun _ _ => rfl
        rw [hsA, prod_mul_distrib, prod_mul_distrib]; ring
      · simp [hc]
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [hrew_corr]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
  let In := (A : Type)
  let Out := ((Finset.univ \ A : Finset ι) : Type)
  let eSplit : ((i : ι) → NOFDomain k (X i)) ≃
      (NOFDomain k (fun j => (i : A) → X i.1 j)) ×
        (NOFDomain k (fun j => (i : (Finset.univ \ A : Finset ι)) → X i.1 j)) :=
    { toFun := fun x => (fun j i => x i.1 j, fun j i => x i.1 j)
      invFun := fun p i j => if hi : i ∈ A then p.1 j ⟨i, hi⟩
        else p.2 j ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      left_inv := fun x => funext fun i => funext fun j => by by_cases hi : i ∈ A <;> simp [hi]
      right_inv := fun p => Prod.ext
        (funext fun j => funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun j => funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
  let C_sub : NOFDomain k (fun j => (i : (Finset.univ \ A : Finset ι)) → X i.1 j) →
      CylPred k (fun j => (i : A) → X i.1 j) := fun yOut j wIn =>
    C j (fun r hr i => if hi : i.1 ∈ A then wIn r hr ⟨i.1, hi⟩
      else yOut r ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hA_fac : (∑ x : (i : ι) → NOFDomain k (X i),
        (if cylInterEval C (eAll x) = true then (1 : ℝ) else 0) *
          ((∏ i ∈ A, μtilde i (x i) * ps17SgnOpt (F i (x i))) *
            (∏ i ∈ Finset.univ \ A, (μ i (x i) - μtilde i (x i)) * ps17SgnOpt (F i (x i))))) =
      ∑ yOut : NOFDomain k (fun j => (i : (Finset.univ \ A : Finset ι)) → X i.1 j),
        (∏ i : (Finset.univ \ A : Finset ι),
          (μ i.1 (fun j => yOut j i) - μtilde i.1 (fun j => yOut j i)) *
            ps17SgnOpt (F i.1 (fun j => yOut j i))) *
        cylCorrReal (xorPartialFun F A) (prodDist μtilde A) (C_sub yOut) := by
    rw [Fintype.sum_equiv eSplit
      (fun x => (if cylInterEval C (eAll x) = true then (1 : ℝ) else 0) *
        ((∏ i ∈ A, μtilde i (x i) * ps17SgnOpt (F i (x i))) *
          (∏ i ∈ Finset.univ \ A, (μ i (x i) - μtilde i (x i)) * ps17SgnOpt (F i (x i)))))
      (fun p => (if cylInterEval C (eAll (eSplit.symm p)) = true then (1 : ℝ) else 0) *
        ((∏ i : A, μtilde i.1 (fun j => p.1 j i) * ps17SgnOpt (F i.1 (fun j => p.1 j i))) *
          (∏ i : (Finset.univ \ A : Finset ι),
            (μ i.1 (fun j => p.2 j i) - μtilde i.1 (fun j => p.2 j i)) *
              ps17SgnOpt (F i.1 (fun j => p.2 j i)))))
      (fun x => by
        have h1 : (∏ i ∈ A, μtilde i (x i) * ps17SgnOpt (F i (x i))) =
            ∏ i : A, μtilde i.1 (fun j => (eSplit x).1 j i) *
              ps17SgnOpt (F i.1 (fun j => (eSplit x).1 j i)) :=
          (Finset.prod_coe_sort A (fun i => μtilde i (x i) * ps17SgnOpt (F i (x i)))).symm
        have h2 : (∏ i ∈ Finset.univ \ A, (μ i (x i) - μtilde i (x i)) * ps17SgnOpt (F i (x i))) =
            ∏ i : (Finset.univ \ A : Finset ι),
              (μ i.1 (fun j => (eSplit x).2 j i) - μtilde i.1 (fun j => (eSplit x).2 j i)) *
                ps17SgnOpt (F i.1 (fun j => (eSplit x).2 j i)) :=
          (Finset.prod_coe_sort (Finset.univ \ A)
            (fun i => (μ i (x i) - μtilde i (x i)) * ps17SgnOpt (F i (x i)))).symm
        rw [eSplit.symm_apply_apply, h1, h2]),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine sum_congr rfl fun yOut _ => ?_
    rw [cylCorrReal, Finset.mul_sum]
    refine sum_congr rfl fun yIn _ => ?_
    have hcyl : cylInterEval C (eAll (eSplit.symm (yIn, yOut))) = cylInterEval (C_sub yOut) yIn := by
      apply Bool.eq_iff_iff.mpr
      simp only [cylInterEval_eq_true_iff, C_sub, nofViewOf, eAll, eSplit,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      exact Iff.rfl
    rw [hcyl, ps17SgnOpt_xorPartialFun, prodDist]
    by_cases hc : cylInterEval (C_sub yOut) yIn = true
    · simp only [hc, ↓reduceIte, one_mul, Finset.prod_mul_distrib]; ring
    · simp [hc]
  rw [hA_fac]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hC_sub (yOut : NOFDomain k (fun j => (i : (Finset.univ \ A : Finset ι)) → X i.1 j)) :
      cylHasSupport (C_sub yOut) S := fun j hj _ => hC j hj _
  have hterm_le (yOut : NOFDomain k (fun j => (i : (Finset.univ \ A : Finset ι)) → X i.1 j)) :
      |(∏ i : (Finset.univ \ A : Finset ι),
          (μ i.1 (fun j => yOut j i) - μtilde i.1 (fun j => yOut j i)) *
            ps17SgnOpt (F i.1 (fun j => yOut j i))) *
        cylCorrReal (xorPartialFun F A) (prodDist μtilde A) (C_sub yOut)| ≤
      (∏ i : (Finset.univ \ A : Finset ι), |μ i.1 (fun j => yOut j i) - μtilde i.1 (fun j => yOut j i)|) *
        D A := by
    rw [abs_mul, abs_prod]
    refine mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_)
      (hD A _ (hC_sub yOut)) (abs_nonneg _) (prod_nonneg fun _ _ => abs_nonneg _)
    rw [abs_mul]
    have hsgn : |ps17SgnOpt (F i.1 (fun j => yOut j i))| ≤ 1 := by
      cases F i.1 (fun j => yOut j i) with
      | none => norm_num [ps17SgnOpt]
      | some b => simp [ps17SgnOpt]
    exact mul_le_of_le_one_right (abs_nonneg _) hsgn
  refine (sum_le_sum fun yOut _ => hterm_le yOut).trans ?_
  rw [← Finset.sum_mul, mul_comm _ (D A)]
  refine mul_le_mul_of_nonneg_left ?_ (hD_nn A)
  let eOut : NOFDomain k (fun j => (i : (Finset.univ \ A : Finset ι)) → X i.1 j) ≃
      ((i : (Finset.univ \ A : Finset ι)) → NOFDomain k (X i.1)) :=
    (nofMultiEquiv (fun i : (Finset.univ \ A : Finset ι) => X i.1)).symm
  rw [Fintype.sum_equiv eOut
      (fun yOut => ∏ i : (Finset.univ \ A : Finset ι),
        |μ i.1 (fun j => yOut j i) - μtilde i.1 (fun j => yOut j i)|)
      (fun f => ∏ i : (Finset.univ \ A : Finset ι), |μ i.1 (f i) - μtilde i.1 (f i)|)
      (fun _ => rfl),
    ← Fintype.prod_sum (fun (i : (Finset.univ \ A : Finset ι)) (z : NOFDomain k (X i.1)) =>
      |μ i.1 z - μtilde i.1 z|)]
  exact le_of_eq (Finset.prod_coe_sort (Finset.univ \ A) fun i => l1Dist (μ i) (μtilde i))

/-- `m`-fold tensor `L₁` continuity of `ℓ`-cylinder discrepancy (`Proposition 2.7`). -/
theorem ps17_discrepancy_l1_continuity_L {k : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Fin k → Type} [∀ i j, Fintype (X i j)]
    (F : (i : ι) → NOFDomain k (X i) → Option Bool)
    (μ μtilde : (i : ι) → NOFDomain k (X i) → ℝ)
    (l : Nat) (D : Finset ι → ℝ)
    (hD_nn : ∀ A : Finset ι, 0 ≤ D A)
    (hD : ∀ A : Finset ι,
      HasLDiscrepancyBound (xorPartialFun F A) (prodDist μtilde A) l (D A)) :
    HasLDiscrepancyBound (xorPartialFun F Finset.univ) (prodDist μ Finset.univ) l
      (∑ A : Finset ι, D A * ∏ i ∈ Finset.univ \ A, l1Dist (μ i) (μtilde i)) := by
  intro C ⟨S, hSc, hS⟩
  exact ps17_discrepancy_l1_continuity_S F μ μtilde S D hD_nn
    (fun A C' hC' => hD A C' ⟨S, hSc, hC'⟩) C hS

/-- Single-instance `L₁` continuity of `ℓ`-discrepancy: `disc_ℓ(F, μ) ≤ disc_ℓ(F, μ̃) + ‖μ - μ̃‖₁`. -/
theorem ps17_discrepancy_l1_continuity_single {k : Nat} {X : Fin k → Type} [∀ j, Fintype (X j)]
    (F : NOFDomain k X → Option Bool) (μ μtilde : NOFDomain k X → ℝ) (l : Nat) (D : ℝ)
    (hD : HasLDiscrepancyBound F μtilde l D) :
    HasLDiscrepancyBound F μ l (D + l1Dist μ μtilde) := by
  intro C hC
  have hdiff : cylCorrReal F μ C = cylCorrReal F μtilde C +
      ∑ x : NOFDomain k X, if cylInterEval C x = true then (μ x - μtilde x) * ps17SgnOpt (F x) else 0 := by
    dsimp only [cylCorrReal]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add (hD C hC) ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  split_ifs
  · rw [abs_mul]
    have hsgn : |ps17SgnOpt (F x)| ≤ 1 := by
      cases F x with
      | none => norm_num [ps17SgnOpt]
      | some _ => simp [ps17SgnOpt]
    exact mul_le_of_le_one_right (abs_nonneg _) hsgn
  · simp [abs_nonneg]

/-- Hamming weight abbreviation for Boolean vectors. -/
abbrev ps17Weight {n : Nat} (x : Fin n → Bool) : Nat :=
  SherstovApproxDegreeDualCore.hammingWeight x

/-- Partial function `AND̃_n` (`AND_tilde_n`) on `{0, 1}^n`: defined iff `|x| ≥ n - 1` (Eq. `(2.4a)`). -/
def andTildeBool (n : Nat) (x : Fin n → Bool) : Option Bool :=
  if n - 1 ≤ ps17Weight x then some (decide (∀ i : Fin n, x i = true)) else none

/-- Partial real-polynomial `ε`-approximate degree predicate (`deg_ε(f) ≤ d`, Eq. `(2.5)`):
`∃ p ∈ polySubmodule n d` with `|f x - p x| ≤ ε` on `dom f` and `|p x| ≤ 1 + ε` outside `dom f`. -/
def HasPartialApproxDegLe {n : Nat} (f : (Fin n → Bool) → Option Bool) (ε : ℝ) (d : Nat) : Prop :=
  ∃ p ∈ polySubmodule n d,
    (∀ x b, f x = some b → |bool01 b - p x| ≤ ε) ∧
    (∀ x, f x = none → |p x| ≤ 1 + ε)

/-- For any `δ ≥ 1`, the zero polynomial witnesses `HasPartialApproxDegLe f δ d` for all `f` and `d`. -/
theorem hasPartialApproxDegLe_of_one_le {n : Nat} (f : (Fin n → Bool) → Option Bool)
    {δ : ℝ} (hδ : 1 ≤ δ) (d : Nat) : HasPartialApproxDegLe f δ d := by
  refine ⟨0, (polySubmodule n d).zero_mem, fun _ b _ => ?_, fun _ _ => ?_⟩
  · cases b <;> norm_num [bool01] <;> linarith
  · norm_num; linarith

/-- Monotonicity of `HasPartialApproxDegLe` in degree `d` and error `ε`. -/
theorem hasPartialApproxDegLe_mono {n : Nat} {f : (Fin n → Bool) → Option Bool}
    {ε₁ ε₂ : ℝ} {d₁ d₂ : Nat} (hε : ε₁ ≤ ε₂) (hd : d₁ ≤ d₂)
    (h : HasPartialApproxDegLe f ε₁ d₁) : HasPartialApproxDegLe f ε₂ d₂ :=
  let ⟨p, hp, h1, h2⟩ := h
  ⟨p, polySubmodule_mono hd hp, fun x b hb => (h1 x b hb).trans hε, fun x hx => (h2 x hx).trans (by linarith)⟩

/-- **Theorem 2.2 (Nisan–Szegedy / Partial `AND̃_n` Approximate Degree Lower Bound):**
For every `n ≥ 1`, `0 ≤ ε` with `2 * ε < 1`, any `d` with `HasPartialApproxDegLe (andTildeBool n) ε d`
satisfies `n * (1 - 2 * ε) ≤ 6 * d^2`. In particular, for `ε = 1 / 3`, `n ≤ 18 * d^2`. -/
theorem ps17_partial_and_univariate_deg_lb {n d : Nat} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (_hε : 2 * ε < 1) (h : HasPartialApproxDegLe (andTildeBool n) ε d) :
    (n : ℝ) * (1 - 2 * ε) ≤ 6 * (d : ℝ) ^ 2 := by
  obtain ⟨p, hp, hdom, hout⟩ := h
  obtain ⟨P, hPdeg, hPavg⟩ := single_symmetrize_exists hp
  have hP_bd_int : ∀ w : Nat, w ≤ n →
      |P.eval (w : ℝ)| ≤ 1 + ε := fun w hw => by
    have hch_pos : (0 : ℝ) < Nat.choose n w := Nat.cast_pos.mpr (Nat.choose_pos hw)
    have hcard : (Finset.univ.filter (fun z : Fin n → Bool =>
        SherstovApproxDegreeDualCore.hammingWeight z = w)).card = Nat.choose n w :=
      card_weight_subset_empty n w
    have hsum : (Nat.choose n w : ℝ) * |P.eval (w : ℝ)| ≤ (Nat.choose n w : ℝ) * (1 + ε) := by
      calc (Nat.choose n w : ℝ) * |P.eval (w : ℝ)|
          = |(Nat.choose n w : ℝ) * P.eval (w : ℝ)| := by rw [abs_mul, abs_of_pos hch_pos]
        _ = |∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
              SherstovApproxDegreeDualCore.hammingWeight z = w), p z| := by
            rw [hPavg w hw]
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
              SherstovApproxDegreeDualCore.hammingWeight z = w), |p z| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
              SherstovApproxDegreeDualCore.hammingWeight z = w), (1 + ε) := by
            refine Finset.sum_le_sum fun z _ => ?_
            cases hfx : andTildeBool n z with
            | none => exact hout z hfx
            | some b =>
                have hb := abs_le.mp (hdom z b hfx)
                cases b <;> simp only [bool01, ↓reduceIte, Bool.false_eq_true] at hb <;>
                  rw [abs_le] <;> constructor <;> linarith
        _ = (Nat.choose n w : ℝ) * (1 + ε) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hsum hch_pos
  have hP_n : |1 - P.eval (n : ℝ)| ≤ ε := by
    let z1 : Fin n → Bool := fun _ => true
    have hw : ps17Weight z1 = n := by
      dsimp only [z1, ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
      simp
    have hch : Nat.choose n n = 1 := Nat.choose_self n
    have hfilt : (Finset.univ.filter (fun z : Fin n → Bool =>
        SherstovApproxDegreeDualCore.hammingWeight z = n)) = {z1} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff, z1]
      constructor
      · intro hc i
        by_contra hfalse
        have hsub : Finset.univ.filter (fun j : Fin n => z j = true) ⊂ Finset.univ := by
          rw [Finset.ssubset_univ_iff]
          intro hu
          have hi : i ∈ Finset.univ.filter (fun j : Fin n => z j = true) := by rw [hu]; exact Finset.mem_univ i
          exact hfalse (Finset.mem_filter.mp hi).2
        have hlt := Finset.card_lt_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hlt
        dsimp only [SherstovApproxDegreeDualCore.hammingWeight] at hc
        omega
      · intro h
        dsimp only [SherstovApproxDegreeDualCore.hammingWeight]
        rw [Finset.filter_true_of_mem (fun j _ => h j), Finset.card_univ, Fintype.card_fin]
    have havg := hPavg n le_rfl
    rw [hch, Nat.cast_one, one_mul, hfilt, Finset.sum_singleton] at havg
    rw [havg]
    exact hdom z1 true (by simp [andTildeBool, hw, z1])
  have hP_pred : |P.eval ((n - 1 : Nat) : ℝ)| ≤ ε := by
    have hch_pos : (0 : ℝ) < Nat.choose n (n - 1) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le n 1))
    have hcard : (Finset.univ.filter (fun z : Fin n → Bool =>
        SherstovApproxDegreeDualCore.hammingWeight z = n - 1)).card =
        Nat.choose n (n - 1) := card_weight_subset_empty n (n - 1)
    have hsum : (Nat.choose n (n - 1) : ℝ) * |P.eval ((n - 1 : Nat) : ℝ)| ≤
        (Nat.choose n (n - 1) : ℝ) * ε := by
      calc (Nat.choose n (n - 1) : ℝ) * |P.eval ((n - 1 : Nat) : ℝ)|
          = |(Nat.choose n (n - 1) : ℝ) * P.eval ((n - 1 : Nat) : ℝ)| := by
              rw [abs_mul, abs_of_pos hch_pos]
        _ = |∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
              SherstovApproxDegreeDualCore.hammingWeight z = n - 1), p z| := by
              rw [hPavg (n - 1) (Nat.sub_le n 1)]
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
              SherstovApproxDegreeDualCore.hammingWeight z = n - 1), |p z| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
              SherstovApproxDegreeDualCore.hammingWeight z = n - 1), ε := by
              refine Finset.sum_le_sum fun z hz => ?_
              have hzw : ps17Weight z = n - 1 := (Finset.mem_filter.mp hz).2
              have hnot : ¬ ∀ i : Fin n, z i = true := by
                intro hall
                have hw : ps17Weight z = n := by
                  dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
                  rw [Finset.filter_true_of_mem (fun j _ => hall j), Finset.card_univ, Fintype.card_fin]
                omega
              have hf := hdom z false (by simp [andTildeBool, hzw, hnot])
              simpa [bool01] using hf
        _ = (Nat.choose n (n - 1) : ℝ) * ε := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hsum hch_pos
  -- Apply Markov brothers bound on `[0, n]`
  have hm_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (Nat.cast_nonneg n)) P.continuous.abs.continuousOn
  let M : ℝ := |P.eval t₀|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hP_bd : ∀ t ∈ Set.Icc (0 : ℝ) (n : ℝ), |P.eval t| ≤ M := fun t ht => ht₀_max ht
  have hmvt : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) (n : ℝ) → b ∈ Set.Icc (0 : ℝ) (n : ℝ) → a ≤ b →
      |P.eval b - P.eval a| ≤ (4 * (P.natDegree : ℝ) ^ 2 / (n : ℝ) * M) * (b - a) := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
        (fun x => (Polynomial.derivative P).eval x) hlt P.continuous.continuousOn
        (fun x _ => P.hasDerivAt x)
      have hcm : c ∈ Set.Icc (0 : ℝ) (n : ℝ) := ⟨ha.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hb.2⟩
      have hmk := markov_deriv_bound_Icc_zero (le_refl P.natDegree) hm_pos hM_nn hP_bd c hcm
      have hba : 0 < b - a := sub_pos.mpr hlt
      rw [eq_div_iff (ne_of_gt hba)] at hslope; rw [← hslope, abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right hmk (le_of_lt hba)
  let f := Nat.floor t₀
  let k₀ : Nat := if t₀ - (f : ℝ) ≤ 1 / 2 then f else f + 1
  have hf_le : f ≤ n := Nat.floor_le_of_le (by exact_mod_cast ht₀_mem.2)
  have hk₀_le : k₀ ≤ n := by
    dsimp only [k₀]; split_ifs with h
    · exact hf_le
    · by_cases hfn : f = n
      · exfalso; subst hfn; linarith [le_antisymm ht₀_mem.2 (Nat.floor_le ht₀_mem.1)]
      · omega
  have hk₀_dist : (t₀ ≤ (k₀ : ℝ) ∧ (k₀ : ℝ) - t₀ ≤ 1 / 2) ∨ ((k₀ : ℝ) ≤ t₀ ∧ t₀ - (k₀ : ℝ) ≤ 1 / 2) := by
    have hfl := Nat.floor_le ht₀_mem.1; have hflt := Nat.lt_floor_add_one t₀
    dsimp only [k₀]; split_ifs with h
    · exact Or.inr ⟨hfl, h⟩
    · exact Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hk₀_mem : (k₀ : ℝ) ∈ Set.Icc (0 : ℝ) (n : ℝ) := ⟨Nat.cast_nonneg _, by exact_mod_cast hk₀_le⟩
  have hPk₀ : |P.eval (k₀ : ℝ)| ≤ 1 + ε := hP_bd_int k₀ hk₀_le
  let q : ℝ := 4 * (P.natDegree : ℝ) ^ 2 / (n : ℝ)
  have hM_le : M ≤ 1 + ε + (q / 2) * M := by
    have hdiff : |P.eval t₀ - P.eval (k₀ : ℝ)| ≤ (q / 2) * M := by
      have hqnn : 0 ≤ q := by dsimp only [q]; positivity
      rcases hk₀_dist with ⟨hle, hd⟩ | ⟨hle, hd⟩
      · rw [abs_sub_comm]
        have hmv : |P.eval (k₀ : ℝ) - P.eval t₀| ≤ (q * M) * ((k₀ : ℝ) - t₀) := hmvt ht₀_mem hk₀_mem hle
        nlinarith [mul_nonneg hqnn hM_nn]
      · have hmv : |P.eval t₀ - P.eval (k₀ : ℝ)| ≤ (q * M) * (t₀ - (k₀ : ℝ)) := hmvt hk₀_mem ht₀_mem hle
        nlinarith [mul_nonneg hqnn hM_nn]
    have htri : M ≤ |P.eval (k₀ : ℝ)| + |P.eval t₀ - P.eval (k₀ : ℝ)| := by
      simpa [M] using abs_add_le (P.eval (k₀ : ℝ)) (P.eval t₀ - P.eval (k₀ : ℝ))
    linarith
  have hjump : 1 - 2 * ε ≤ q * M := by
    have h12 : 1 - 2 * ε ≤ |P.eval (n : ℝ) - P.eval ((n - 1 : Nat) : ℝ)| := by
      linarith [(abs_le.mp hP_n).2, (abs_le.mp hP_pred).2,
        le_abs_self (P.eval (n : ℝ) - P.eval ((n - 1 : Nat) : ℝ))]
    have hmv := hmvt ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.sub_le n 1⟩
      ⟨Nat.cast_nonneg _, le_rfl⟩ (by exact_mod_cast Nat.sub_le n 1)
    rw [show (n : ℝ) - ((n - 1 : Nat) : ℝ) = 1 by rw [Nat.cast_sub hn, Nat.cast_one]; ring, mul_one] at hmv
    exact h12.trans hmv
  have hnd : (n : ℝ) * (1 - 2 * ε) ≤ 6 * (P.natDegree : ℝ) ^ 2 := by
    by_contra hlt; push Not at hlt
    have hq_lt : q < (2 / 3) * (1 - 2 * ε) := by dsimp only [q]; rw [div_lt_iff₀ hm_pos]; linarith
    have hqnn : 0 ≤ q := by dsimp only [q]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hjump (show 0 ≤ 1 - q / 2 by linarith),
      mul_le_mul_of_nonneg_left hM_le hqnn]
  have hd : (P.natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hPdeg
  nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (P.natDegree : ℝ)),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (d : ℝ))]
where
  card_weight_subset_empty (n w : Nat) :
      (Finset.univ.filter (fun z : Fin n → Bool =>
        SherstovApproxDegreeDualCore.hammingWeight z = w)).card = Nat.choose n w := by
    let e : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun z => Finset.univ.filter fun i => z i = true
        invFun := fun A i => decide (i ∈ A)
        left_inv := fun z => funext fun i => by cases h : z i <;> simp [h]
        right_inv := fun A => by ext i; simp }
    have h1 : (Finset.univ.filter (fun z : Fin n → Bool =>
        SherstovApproxDegreeDualCore.hammingWeight z = w)).card =
        (Finset.powersetCard w (Finset.univ : Finset (Fin n))).card :=
      Finset.card_bij (fun z _ => e z)
        (fun z hz => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun A hA => ⟨e.symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [SherstovApproxDegreeDualCore.hammingWeight]
          rw [show (Finset.univ.filter fun i : Fin n => e.symm A i = true) = A by
            ext i; simp [e]]; exact (Finset.mem_powersetCard.mp hA).2⟩, e.apply_symm_apply A⟩)
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Section 3: Symmetric & Truncated-Weight `DISJ_{n,k}` Distributions (`Theorems 4.2 & 4.3`) -/

/-- Row alphabet of Hamming weight between `k - l` and `k - 1` (`{u ∈ {0, 1}^k : k - l ≤ |u| ≤ k - 1}`). -/
def sigmaGoodRows (k l : Nat) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun u : Fin k → Bool =>
    k - l ≤ ps17Weight u ∧ ps17Weight u ≤ k - 1

/-- Exact cardinality of `sigmaGoodRows k l`: `binomLe k l - 1` whenever `1 ≤ l` and `l ≤ k`. -/
theorem card_sigmaGoodRows {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (sigmaGoodRows k l).card = binomLe k l - 1 := by
  let complMap : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun u j => !u j, invFun := fun u j => !u j
      left_inv := fun u => funext fun j => Bool.not_not (u j)
      right_inv := fun u => funext fun j => Bool.not_not (u j) }
  have hwt (u : Fin k → Bool) : ps17Weight (complMap u) = k - ps17Weight u := by
    dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight, complMap]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun j => u j = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have heq : (Finset.univ.filter fun j : Fin k => complMap u j = true) =
        Finset.univ.filter fun j : Fin k => ¬ u j = true := by
      ext j; simp [complMap, Bool.not_eq_true]
    rw [heq]; omega
  have hbij : (sigmaGoodRows k l).card =
      (Finset.univ.filter fun v : Fin k → Bool => 1 ≤ ps17Weight v ∧ ps17Weight v ≤ l).card := by
    refine Finset.card_bij (fun u _ => complMap u) ?_ (fun _ _ _ _ h => complMap.injective h) ?_
    · intro u hu
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
      have hwk : ps17Weight u ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hwt]; omega
    · intro v hv
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
      have hwk : ps17Weight v ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      refine ⟨complMap.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, complMap.apply_symm_apply v⟩
      change k - l ≤ ps17Weight (complMap v) ∧ ps17Weight (complMap v) ≤ k - 1
      rw [hwt]; omega
  rw [hbij]
  have hpart : (Finset.univ.filter fun v : Fin k → Bool => 1 ≤ ps17Weight v ∧ ps17Weight v ≤ l) =
      (Finset.Icc 1 l).biUnion fun w => Finset.univ.filter fun v : Fin k → Bool => ps17Weight v = w := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨ps17Weight v, ⟨h1, h2⟩, rfl⟩, fun ⟨w, hw, heq⟩ => heq ▸ hw⟩
  have hdisj : ((Finset.Icc 1 l : Finset Nat) : Set Nat).PairwiseDisjoint
      (fun w => Finset.univ.filter fun v : Fin k → Bool => ps17Weight v = w) := by
    intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hcard_w (w : Nat) (_hw : w ≤ l) :
      (Finset.univ.filter fun v : Fin k → Bool => ps17Weight v = w).card = k.choose w := by
    let e : (Fin k → Bool) ≃ Finset (Fin k) :=
      { toFun := fun v => Finset.univ.filter fun j => v j = true
        invFun := fun A j => decide (j ∈ A)
        left_inv := fun v => funext fun j => by cases h : v j <;> simp [h]
        right_inv := fun A => by ext j; simp }
    have h1 : (Finset.univ.filter fun v : Fin k → Bool => ps17Weight v = w).card =
        (Finset.powersetCard w (Finset.univ : Finset (Fin k))).card :=
      Finset.card_bij (fun v _ => e v)
        (fun v hv => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun A hA => ⟨e.symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
          rw [show (Finset.univ.filter fun j : Fin k => e.symm A j = true) = A by ext j; simp [e]]
          exact (Finset.mem_powersetCard.mp hA).2⟩, e.apply_symm_apply A⟩)
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hpart, Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl fun w hw => hcard_w w (Finset.mem_Icc.mp hw).2]
  dsimp only [binomLe]
  have hrange : range (l + 1) = insert 0 (Finset.Icc 1 l) := by
    ext w; simp only [mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right]
  have hsum_eq : (Finset.Icc 1 l).sum k.choose = ∑ x ∈ Finset.Icc 1 l, k.choose x := rfl
  omega

/-- Zero-support `σ^0_{n,k,l}` of `n × k` Boolean matrices with all rows in `sigmaGoodRows k l`. -/
def sigmaSupp0 (n k l : Nat) : Finset (NOFDomain k (fun _ => Fin n → Bool)) :=
  Finset.univ.filter fun X => ∀ r : Fin n, (fun j => X j r) ∈ sigmaGoodRows k l

/-- One-support `σ^1_{n,k,l}` of `n × k` Boolean matrices with exactly one all-`true` row and all
remaining rows in `sigmaGoodRows k l`. -/
def sigmaSupp1 (n k l : Nat) : Finset (NOFDomain k (fun _ => Fin n → Bool)) :=
  Finset.univ.filter fun X =>
    (allOnesRows k n X).card = 1 ∧ ∀ r : Fin n, r ∉ allOnesRows k n X → (fun j => X j r) ∈ sigmaGoodRows k l

/-- Cardinality of `sigmaSupp0 n k l`. -/
theorem card_sigmaSupp0 (n k l : Nat) :
    (sigmaSupp0 n k l).card = (sigmaGoodRows k l).card ^ n := by
  let e : NOFDomain k (fun _ => Fin n → Bool) ≃ (Fin n → Fin k → Bool) :=
    { toFun := fun X r j => X j r, invFun := fun Y j r => Y r j, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hbij : (sigmaSupp0 n k l).card =
      (Fintype.piFinset fun _ : Fin n => sigmaGoodRows k l).card :=
    Finset.card_bij (fun X _ => e X)
      (fun X hX => Fintype.mem_piFinset.mpr fun r => (Finset.mem_filter.mp hX).2 r)
      (fun _ _ _ _ h => e.injective h)
      (fun Y hY => ⟨e.symm Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r =>
        Fintype.mem_piFinset.mp hY r⟩, e.apply_symm_apply Y⟩)
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `sigmaSupp1 n k l` whenever `1 ≤ l ≤ k`. -/
theorem card_sigmaSupp1 {n k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (sigmaSupp1 n k l).card = n * (sigmaGoodRows k l).card ^ (n - 1) := by
  have hk1 : 1 ≤ k := le_trans hl hlk
  have hnot : (fun _ : Fin k => true) ∉ sigmaGoodRows k l := by
    intro hmem
    have hle := (Finset.mem_filter.mp hmem).2.2
    have hwk : ps17Weight (fun _ : Fin k => true) = k := by
      simp [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
    omega
  let F (r₀ : Fin n) : Finset (NOFDomain k (fun _ => Fin n → Bool)) :=
    Finset.univ.filter fun X => allOnesRows k n X = {r₀} ∧
      ∀ r : Fin n, r ≠ r₀ → (fun j => X j r) ∈ sigmaGoodRows k l
  have hbi : sigmaSupp1 n k l = Finset.univ.biUnion F := by
    ext X
    simp only [sigmaSupp1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.card_eq_one, F]
    constructor
    · rintro ⟨⟨r₀, hr₀⟩, hrest⟩
      exact ⟨r₀, hr₀, fun r hne => hrest r (by rw [hr₀, Finset.mem_singleton]; exact hne)⟩
    · rintro ⟨r₀, hr₀, hrest⟩
      exact ⟨⟨r₀, hr₀⟩, fun r hr => hrest r (by rw [hr₀, Finset.mem_singleton] at hr; exact hr)⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) F := fun r₁ _ r₂ _ hne =>
    Finset.disjoint_left.mpr fun X h1 h2 =>
      hne (Finset.singleton_injective ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
  have hF_card (r₀ : Fin n) : (F r₀).card = (sigmaGoodRows k l).card ^ (n - 1) := by
    let Other := { r : Fin n // r ≠ r₀ }
    have hcard_other : Fintype.card Other = n - 1 := by
      have h1 : Fintype.card Other = ({r₀}ᶜ : Finset (Fin n)).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun r => ⟨r.1, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr r.2)⟩
            invFun := fun r => ⟨r.1, Finset.mem_singleton.not.mp (Finset.mem_compl.mp r.2)⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [h1, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    have hbij : (F r₀).card =
        (Fintype.piFinset fun _ : Other => sigmaGoodRows k l).card :=
      Finset.card_bij (fun X _ r j => X j r.1)
        (fun X hX => Fintype.mem_piFinset.mpr fun r => (Finset.mem_filter.mp hX).2.2 r.1 r.2)
        (fun X₁ hX₁ X₂ hX₂ h => by
          funext j r
          by_cases hr : r = r₀
          · have h1 : r ∈ allOnesRows k n X₁ :=
              (Finset.mem_filter.mp hX₁).2.1 ▸ (hr ▸ Finset.mem_singleton_self r₀)
            have h2 : r ∈ allOnesRows k n X₂ :=
              (Finset.mem_filter.mp hX₂).2.1 ▸ (hr ▸ Finset.mem_singleton_self r₀)
            exact ((Finset.mem_filter.mp h1).2 j).trans ((Finset.mem_filter.mp h2).2 j).symm
          · exact congrFun (congrFun h ⟨r, hr⟩) j)
        (fun g hg => by
          refine ⟨fun j r => if hr : r = r₀ then true else g ⟨r, hr⟩ j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
              fun r hr => by simpa [hr] using Fintype.mem_piFinset.mp hg ⟨r, hr⟩⟩,
            funext fun ⟨r, hr⟩ => funext fun j => by simp [hr]⟩
          ext r; simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hr : r = r₀
          · subst hr; simp
          · simp only [hr, ↓reduceDIte, iff_false]
            intro hall
            have hmem := Fintype.mem_piFinset.mp hg ⟨r, hr⟩
            rw [show g ⟨r, hr⟩ = (fun _ => true) from funext hall] at hmem
            exact hnot hmem)
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_other]
  rw [hbi, Finset.card_biUnion hdisj]
  simp_rw [hF_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Uniform distribution `σ^0_{n,k,l}` on `sigmaSupp0 n k l`. -/
noncomputable def sigmaDist0 (n k l : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  if X ∈ sigmaSupp0 n k l then ((sigmaSupp0 n k l).card : ℝ)⁻¹ else 0

/-- Uniform distribution `σ^1_{n,k,l}` on `sigmaSupp1 n k l`. -/
noncomputable def sigmaDist1 (n k l : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  if X ∈ sigmaSupp1 n k l then ((sigmaSupp1 n k l).card : ℝ)⁻¹ else 0

/-- Mixed distribution `σ_{n,k,l} = (1 / 2) σ^0_{n,k,l} + (1 / 2) σ^1_{n,k,l}` (Eq. `(4.1)` / `(4.7)`). -/
noncomputable def sigmaDist (n k l : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  (1 / 2 : ℝ) * sigmaDist0 n k l X + (1 / 2 : ℝ) * sigmaDist1 n k l X


/-- Canonical `(1, ..., 1, 0)` row vector of length `k`. -/
def u0Row (k : Nat) : Fin k → Bool :=
  fun j => decide (j.val + 1 < k)

/-- Membership of `(1, ..., 1, 0)` in `sigmaGoodRows k l` for `1 ≤ l ≤ k`. -/
theorem u0Row_mem_sigmaGoodRows {k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    u0Row k ∈ sigmaGoodRows k l := by
  simp only [sigmaGoodRows, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : Finset.univ.filter (fun j : Fin k => u0Row k j = true) =
      Finset.univ.filter (fun j : Fin k => j.val + 1 < k) := by
    ext j; simp [u0Row]
  have hc : (Finset.univ.filter fun j : Fin k => j.val + 1 < k).card = k - 1 := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun j => j.val + 1 < k)
    have hlast : Finset.univ.filter (fun j : Fin k => ¬ j.val + 1 < k) = {⟨k - 1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have hj := j.isLt; omega
    rw [hlast, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]; rw [hlt, hc]; omega

/-- Set of rows of `X` equal to `u0Row k`. -/
def hitRows (n k : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) : Finset (Fin n) :=
  Finset.univ.filter fun r => (fun j => X j r) = u0Row k

private noncomputable def sigmaCond0 (n k : Nat) (S : Finset (Fin n))
    (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  let F := (sigmaSupp0 n k k).filter fun Y => hitRows n k Y = S
  if X ∈ F then (F.card : ℝ)⁻¹ else 0

private noncomputable def sigmaCond1 (n k : Nat) (S : Finset (Fin n))
    (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  let F := (sigmaSupp1 n k k).filter fun Y => hitRows n k Y = S
  if X ∈ F then (F.card : ℝ)⁻¹ else 0

private theorem card_sigmaGoodRows_sdiff_u0 {k : Nat} (hk : 1 ≤ k) :
    (sigmaGoodRows k k \ {u0Row k}).card = 2 ^ k - 2 := by
  have hmem : u0Row k ∈ sigmaGoodRows k k := u0Row_mem_sigmaGoodRows hk le_rfl
  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem,
    card_sigmaGoodRows hk le_rfl, binomLe_eq_two_pow_of_le le_rfl]
  omega

private theorem card_sigmaCond0 {n k : Nat} (hk : 1 ≤ k) (S : Finset (Fin n)) :
    ((sigmaSupp0 n k k).filter fun Y => hitRows n k Y = S).card =
      (2 ^ k - 2) ^ (n - S.card) := by
  let Rest := sigmaGoodRows k k \ {u0Row k}
  have hRest : Rest.card = 2 ^ k - 2 := card_sigmaGoodRows_sdiff_u0 hk
  let Other := { r : Fin n // r ∉ S }
  have hOther : Fintype.card Other = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hbij : ((sigmaSupp0 n k k).filter fun Y => hitRows n k Y = S).card =
      (Fintype.piFinset fun _ : Other => Rest).card :=
    Finset.card_bij (fun Y _ r j => Y j r.1)
      (fun Y hY => Fintype.mem_piFinset.mpr fun r => by
        obtain ⟨hY0, hYS⟩ := Finset.mem_filter.mp hY
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hY0).2 r.1, ?_⟩
        rw [Finset.mem_singleton]
        intro heq
        have hhit : r.1 ∈ hitRows n k Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [hYS] at hhit; exact r.2 hhit)
      (fun Y₁ hY₁ Y₂ hY₂ h => by
        funext j r
        by_cases hr : r ∈ S
        · have h1 : r ∈ hitRows n k Y₁ := by rw [(Finset.mem_filter.mp hY₁).2]; exact hr
          have h2 : r ∈ hitRows n k Y₂ := by rw [(Finset.mem_filter.mp hY₂).2]; exact hr
          exact congrFun ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) j
        · exact congrFun (congrFun h ⟨r, hr⟩) j)
      (fun g hg => by
        refine ⟨fun j r => if hr : r ∈ S then u0Row k j else g ⟨r, hr⟩ j,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, ?_⟩,
          funext fun ⟨r, hr⟩ => funext fun j => by simp [hr]⟩
        · by_cases hr : r ∈ S
          · simpa [hr] using u0Row_mem_sigmaGoodRows hk le_rfl
          · simpa [hr] using (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hg ⟨r, hr⟩)).1
        · ext r; simp only [hitRows, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hr : r ∈ S
          · simp [hr]
          · simp only [hr, ↓reduceDIte, iff_false]
            exact fun heq => (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hg ⟨r, hr⟩)).2
              (Finset.mem_singleton.mpr heq))
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hOther, hRest]

private theorem card_sigmaCond1 {n k : Nat} (hk : 1 ≤ k) (S : Finset (Fin n)) :
    ((sigmaSupp1 n k k).filter fun Y => hitRows n k Y = S).card =
      (n - S.card) * (2 ^ k - 2) ^ (n - 1 - S.card) := by
  let Rest := sigmaGoodRows k k \ {u0Row k}
  have hRest : Rest.card = 2 ^ k - 2 := card_sigmaGoodRows_sdiff_u0 hk
  have h1_not : (fun _ : Fin k => true) ∉ sigmaGoodRows k k := by
    intro hmem
    have hle := (Finset.mem_filter.mp hmem).2.2
    have hwk : ps17Weight (fun _ : Fin k => true) = k := by
      simp [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
    omega
  have h1_ne_u0 : (fun _ : Fin k => true) ≠ u0Row k := fun h => by
    have h1 := congrFun h ⟨k - 1, by omega⟩
    simp [u0Row] at h1; omega
  let F1 (r₀ : Fin n) := (sigmaSupp1 n k k).filter fun Y => hitRows n k Y = S ∧ allOnesRows k n Y = {r₀}
  have hbi : ((sigmaSupp1 n k k).filter fun Y => hitRows n k Y = S) =
      (Sᶜ : Finset (Fin n)).biUnion F1 := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_compl, F1]
    constructor
    · rintro ⟨hY1, hYS⟩
      obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hY1).2.1
      have hr0_not : r₀ ∉ S := by
        intro hrs
        have hhit : r₀ ∈ hitRows n k Y := by rw [hYS]; exact hrs
        have hall : r₀ ∈ allOnesRows k n Y := by rw [hr₀]; exact Finset.mem_singleton_self r₀
        exact h1_ne_u0 ((funext (Finset.mem_filter.mp hall).2).symm.trans (Finset.mem_filter.mp hhit).2)
      exact ⟨r₀, hr0_not, hY1, hYS, hr₀⟩
    · rintro ⟨_, _, hY1, hYS, _⟩
      exact ⟨hY1, hYS⟩
  have hdisj : ((Sᶜ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint F1 := fun r₁ _ r₂ _ hne =>
    Finset.disjoint_left.mpr fun Y h1 h2 =>
      hne (Finset.singleton_injective ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
  have hF_card (r₀ : Fin n) (hr₀ : r₀ ∈ Sᶜ) :
      (F1 r₀).card = (2 ^ k - 2) ^ (n - 1 - S.card) := by
    have hr₀S : r₀ ∉ S := Finset.mem_compl.mp hr₀
    let Rem := { r : Fin n // r ∉ insert r₀ S }
    have hRem : Fintype.card Rem = n - 1 - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_insert_of_notMem hr₀S,
        Fintype.card_fin]; omega
    have hbij : (F1 r₀).card = (Fintype.piFinset fun _ : Rem => Rest).card :=
      Finset.card_bij (fun Y _ r j => Y j r.1)
        (fun Y hY => Fintype.mem_piFinset.mpr fun r => by
          obtain ⟨hY1, hYS, hYa⟩ := Finset.mem_filter.mp hY
          have hne0 : r.1 ≠ r₀ := fun h => r.2 (by rw [h]; exact Finset.mem_insert_self _ _)
          have hnS : r.1 ∉ S := fun h => r.2 (Finset.mem_insert_of_mem h)
          have hnotA : r.1 ∉ allOnesRows k n Y := by rw [hYa, Finset.mem_singleton]; exact hne0
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hY1).2.2 r.1 hnotA, ?_⟩
          rw [Finset.mem_singleton]
          intro heq
          have hhit : r.1 ∈ hitRows n k Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          rw [hYS] at hhit; exact hnS hhit)
        (fun Y₁ hY₁ Y₂ hY₂ h => by
          funext j r
          by_cases hr : r = r₀
          · have h1 : r ∈ allOnesRows k n Y₁ := by
              rw [(Finset.mem_filter.mp hY₁).2.2, hr]; exact Finset.mem_singleton_self _
            have h2 : r ∈ allOnesRows k n Y₂ := by
              rw [(Finset.mem_filter.mp hY₂).2.2, hr]; exact Finset.mem_singleton_self _
            exact ((Finset.mem_filter.mp h1).2 j).trans ((Finset.mem_filter.mp h2).2 j).symm
          · by_cases hrS : r ∈ S
            · have h1 : r ∈ hitRows n k Y₁ := by rw [(Finset.mem_filter.mp hY₁).2.1]; exact hrS
              have h2 : r ∈ hitRows n k Y₂ := by rw [(Finset.mem_filter.mp hY₂).2.1]; exact hrS
              exact congrFun ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) j
            · have hnot : r ∉ insert r₀ S := fun hm => by
                rcases Finset.mem_insert.mp hm with h' | h' <;> contradiction
              exact congrFun (congrFun h ⟨r, hnot⟩) j)
        (fun g hg => by
          refine ⟨fun j r => if hr : r = r₀ then true else if hrS : r ∈ S then u0Row k j
            else g ⟨r, fun hm => by rcases Finset.mem_insert.mp hm with h | h <;> contradiction⟩ j,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun r hrA => ?_⟩, ?_, ?_⟩,
            funext fun ⟨r, hr⟩ => funext fun j => by
              have hne : r ≠ r₀ := fun h => hr (by rw [h]; exact Finset.mem_insert_self _ _)
              have hnS : r ∉ S := fun h => hr (Finset.mem_insert_of_mem h)
              simp [hne, hnS]⟩
          · have hall : allOnesRows k n (fun j r => if hr : r = r₀ then true else if hrS : r ∈ S then u0Row k j
                else g ⟨r, fun hm => by rcases Finset.mem_insert.mp hm with h | h <;> contradiction⟩ j) = {r₀} := by
              ext r; simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              by_cases hr : r = r₀
              · subst hr; simp
              · by_cases hrS : r ∈ S
                · simp only [hr, ↓reduceDIte, hrS, iff_false]; exact fun h => h1_ne_u0 (funext h).symm
                · simp only [hr, ↓reduceDIte, hrS, iff_false]; intro h
                  have hmem := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hg ⟨r, fun hm => by
                    rcases Finset.mem_insert.mp hm with h' | h' <;> contradiction⟩)).1
                  rw [show g ⟨r, _⟩ = fun _ => true from funext h] at hmem; exact h1_not hmem
            rw [hall, Finset.card_singleton]
          · by_cases hr : r = r₀
            · exfalso; apply hrA; simp [allOnesRows, hr]
            · by_cases hrS : r ∈ S
              · simpa [hr, hrS] using u0Row_mem_sigmaGoodRows hk le_rfl
              · simpa [hr, hrS] using (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hg ⟨r, fun hm => by
                  rcases Finset.mem_insert.mp hm with h | h <;> contradiction⟩)).1
          · ext r; simp only [hitRows, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hr : r = r₀
            · subst hr; simp only [↓reduceDIte, hr₀S, iff_false, funext_iff, not_forall, Bool.true_eq]
              exact ⟨⟨k - 1, by omega⟩, by simp [u0Row]; omega⟩
            · by_cases hrS : r ∈ S
              · simp [hr, hrS]
              · simp only [hr, ↓reduceDIte, hrS, iff_false]
                exact fun heq => (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hg ⟨r, fun hm => by
                  rcases Finset.mem_insert.mp hm with h | h <;> contradiction⟩)).2 (Finset.mem_singleton.mpr heq)
          · ext r; simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hr : r = r₀
            · subst hr; simp
            · by_cases hrS : r ∈ S
              · simp only [hr, ↓reduceDIte, hrS, iff_false]; exact fun h => h1_ne_u0 (funext h).symm
              · simp only [hr, ↓reduceDIte, hrS, iff_false]; intro h
                have hmem := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hg ⟨r, fun hm => by
                  rcases Finset.mem_insert.mp hm with h' | h' <;> contradiction⟩)).1
                rw [show g ⟨r, _⟩ = fun _ => true from funext h] at hmem; exact h1_not hmem)
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hRem, hRest]
  rw [hbi, Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl hF_card, Finset.sum_const, Finset.card_compl, Fintype.card_fin, smul_eq_mul]

-- Approximating distribution `σ̃_{n,k}` (Eq. `(4.4)`).
private noncomputable def sigmaTilde (n k : Nat)
    (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  let p : ℝ := ((2 ^ k - 1 : Nat) : ℝ)⁻¹
  (1 / 2 : ℝ) * ∑ s ∈ range n, binomProb (n - 1) p s *
    ((n.choose (s + 1) : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X +
     (n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X)


/-- `disjPS17 k n X = false` iff `allOnesRows k n X` is nonempty. -/
theorem disjPS17_eq_false_iff (k n : Nat) (X : NOFDomain k (fun _ => Fin n → Bool)) :
    disjPS17 k n X = false ↔ (allOnesRows k n X).Nonempty := by
  have h := disjPS17_eq_true_iff k n X
  constructor
  · intro hf
    exact Finset.nonempty_iff_ne_empty.mpr fun he => by
      have ht := h.mpr he
      rw [hf] at ht; cases ht
  · intro hne
    by_contra ht
    have htr := Bool.eq_true_of_not_eq_false ht
    exact (Finset.nonempty_iff_ne_empty.mp hne) (h.mp htr)

/-- No row in `sigmaGoodRows k l` is all-`true` for `k ≥ 1`. -/
theorem sigmaGoodRows_not_allOnes {k l : Nat} (hk : 1 ≤ k) (u : Fin k → Bool)
    (hu : u ∈ sigmaGoodRows k l) : ¬ ∀ j : Fin k, u j = true := by
  intro hall
  have hle := (Finset.mem_filter.mp hu).2.2
  have hwt : ps17Weight u = k := by
    dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]
    rw [Finset.filter_true_of_mem (fun j _ => hall j), Finset.card_univ, Fintype.card_fin]
  omega

/-- On `sigmaSupp0 n k l`, `disjPS17` is `true` and `udisjPS17` is `some true`. -/
theorem disj_sigmaSupp0 {n k l : Nat} (hk : 1 ≤ k) {X : NOFDomain k (fun _ => Fin n → Bool)}
    (hX : X ∈ sigmaSupp0 n k l) : disjPS17 k n X = true ∧ udisjPS17 k n X = some true := by
  have hemp : allOnesRows k n X = ∅ := by
    ext r
    simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact sigmaGoodRows_not_allOnes hk _ ((Finset.mem_filter.mp hX).2 r)
  have hdisj := (disjPS17_eq_true_iff k n X).mpr hemp
  refine ⟨hdisj, ?_⟩
  simp [udisjPS17, hemp, hdisj]

/-- On `sigmaSupp1 n k l`, `disjPS17` is `false` and `udisjPS17` is `some false`. -/
theorem disj_sigmaSupp1 {n k l : Nat} {X : NOFDomain k (fun _ => Fin n → Bool)}
    (hX : X ∈ sigmaSupp1 n k l) : disjPS17 k n X = false ∧ udisjPS17 k n X = some false := by
  have hc : (allOnesRows k n X).card = 1 := (Finset.mem_filter.mp hX).2.1
  have hne : (allOnesRows k n X).Nonempty := Finset.card_pos.mp (by omega)
  have hdisj := (disjPS17_eq_false_iff k n X).mpr hne
  refine ⟨hdisj, ?_⟩
  simp [udisjPS17, hc, hdisj]

/-- Disjointness of `sigmaSupp0 n k l` and `sigmaSupp1 n k l` for `k ≥ 1`. -/
theorem sigmaSupp0_disj_sigmaSupp1 {n k l : Nat} (hk : 1 ≤ k) :
    Disjoint (sigmaSupp0 n k l) (sigmaSupp1 n k l) := by
  refine Finset.disjoint_left.mpr fun X h0 h1 => ?_
  have ht0 := (disj_sigmaSupp0 hk h0).1
  have hf1 := (disj_sigmaSupp1 h1).1
  rw [ht0] at hf1; cases hf1

/-- `sigmaDist0 n k l` sums to `1` for `1 ≤ l ≤ k`. -/
theorem sum_sigmaDist0 {n k l : Nat} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (∑ X : NOFDomain k (fun _ => Fin n → Bool), sigmaDist0 n k l X) = 1 := by
  have hpos : 0 < (sigmaSupp0 n k l).card := by
    rw [card_sigmaSupp0]
    exact Nat.pow_pos (Finset.card_pos.mpr ⟨u0Row k, u0Row_mem_sigmaGoodRows hl hlk⟩)
  have hne : ((sigmaSupp0 n k l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  dsimp only [sigmaDist0]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]

/-- `sigmaDist1 n k l` sums to `1` for `n ≥ 1` and `1 ≤ l ≤ k`. -/
theorem sum_sigmaDist1 {n k l : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hlk : l ≤ k) :
    (∑ X : NOFDomain k (fun _ => Fin n → Bool), sigmaDist1 n k l X) = 1 := by
  have hpos : 0 < (sigmaSupp1 n k l).card := by
    rw [card_sigmaSupp1 hl hlk]
    exact Nat.mul_pos hn (Nat.pow_pos (Finset.card_pos.mpr ⟨u0Row k, u0Row_mem_sigmaGoodRows hl hlk⟩))
  have hne : ((sigmaSupp1 n k l).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  dsimp only [sigmaDist1]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]

/-- `sigmaDist n k l` is a probability distribution supported on `dom (udisjPS17 k n)` for `n ≥ 1`, `1 ≤ l ≤ k`. -/
theorem isProbDist_sigmaDist {n k l : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hlk : l ≤ k) :
    IsProbDistOn (fun X => (udisjPS17 k n X).isSome) (sigmaDist n k l) := by
  refine ⟨fun X => by dsimp only [sigmaDist, sigmaDist0, sigmaDist1]; split_ifs <;> positivity, ?_, ?_⟩
  · dsimp only [sigmaDist]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_sigmaDist0 hl hlk, sum_sigmaDist1 hn hl hlk]
    ring
  · intro X hX
    have h0 : X ∉ sigmaSupp0 n k l := fun h => by
      have hs := (disj_sigmaSupp0 (le_trans hl hlk) h).2
      simp [hs] at hX
    have h1 : X ∉ sigmaSupp1 n k l := fun h => by
      have hs := (disj_sigmaSupp1 h).2
      simp [hs] at hX
    simp [sigmaDist, sigmaDist0, sigmaDist1, h0, h1]

/-- `sigmaDist n k l` is balanced (`E[ps17SgnOpt (some (disjPS17 k n X))] = 0`). -/
theorem sigmaDist0_balanced_sum {n k l : Nat} (hn : 1 ≤ n) (hl : 1 ≤ l) (hlk : l ≤ k) :
    (∑ X : NOFDomain k (fun _ => Fin n → Bool),
      sigmaDist n k l X * ps17SgnOpt (some (disjPS17 k n X))) = 0 := by
  have hk : 1 ≤ k := le_trans hl hlk
  have hterm (X : NOFDomain k (fun _ => Fin n → Bool)) :
      sigmaDist n k l X * ps17SgnOpt (some (disjPS17 k n X)) =
        -(1 / 2 : ℝ) * sigmaDist0 n k l X + (1 / 2 : ℝ) * sigmaDist1 n k l X := by
    by_cases h0 : X ∈ sigmaSupp0 n k l
    · have hnot1 : X ∉ sigmaSupp1 n k l := Finset.disjoint_left.mp (sigmaSupp0_disj_sigmaSupp1 hk) h0
      have hd := (disj_sigmaSupp0 hk h0).1
      simp [sigmaDist, sigmaDist1, hnot1, hd, ps17SgnOpt, ps17Sgn]
    · by_cases h1 : X ∈ sigmaSupp1 n k l
      · have hd := (disj_sigmaSupp1 h1).1
        simp [sigmaDist, sigmaDist0, h0, hd, ps17SgnOpt, ps17Sgn]
      · simp [sigmaDist, sigmaDist0, sigmaDist1, h0, h1]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sigmaDist0 hl hlk, sum_sigmaDist1 hn hl hlk]
  ring

private theorem sigma_k_eq_one_cyl_corr_zero {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ι → Nat}
    (hn : ∀ i, 1 ≤ n i) (l : Nat) (hl : 1 ≤ l) (hl1 : l ≤ 1)
    (C : CylPred 1 (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool)) :
    cylCorrReal
      (xorPartialFun (fun i (X : NOFDomain 1 (fun _ => Fin (n i) → Bool)) => some (disjPS17 1 (n i) X))
        Finset.univ)
      (prodDist (fun i => sigmaDist (n i) 1 l) Finset.univ) C = 0 := by
  let x0 : NOFDomain 1 (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) := fun _ _ _ => false
  have hconst (x : NOFDomain 1 (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool)) :
      cylInterEval C x = cylInterEval C x0 := by
    apply Bool.eq_iff_iff.mpr
    simp only [cylInterEval_eq_true_iff]
    refine forall_congr' fun j => iff_of_eq (congrArg (fun b => b = true) (congrArg (C j) ?_))
    funext r hr
    exfalso; exact hr (Fin.eq_of_val_eq (by omega))
  dsimp only [cylCorrReal]
  simp_rw [hconst]
  by_cases hc : cylInterEval C x0 = true
  · simp only [hc, ↓reduceIte]
    have hsplit : (∑ x : NOFDomain 1 (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool),
        prodDist (fun i => sigmaDist (n i) 1 l) Finset.univ x *
          ps17SgnOpt (xorPartialFun
            (fun i X => some (disjPS17 1 (n i) X)) Finset.univ x)) =
        ∏ i : ι, ∑ y : NOFDomain 1 (fun _ => Fin (n i) → Bool),
          sigmaDist (n i) 1 l y * ps17SgnOpt (some (disjPS17 1 (n i) y)) := by
      let eDom : ((i : ι) → NOFDomain 1 (fun _ => Fin (n i) → Bool)) ≃
          NOFDomain 1 (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) :=
        { toFun := fun f j i => f i.1 j
          invFun := fun x i j => x j ⟨i, Finset.mem_univ i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      trans ∑ f : (i : ι) → NOFDomain 1 (fun _ => Fin (n i) → Bool),
          ∏ i : ι, sigmaDist (n i) 1 l (f i) * ps17SgnOpt (some (disjPS17 1 (n i) (f i)))
      · rw [← Fintype.sum_equiv eDom
            (fun f : ((i : ι) → NOFDomain 1 (fun _ => Fin (n i) → Bool)) =>
              ∏ i : ι, sigmaDist (n i) 1 l (f i) * ps17SgnOpt (some (disjPS17 1 (n i) (f i))))
            (fun x => prodDist (fun i => sigmaDist (n i) 1 l) Finset.univ x *
              ps17SgnOpt (xorPartialFun (fun i X => some (disjPS17 1 (n i) X)) Finset.univ x))
            (fun f => by
              dsimp only [eDom, Equiv.coe_fn_mk]
              rw [ps17SgnOpt_xorPartialFun, prodDist,
                Finset.prod_coe_sort (Finset.univ : Finset ι) (fun i => sigmaDist (n i) 1 l (f i)),
                Finset.prod_coe_sort (Finset.univ : Finset ι) (fun i => ps17SgnOpt (some (disjPS17 1 (n i) (f i)))),
                ← Finset.prod_mul_distrib] )]
      · exact (Fintype.prod_sum
          (fun i y => sigmaDist (n i) 1 l y * ps17SgnOpt (some (disjPS17 1 (n i) y)))).symm
    rw [hsplit]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (sigmaDist0_balanced_sum (hn i₀) hl hl1)
  · simp [hc]

private theorem binomProb_succ_diff {n s : Nat} (hn : 1 ≤ n) (hsn : s < n) {p : ℝ} (hp : 0 < p) :
    binomProb n p (s + 1) - binomProb (n - 1) p s =
      (p * (n : ℝ))⁻¹ * (binomProb n p (s + 1) * ((p * (n : ℝ)) - ((s + 1 : Nat) : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hch : ((s + 1 : Nat) : ℝ) * (n.choose (s + 1) : ℝ) =
      (n : ℝ) * ((n - 1).choose s : ℝ) := by
    exact_mod_cast mul_choose_eq_left_choose hn (Nat.succ_pos s) (by omega)
  have hsub : n - (s + 1) = n - 1 - s := by omega
  have h1 : (p * (n : ℝ)) * binomProb (n - 1) p s = ((s + 1 : Nat) : ℝ) * binomProb n p (s + 1) := by
    dsimp only [binomProb]; rw [hsub, pow_succ']
    linear_combination (p ^ s * (1 - p) ^ (n - 1 - s) * p) * hch.symm
  have hpn : p * (n : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hp) (ne_of_gt hn_pos)
  field_simp [hpn]; linarith [h1]

private theorem sigmaDist_cond_pair {n k : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (X : NOFDomain k (fun _ => Fin n → Bool)) :
    let p : ℝ := ((2 ^ k - 1 : Nat) : ℝ)⁻¹
    sigmaDist1 n k k X = ∑ s ∈ range n, binomProb (n - 1) p s *
      ((n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X) ∧
    sigmaDist0 n k k X = ∑ s ∈ range (n + 1), binomProb n p s *
      ((n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond0 n k S X) := by
  intro p
  have hk1 : 1 ≤ k := by omega
  have h4_le : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
  have h1p : 1 - p = ((2 ^ k - 2 : Nat) : ℝ) * p := by
    dsimp only [p]
    have hne : ((2 ^ k - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ k - 1 ≠ 0)
    have hc : ((2 ^ k - 2 : Nat) : ℝ) + 1 = ((2 ^ k - 1 : Nat) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ k - 2 + 1 = 2 ^ k - 1)
    field_simp [hne]; linarith
  constructor
  · by_cases hX : X ∈ sigmaSupp1 n k k
    · obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hX).2.1]; omega)
      have h1_ne_u0 : (fun _ : Fin k => true) ≠ u0Row k := fun h => by
        have h1 := congrFun h ⟨k - 1, by omega⟩; simp [u0Row] at h1; omega
      have hr0_not : r₀ ∉ hitRows n k X := fun hmem =>
        h1_ne_u0 ((funext (Finset.mem_filter.mp hr₀).2).symm.trans (Finset.mem_filter.mp hmem).2)
      let s₀ := (hitRows n k X).card
      have hs₀_lt : s₀ < n := by
        have hsub : hitRows n k X ⊂ Finset.univ := by
          rw [Finset.ssubset_univ_iff]; intro hu; exact hr0_not (by rw [hu]; exact Finset.mem_univ r₀)
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      have hinner (s : Nat) :
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X) =
            if s = s₀ then (((n - s₀) * (2 ^ k - 2) ^ (n - 1 - s₀) : Nat) : ℝ)⁻¹ else 0 := by
        by_cases hss : s = s₀
        · subst hss; rw [ite_t rfl]
          have hzero : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s₀,
              S ≠ hitRows n k X → sigmaCond1 n k S X = 0 := fun S _ hne => by
            dsimp only [sigmaCond1]; simp [hX, hne.symm]
          rw [Finset.sum_eq_single (hitRows n k X) (fun S hS hne => hzero S hS hne) (fun hnot => by
            exfalso; exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩))]
          dsimp only [sigmaCond1]
          split_ifs with hmem
          · rw [card_sigmaCond1 hk1]
          · exfalso; exact hmem (Finset.mem_filter.mpr ⟨hX, rfl⟩)
        · rw [ite_f hss]
          refine Finset.sum_eq_zero fun S hS => ?_
          dsimp only [sigmaCond1]
          rw [ite_f (fun hmem => hss (by
            change s = (hitRows n k X).card
            rw [(Finset.mem_filter.mp hmem).2, (Finset.mem_powersetCard.mp hS).2]))]
      simp_rw [hinner]
      rw [Finset.sum_eq_single s₀ (fun s _ hne => by simp [hne]) (fun hnot => by
        exfalso; exact hnot (Finset.mem_range.mpr hs₀_lt)), ite_t rfl]
      dsimp only [sigmaDist1]
      rw [ite_t hX, card_sigmaSupp1 hk1 le_rfl, card_sigmaGoodRows hk1 le_rfl,
        binomLe_eq_two_pow_of_le le_rfl]
      dsimp only [binomProb]
      rw [h1p, mul_pow, mul_assoc (((n - 1).choose s₀ : ℝ))]
      have hpow_eq : p ^ s₀ * (((2 ^ k - 2 : Nat) : ℝ) ^ (n - 1 - s₀) * p ^ (n - 1 - s₀)) =
          ((2 ^ k - 2 : Nat) : ℝ) ^ (n - 1 - s₀) * p ^ (n - 1) := by
        rw [mul_left_comm, ← pow_add, show s₀ + (n - 1 - s₀) = n - 1 by omega]
      rw [hpow_eq]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hns_ne : ((n - s₀ : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hch_ne : (n.choose s₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      have hpow2_ne : (((2 ^ k - 2 : Nat) : ℝ) ^ (n - 1 - s₀)) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      have hch_eq : (n : ℝ) * ((n - 1).choose s₀ : ℝ) = ((n - s₀ : Nat) : ℝ) * (n.choose s₀ : ℝ) := by
        exact_mod_cast mul_choose_eq_sub_mul_choose hn hs₀_lt
      push_cast
      rw [show p ^ (n - 1) = (((2 ^ k - 1 : Nat) : ℝ) ^ (n - 1))⁻¹ by dsimp only [p]; rw [inv_pow]]
      have hp1_ne : (((2 ^ k - 1 : Nat) : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hn_ne, hns_ne, hch_ne, hpow2_ne, hp1_ne]; nlinarith [hch_eq]
    · simp only [sigmaDist1, ite_f hX]; symm
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
      exact Finset.sum_eq_zero fun S _ => by
        dsimp only [sigmaCond1]; rw [ite_f (fun h => hX (Finset.mem_filter.mp h).1)]
  · by_cases hX : X ∈ sigmaSupp0 n k k
    · let s₀ := (hitRows n k X).card
      have hs₀_le : s₀ ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hinner (s : Nat) :
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond0 n k S X) =
            if s = s₀ then (((2 ^ k - 2) ^ (n - s₀) : Nat) : ℝ)⁻¹ else 0 := by
        by_cases hss : s = s₀
        · subst hss; rw [ite_t rfl]
          have hzero : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s₀,
              S ≠ hitRows n k X → sigmaCond0 n k S X = 0 := fun S _ hne => by
            dsimp only [sigmaCond0]; simp [hX, hne.symm]
          rw [Finset.sum_eq_single (hitRows n k X) (fun S hS hne => hzero S hS hne) (fun hnot => by
            exfalso; exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩))]
          dsimp only [sigmaCond0]
          split_ifs with hmem
          · rw [card_sigmaCond0 hk1]
          · exfalso; exact hmem (Finset.mem_filter.mpr ⟨hX, rfl⟩)
        · rw [ite_f hss]
          refine Finset.sum_eq_zero fun S hS => ?_
          dsimp only [sigmaCond0]
          rw [ite_f (fun hmem => hss (by
            change s = (hitRows n k X).card
            rw [(Finset.mem_filter.mp hmem).2, (Finset.mem_powersetCard.mp hS).2]))]
      simp_rw [hinner]
      rw [Finset.sum_eq_single s₀ (fun s _ hne => by simp [hne]) (fun hnot => by
        exfalso; exact hnot (Finset.mem_range.mpr (by omega))), ite_t rfl]
      dsimp only [sigmaDist0]
      rw [ite_t hX, card_sigmaSupp0, card_sigmaGoodRows hk1 le_rfl,
        binomLe_eq_two_pow_of_le le_rfl]
      dsimp only [binomProb]
      rw [h1p, mul_pow, mul_assoc ((n.choose s₀ : ℝ))]
      have hpow_eq : p ^ s₀ * (((2 ^ k - 2 : Nat) : ℝ) ^ (n - s₀) * p ^ (n - s₀)) =
          ((2 ^ k - 2 : Nat) : ℝ) ^ (n - s₀) * p ^ n := by
        rw [mul_left_comm, ← pow_add, show s₀ + (n - s₀) = n by omega]
      rw [hpow_eq]
      have hch_ne : (n.choose s₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hs₀_le))
      have hpow2_ne : (((2 ^ k - 2 : Nat) : ℝ) ^ (n - s₀)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      push_cast
      rw [show p ^ n = (((2 ^ k - 1 : Nat) : ℝ) ^ n)⁻¹ by dsimp only [p]; rw [inv_pow]]
      have hp1_ne : (((2 ^ k - 1 : Nat) : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hch_ne, hpow2_ne, hp1_ne]
    · simp only [sigmaDist0, ite_f hX]; symm
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
      exact Finset.sum_eq_zero fun S _ => by
        dsimp only [sigmaCond0]; rw [ite_f (fun h => hX (Finset.mem_filter.mp h).1)]

/-- Binomial step-shift `L₁` bound via Fact 2.1 deviation moment. -/
theorem binom_l1_succ_le {n : Nat} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / 2 : ℝ) * (binomProb n p 0 + ∑ s ∈ range n, |binomProb n p (s + 1) - binomProb (n - 1) p s|) ≤
      Real.sqrt (1 - p) / (2 * Real.sqrt (p * (n : ℝ))) := by
  have hpn_pos : 0 < p * (n : ℝ) := mul_pos hp0 (by exact_mod_cast hn)
  have hcollapse : (binomProb n p 0 + ∑ s ∈ range n, |binomProb n p (s + 1) - binomProb (n - 1) p s|) =
      (p * (n : ℝ))⁻¹ * ∑ s ∈ range (n + 1), binomProb n p s * |((s : ℝ) - p * (n : ℝ))| := by
    have h0 : binomProb n p 0 = (p * (n : ℝ))⁻¹ * (binomProb n p 0 * |((0 : Nat) : ℝ) - p * (n : ℝ)|) := by
      rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hpn_pos]
      field_simp [ne_of_gt hpn_pos]
    have hs_eq (s : Nat) (hs : s ∈ range n) :
        |binomProb n p (s + 1) - binomProb (n - 1) p s| =
          (p * (n : ℝ))⁻¹ * (binomProb n p (s + 1) * |((s + 1 : Nat) : ℝ) - p * (n : ℝ)|) := by
      rw [binomProb_succ_diff hn (Finset.mem_range.mp hs) hp0, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hpn_pos), abs_of_nonneg (by dsimp only [binomProb]; positivity),
        abs_sub_comm]
    rw [h0, Finset.sum_congr rfl hs_eq, ← Finset.mul_sum, Finset.sum_range_succ' _ n]
    ring
  rw [hcollapse]
  have hdev := ps17_fact2_1_abs_dev n (le_of_lt hp0) (le_of_lt hp1)
  have h_eq_sum : (∑ s ∈ range (n + 1), binomProb n p s * |((s : ℝ) - p * (n : ℝ))|) =
      ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * |((s : ℝ) - p * (n : ℝ))| :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [h_eq_sum]
  have hbd : (1 / 2 : ℝ) * ((p * (n : ℝ))⁻¹ *
        ∑ s ∈ range (n + 1), (n.choose s : ℝ) * p ^ s * (1 - p) ^ (n - s) * |((s : ℝ) - p * (n : ℝ))|) ≤
      (1 / 2 : ℝ) * ((p * (n : ℝ))⁻¹ * Real.sqrt (p * (1 - p) * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdev (by positivity)) (by norm_num)
  refine hbd.trans_eq ?_
  rw [show p * (1 - p) * (n : ℝ) = (1 - p) * (p * (n : ℝ)) by ring,
    Real.sqrt_mul (by linarith)]
  have hsq : Real.sqrt (p * (n : ℝ)) ^ 2 = p * (n : ℝ) :=
    Real.sq_sqrt (le_of_lt hpn_pos)
  have hsn : Real.sqrt (p * (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpn_pos)
  field_simp [ne_of_gt hpn_pos, hsn]
  rw [hsq]
  ring

private theorem l1Dist_sigmaDist_sigmaTilde {n k : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    l1Dist (sigmaDist n k k) (sigmaTilde n k) ≤
      Real.sqrt ((2 ^ k - 2 : Nat) : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
  let p : ℝ := ((2 ^ k - 1 : Nat) : ℝ)⁻¹
  have hk1 : 1 ≤ k := by omega
  have h4_le : 4 ≤ 2 ^ k := by have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
  have hp_pos : (0 : ℝ) < p := inv_pos.mpr (by exact_mod_cast (by omega : 0 < 2 ^ k - 1))
  have hp_lt : p < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < 2 ^ k - 1))
  have h1p : 1 - p = ((2 ^ k - 2 : Nat) : ℝ) * p := by
    dsimp only [p]
    have hne : ((2 ^ k - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ k - 1 ≠ 0)
    have hc : ((2 ^ k - 2 : Nat) : ℝ) + 1 = ((2 ^ k - 1 : Nat) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ k - 2 + 1 = 2 ^ k - 1)
    field_simp [hne]; linarith
  have hdiff_pt (X : NOFDomain k (fun _ => Fin n → Bool)) :
      |sigmaDist n k k X - sigmaTilde n k X| =
        (1 / 2 : ℝ) * (binomProb n p 0 * sigmaCond0 n k ∅ X +
          ∑ s ∈ range n, |binomProb n p (s + 1) - binomProb (n - 1) p s| *
            ((n.choose (s + 1) : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
              sigmaCond0 n k S X)) := by
    have ⟨h1, h0⟩ := sigmaDist_cond_pair hn hk X
    have hsub : sigmaDist n k k X - sigmaTilde n k X =
        (1 / 2 : ℝ) * (binomProb n p 0 * sigmaCond0 n k ∅ X +
          ∑ s ∈ range n, (binomProb n p (s + 1) - binomProb (n - 1) p s) *
            ((n.choose (s + 1) : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
              sigmaCond0 n k S X)) := by
      dsimp only [sigmaDist, sigmaTilde]
      rw [h1, h0, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, inv_one, one_mul,
        Finset.powersetCard_zero, Finset.sum_singleton]
      have hd1 : ∑ s ∈ range n, binomProb (n - 1) p s *
          ((n.choose (s + 1) : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X +
           (n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X) =
          (∑ s ∈ range n, binomProb (n - 1) p s *
            ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X)) +
          ∑ s ∈ range n, binomProb (n - 1) p s *
            ((n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hd1]
      have hsub_s (s : Nat) (_hs : s ∈ range n) :
          binomProb n p (s + 1) * ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X) -
            binomProb (n - 1) p s * ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X) =
          (binomProb n p (s + 1) - binomProb (n - 1) p s) *
            ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X) := by ring
      have hsub_full : (1 / 2 : ℝ) * (∑ x ∈ range n, binomProb n p (x + 1) * ((n.choose (x + 1) : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (x + 1), sigmaCond0 n k S X) +
          binomProb n p 0 * sigmaCond0 n k ∅ X) +
          (1 / 2 : ℝ) * ∑ s ∈ range n, binomProb (n - 1) p s *
            ((n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X) -
          (1 / 2 : ℝ) * ((∑ s ∈ range n, binomProb (n - 1) p s * ((n.choose (s + 1) : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X)) +
            ∑ s ∈ range n, binomProb (n - 1) p s * ((n.choose s : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X)) =
          (1 / 2 : ℝ) * (binomProb n p 0 * sigmaCond0 n k ∅ X +
            ∑ s ∈ range n, (binomProb n p (s + 1) - binomProb (n - 1) p s) *
              ((n.choose (s + 1) : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
                sigmaCond0 n k S X)) := by
        have hdiff_sum : (∑ s ∈ range n, binomProb n p (s + 1) * ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X)) -
            (∑ s ∈ range n, binomProb (n - 1) p s * ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X)) =
            ∑ s ∈ range n, (binomProb n p (s + 1) - binomProb (n - 1) p s) * ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl hsub_s
        linarith
      exact hsub_full
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    by_cases hX : X ∈ sigmaSupp0 n k k
    · by_cases hemp : hitRows n k X = ∅
      · have hzero : ∀ s ∈ range n,
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X = 0 :=
          fun s _ => Finset.sum_eq_zero fun S hS => by
            have hc : S.card = s + 1 := (Finset.mem_powersetCard.mp hS).2
            dsimp only [sigmaCond0]
            rw [ite_f (fun hm => by rw [← (Finset.mem_filter.mp hm).2, hemp, Finset.card_empty] at hc; omega)]
        have hz1 : (∑ s ∈ range n, (binomProb n p (s + 1) - binomProb (n - 1) p s) *
            ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X)) = 0 :=
          Finset.sum_eq_zero fun s hs => by rw [hzero s hs, mul_zero, mul_zero]
        have hz2 : (∑ s ∈ range n, |binomProb n p (s + 1) - binomProb (n - 1) p s| *
            ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X)) = 0 :=
          Finset.sum_eq_zero fun s hs => by rw [hzero s hs, mul_zero, mul_zero]
        rw [hz1, hz2, add_zero]
        have hnn : 0 ≤ binomProb n p 0 * sigmaCond0 n k ∅ X := by
          dsimp only [binomProb, sigmaCond0]; split_ifs <;> positivity
        exact abs_of_nonneg hnn
      · have hs_pos : 1 ≤ (hitRows n k X).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
        have hs_le : (hitRows n k X).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        let s₀ := (hitRows n k X).card - 1
        have hs₀_lt : s₀ < n := by omega
        have h0_zero : sigmaCond0 n k ∅ X = 0 := by
          dsimp only [sigmaCond0]
          split_ifs with hm
          · exfalso; exact hemp (Finset.mem_filter.mp hm).2
          · rfl
        simp_rw [h0_zero, mul_zero, zero_add]
        have hterm (s : Nat) :
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X) =
              if s = s₀ then (((2 ^ k - 2) ^ (n - (s₀ + 1)) : Nat) : ℝ)⁻¹ else 0 := by
          by_cases hss : s = s₀
          · subst hss; rw [ite_t rfl]
            have hz : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s₀ + 1),
                S ≠ hitRows n k X → sigmaCond0 n k S X = 0 := fun S _ hne => by
              dsimp only [sigmaCond0]; simp [hX, hne.symm]
            rw [Finset.sum_eq_single (hitRows n k X) (fun S hS hne => hz S hS hne) (fun hn => by
              exfalso; exact hn (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩))]
            dsimp only [sigmaCond0]
            split_ifs with hm
            · rw [card_sigmaCond0 hk1, show (hitRows n k X).card = s₀ + 1 by omega]
            · exfalso; exact hm (Finset.mem_filter.mpr ⟨hX, rfl⟩)
          · rw [ite_f hss]
            exact Finset.sum_eq_zero fun S hS => by
              dsimp only [sigmaCond0]
              rw [ite_f (fun hm => hss (by
                have hc := (Finset.mem_powersetCard.mp hS).2
                rw [← (Finset.mem_filter.mp hm).2] at hc; omega))]
        have hsing1 : ∀ s ∈ range n,
            (binomProb n p (s + 1) - binomProb (n - 1) p s) * ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X) =
            if s = s₀ then (binomProb n p (s₀ + 1) - binomProb (n - 1) p s₀) * ((n.choose (s₀ + 1) : ℝ)⁻¹ *
              (((2 ^ k - 2) ^ (n - (s₀ + 1)) : Nat) : ℝ)⁻¹) else 0 := fun s _ => by
          rw [hterm s]; split_ifs with h
          · subst h; rfl
          · ring
        have hsing2 : ∀ s ∈ range n,
            |binomProb n p (s + 1) - binomProb (n - 1) p s| * ((n.choose (s + 1) : ℝ)⁻¹ *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k S X) =
            if s = s₀ then |binomProb n p (s₀ + 1) - binomProb (n - 1) p s₀| * ((n.choose (s₀ + 1) : ℝ)⁻¹ *
              (((2 ^ k - 2) ^ (n - (s₀ + 1)) : Nat) : ℝ)⁻¹) else 0 := fun s _ => by
          rw [hterm s]; split_ifs with h
          · subst h; rfl
          · ring
        rw [Finset.sum_congr rfl hsing1, Finset.sum_congr rfl hsing2,
          Finset.sum_ite_eq' (range n) s₀, ite_t (Finset.mem_range.mpr hs₀_lt),
          Finset.sum_ite_eq' (range n) s₀, ite_t (Finset.mem_range.mpr hs₀_lt),
          abs_mul, abs_of_nonneg (by positivity :
            0 ≤ ((n.choose (s₀ + 1) : ℝ)⁻¹ * (((2 ^ k - 2) ^ (n - (s₀ + 1)) : Nat) : ℝ)⁻¹))]
    · have hc0 (S : Finset (Fin n)) : sigmaCond0 n k S X = 0 := by
        dsimp only [sigmaCond0]; rw [ite_f (fun hm => hX (Finset.mem_filter.mp hm).1)]
      simp [hc0]
  have hsum_cond0 (S : Finset (Fin n)) : (∑ X : NOFDomain k (fun _ => Fin n → Bool), sigmaCond0 n k S X) = 1 := by
    have hpos : 0 < ((sigmaSupp0 n k k).filter fun Y => hitRows n k Y = S).card := by
      rw [card_sigmaCond0 hk1]; exact Nat.pow_pos (by omega)
    dsimp only [sigmaCond0]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))]
  have hl1_eq : l1Dist (sigmaDist n k k) (sigmaTilde n k) =
      (1 / 2 : ℝ) * (binomProb n p 0 + ∑ s ∈ range n, |binomProb n p (s + 1) - binomProb (n - 1) p s|) := by
    rw [l1Dist, Finset.sum_congr rfl (fun X _ => hdiff_pt X), ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_cond0 ∅, mul_one, Finset.sum_comm]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hslt : s < n := Finset.mem_range.mp hs
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun S _ => hsum_cond0 S,
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega : s + 1 ≤ n))))]
    ring
  rw [hl1_eq]
  refine (binom_l1_succ_le hn hp_pos hp_lt).trans_eq ?_
  rw [h1p, Real.sqrt_mul (by positivity), Real.sqrt_mul (le_of_lt hp_pos)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hp_pos)]

private noncomputable def mixPair (n k : Nat) (S : Finset (Fin n))
    (X : NOFDomain k (fun _ => Fin n → Bool)) : ℝ :=
  (1 / 2 : ℝ) * (((((n - S.card : Nat) : ℝ)⁻¹ *
    ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X) +
    sigmaCond1 n k S X))

private theorem sigmaTilde_eq_mixPair_sum {n k : Nat} (hn : 1 ≤ n)
    (X : NOFDomain k (fun _ => Fin n → Bool)) :
    let p : ℝ := ((2 ^ k - 1 : Nat) : ℝ)⁻¹
    sigmaTilde n k X = ∑ s ∈ range n, binomProb (n - 1) p s *
      ((n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, mixPair n k S X) := by
  intro p
  dsimp only [sigmaTilde]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hslt : s < n := Finset.mem_range.mp hs
  have hdouble : ((s + 1 : Nat) : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k T X =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X := by
    have hsigma : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X) =
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), ∑ r₀ ∈ T, sigmaCond0 n k T X := by
      let P1 := (S : Finset (Fin n)) × { r₀ : Fin n // r₀ ∉ S }
      let g : Finset (Fin n) → Fin n → ℝ := fun S r₀ => sigmaCond0 n k (insert r₀ S) X
      have h1 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X) =
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
            ∑ _r₀ ∈ T, sigmaCond0 n k T X := by
        symm
        trans ∑ x ∈ ((Finset.univ : Finset (Fin n)).powersetCard (s + 1)).sigma fun T => T,
            sigmaCond0 n k x.1 X
        · exact Finset.sum_sigma' ((Finset.univ : Finset (Fin n)).powersetCard (s + 1))
            (fun T => T) (fun T _ => sigmaCond0 n k T X)
        · have hbij : (∑ x ∈ ((Finset.univ : Finset (Fin n)).powersetCard (s + 1)).sigma fun T => T,
                sigmaCond0 n k x.1 X) =
              ∑ y ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).sigma
                (fun S => Finset.univ.filter fun r : Fin n => r ∉ S), sigmaCond0 n k (insert y.2 y.1) X := by
            refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩)
              (fun x hx => by
                obtain ⟨hT, hr⟩ := Finset.mem_sigma.mp hx
                have hTc := (Finset.mem_powersetCard.mp hT).2
                exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                  rw [Finset.card_erase_of_mem hr, hTc]; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩⟩)
              (fun x₁ hx₁ x₂ hx₂ h => by
                obtain ⟨_, hr₁⟩ := Finset.mem_sigma.mp hx₁
                obtain ⟨_, hr₂⟩ := Finset.mem_sigma.mp hx₂
                have h2 : x₁.2 = x₂.2 := congrArg Sigma.snd h
                have h1f : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := congrArg Sigma.fst h
                have h1 : x₁.1 = x₂.1 := by
                  rw [← Finset.insert_erase hr₁, ← Finset.insert_erase hr₂, h1f, h2]
                exact Sigma.ext h1 (heq_of_eq h2))
              (fun y hy => by
                obtain ⟨hS, hr⟩ := Finset.mem_sigma.mp hy
                have hSc := (Finset.mem_powersetCard.mp hS).2
                have hnr : y.2 ∉ y.1 := (Finset.mem_filter.mp hr).2
                refine ⟨⟨insert y.2 y.1, y.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hnr, hSc]⟩,
                  Finset.mem_insert_self _ _⟩, ?_⟩
                ext1 <;> simp [Finset.erase_insert hnr])
              (fun x hx => by
                obtain ⟨_, hr⟩ := Finset.mem_sigma.mp hx
                simp [Finset.insert_erase hr])
          exact hbij.trans (Finset.sum_sigma' ((Finset.univ : Finset (Fin n)).powersetCard s)
            (fun S => Finset.univ.filter fun r : Fin n => r ∉ S)
            (fun S r => sigmaCond0 n k (insert r S) X)).symm
      exact h1
    rw [hsigma]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  have hch_eq : ((n - s : Nat) : ℝ) * (n.choose s : ℝ) = ((s + 1 : Nat) : ℝ) * (n.choose (s + 1) : ℝ) := by
    exact_mod_cast (mul_choose_eq_sub_mul_choose hn hslt).symm.trans
      (mul_choose_eq_left_choose hn (Nat.succ_pos s) (by omega)).symm
  have hs1_ne : ((s + 1 : Nat) : ℝ) ≠ 0 := by positivity
  have hns_ne : ((n - s : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch1_ne : (n.choose (s + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hch_ne : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have h0_eq : (n.choose (s + 1) : ℝ)⁻¹ *
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k T X =
      (n.choose s : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ((n - S.card : Nat) : ℝ)⁻¹ *
          ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X := by
    have hpull : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ((n - S.card : Nat) : ℝ)⁻¹ *
            ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X) =
        ((n - s : Nat) : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hpull, ← hdouble]
    field_simp [hs1_ne, hns_ne, hch1_ne, hch_ne]
    linear_combination (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), sigmaCond0 n k T X) * hch_eq
  rw [h0_eq]
  have hmix_sum : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, mixPair n k S X =
      (1 / 2 : ℝ) * ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ((n - S.card : Nat) : ℝ)⁻¹ *
            ∑ r₀ ∈ Finset.univ.filter (fun r : Fin n => r ∉ S), sigmaCond0 n k (insert r₀ S) X) +
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, sigmaCond1 n k S X) := by
    dsimp only [mixPair]; simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hmix_sum]; ring

private theorem mixPair_disc_le {k' : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → Nat} (S : (i : ι) → Finset (Fin (n i))) (hSn : ∀ i, (S i).card < n i)
    (C : CylPred (k' + 2) (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool)) :
    |cylCorrReal
        (xorPartialFun (fun i (X : NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) =>
          some (disjPS17 (k' + 2) (n i) X)) Finset.univ)
        (prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ) C| ≤
      ∏ i : ι, ((2 ^ (k' + 1) - 1 : Nat) : ℝ) / Real.sqrt ((n i - (S i).card : Nat) : ℝ) := by
  classical
  let α : ι → Type := fun i => { r : Fin (n i) // r ∉ S i }
  have hα_card (i : ι) : Fintype.card (α i) = n i - (S i).card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hα : ∀ i, 0 < Fintype.card (α i) := fun i => by
    rw [hα_card]; exact Nat.sub_pos_of_lt (hSn i)
  let lift (i : ι) (x : BlockMat k' (α i)) : NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool) :=
    fun j r => if hr : r ∈ S i then u0Row (k' + 2) j else x j ⟨r, hr⟩
  have hlift_inj (i : ι) : Function.Injective (lift i) := fun x₁ x₂ h =>
    funext fun j => funext fun ⟨r, hr⟩ => by
      have := congrFun (congrFun h j) r
      simpa [lift, hr] using this
  have hRest_iff (c : Fin (k' + 2) → Bool) :
      c ∈ sigmaGoodRows (k' + 2) (k' + 2) \ {u0Row (k' + 2)} ↔
        ¬ ∀ p : Fin (k' + 1), c p.castSucc = true := by
    constructor
    · intro hc hall
      have hmem := Finset.mem_sdiff.mp hc
      have hc_not1 := sigmaGoodRows_not_allOnes (by omega) c hmem.1
      have hlast : c (Fin.last (k' + 1)) = false := by
        by_contra ht
        exact hc_not1 fun p => Fin.lastCases (Bool.eq_true_of_not_eq_false ht) hall p
      have heq : c = u0Row (k' + 2) := funext fun p => Fin.lastCases
        (by simp [u0Row, hlast])
        (fun q => by
          simp only [u0Row, Fin.val_castSucc]
          rw [hall q, decide_eq_true (by have := q.isLt; omega)]) p
      exact hmem.2 (Finset.mem_singleton.mpr heq)
    · intro hnot
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by omega, ?_⟩, ?_⟩
      · obtain ⟨p₀, hp₀⟩ := not_forall.mp hnot
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (k' + 2)))) (p := fun j => c j = true)
        rw [Finset.card_univ, Fintype.card_fin] at hcomp
        have hpos : 0 < (Finset.univ.filter fun j => ¬ c j = true).card :=
          Finset.card_pos.mpr ⟨p₀.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
        dsimp only [ps17Weight, SherstovApproxDegreeDualCore.hammingWeight]; omega
      · rw [Finset.mem_singleton]; intro heq
        apply hnot; intro p; rw [heq]; simp only [u0Row, Fin.val_castSucc]
        exact decide_eq_true (by have := p.isLt; omega)
  have hmix_zero (i : ι) (Y : NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool))
      (hnot : ¬ ∃ x ∈ muSupp k' (α i), lift i x = Y) : mixPair (n i) (k' + 2) (S i) Y = 0 := by
    have h0 : ∀ r₀ ∈ Finset.univ.filter (fun r : Fin (n i) => r ∉ S i),
        sigmaCond0 (n i) (k' + 2) (insert r₀ (S i)) Y = 0 := by
      intro r₀ hr₀
      have hr₀S : r₀ ∉ S i := (Finset.mem_filter.mp hr₀).2
      dsimp only [sigmaCond0]; split_ifs with hY
      · exfalso; apply hnot
        obtain ⟨hY0, hYhit⟩ := Finset.mem_filter.mp hY
        let x : BlockMat k' (α i) := fun j e => Y j e.1
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_eq_one.mpr ⟨⟨r₀, hr₀S⟩, ?_⟩⟩, ?_⟩
        · ext ⟨e, heS⟩
          simp only [prefixInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [Subtype.ext_iff]
          constructor
          · intro hall
            have he_not_rest : (fun j => Y j e) ∉ sigmaGoodRows (k' + 2) (k' + 2) \ {u0Row (k' + 2)} :=
              fun hmem => (hRest_iff _).mp hmem hall
            have he_good := (Finset.mem_filter.mp hY0).2 e
            have he_u0 : (fun j => Y j e) = u0Row (k' + 2) := by
              by_contra hne
              exact he_not_rest (Finset.mem_sdiff.mpr ⟨he_good, Finset.mem_singleton.not.mpr hne⟩)
            have he_hit : e ∈ insert r₀ (S i) := by
              rw [← hYhit]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_u0⟩
            exact (Finset.mem_insert.mp he_hit).resolve_right heS
          · intro heq
            have hre : e = r₀ := heq
            have hr_hit : r₀ ∈ hitRows (n i) (k' + 2) Y := by rw [hYhit]; exact Finset.mem_insert_self _ _
            have hru0 := (Finset.mem_filter.mp hr_hit).2
            intro p; dsimp only [x]
            rw [hre, congrFun hru0 p.castSucc]
            simp only [u0Row, Fin.val_castSucc]
            exact decide_eq_true (by have := p.isLt; omega)
        · funext j r; by_cases hr : r ∈ S i
          · have hrhit : r ∈ hitRows (n i) (k' + 2) Y := by rw [hYhit]; exact Finset.mem_insert_of_mem hr
            simpa [lift, hr] using congrFun (Finset.mem_filter.mp hrhit).2.symm j
          · simp [lift, hr, x]
      · rfl
    have h1 : sigmaCond1 (n i) (k' + 2) (S i) Y = 0 := by
      dsimp only [sigmaCond1]; split_ifs with hY
      · exfalso; apply hnot
        obtain ⟨hY1, hYhit⟩ := Finset.mem_filter.mp hY
        obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hY1).2.1
        have hr₀_all : r₀ ∈ allOnesRows (k' + 2) (n i) Y := hr₀ ▸ Finset.mem_singleton_self r₀
        have hr₀S : r₀ ∉ S i := fun hrs => by
          have hrh : r₀ ∈ hitRows (n i) (k' + 2) Y := by rw [hYhit]; exact hrs
          have h1u : (fun _ : Fin (k' + 2) => true) = u0Row (k' + 2) :=
            (funext (Finset.mem_filter.mp hr₀_all).2).symm.trans (Finset.mem_filter.mp hrh).2
          have := congrFun h1u ⟨k' + 1, by omega⟩; simp [u0Row] at this
        let x : BlockMat k' (α i) := fun j e => Y j e.1
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_eq_one.mpr ⟨⟨r₀, hr₀S⟩, ?_⟩⟩, ?_⟩
        · ext ⟨e, heS⟩
          simp only [prefixInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [Subtype.ext_iff]
          constructor
          · intro hall
            by_contra hne
            have hnotA : e ∉ allOnesRows (k' + 2) (n i) Y := by rw [hr₀, Finset.mem_singleton]; exact hne
            have he_good := (Finset.mem_filter.mp hY1).2.2 e hnotA
            have hnotU0 : (fun j => Y j e) ≠ u0Row (k' + 2) := fun hu0 =>
              heS (hYhit ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩)
            exact (hRest_iff _).mp (Finset.mem_sdiff.mpr ⟨he_good, Finset.mem_singleton.not.mpr hnotU0⟩) hall
          · intro heq
            have hre : e = r₀ := heq
            intro p; dsimp only [x]; rw [hre]; exact (Finset.mem_filter.mp hr₀_all).2 p.castSucc
        · funext j r; by_cases hr : r ∈ S i
          · have hrhit : r ∈ hitRows (n i) (k' + 2) Y := by rw [hYhit]; exact hr
            simpa [lift, hr] using congrFun (Finset.mem_filter.mp hrhit).2.symm j
          · simp [lift, hr, x]
      · rfl
    have hs0 : ∑ r₀ ∈ Finset.univ.filter (fun r : Fin (n i) => r ∉ S i),
        sigmaCond0 (n i) (k' + 2) (insert r₀ (S i)) Y = 0 := Finset.sum_eq_zero h0
    simp [mixPair, hs0, h1]
  have hmix_eq (i : ι) (x : BlockMat k' (α i)) (hx : x ∈ muSupp k' (α i)) :
      mixPair (n i) (k' + 2) (S i) (lift i x) = muProb k' (α i) x := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2
    have hhit_lift : hitRows (n i) (k' + 2) (lift i x) =
        if x (Fin.last (k' + 1)) v = false then insert v.1 (S i) else S i := by
      ext r; simp only [hitRows, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrS : r ∈ S i
      · split_ifs <;> simp [lift, hrS]
      · have hpre_r : (∀ p : Fin (k' + 1), x p.castSucc ⟨r, hrS⟩ = true) ↔ r = v.1 := by
          have hmem : (⟨r, hrS⟩ : α i) ∈ prefixInter x ↔ ⟨r, hrS⟩ = v := by rw [hv, Finset.mem_singleton]
          rw [Subtype.ext_iff] at hmem
          simpa [prefixInter] using hmem
        by_cases hlast : x (Fin.last (k' + 1)) v = false
        · simp only [hlast, ↓reduceIte, Finset.mem_insert, hrS, or_false]
          constructor
          · intro heq
            have hall : ∀ p : Fin (k' + 1), x p.castSucc ⟨r, hrS⟩ = true := fun p => by
              have hp := congrFun heq p.castSucc
              simp only [lift, hrS, ↓reduceDIte, u0Row, Fin.val_castSucc] at hp
              exact hp.trans (decide_eq_true (by have := p.isLt; omega))
            exact hpre_r.mp hall
          · intro hrv; subst hrv; funext j; refine Fin.lastCases ?_ ?_ j
            · simp [lift, hrS, u0Row, hlast]
            · intro q; simp only [lift, hrS, ↓reduceDIte, Fin.val_castSucc, u0Row]
              rw [decide_eq_true (by have := q.isLt; omega)]
              have hvp : v ∈ prefixInter x := by rw [hv]; exact Finset.mem_singleton_self v
              exact (Finset.mem_filter.mp hvp).2 q
        · rw [ite_f hlast]; simp only [hrS, iff_false]
          intro heq
          have hall : ∀ p : Fin (k' + 1), x p.castSucc ⟨r, hrS⟩ = true := fun p => by
            have hp := congrFun heq p.castSucc
            simp only [lift, hrS, ↓reduceDIte, u0Row, Fin.val_castSucc] at hp
            exact hp.trans (decide_eq_true (by have := p.isLt; omega))
          have hrv := hpre_r.mp hall
          have hl := congrFun heq (Fin.last (k' + 1))
          simp only [lift, hrS, ↓reduceDIte, u0Row, Fin.val_last] at hl
          have hvt : x (Fin.last (k' + 1)) v = true := Bool.eq_true_of_not_eq_false hlast
          have hxt : x (Fin.last (k' + 1)) ⟨r, hrS⟩ = true := by
            simpa [show (⟨r, hrS⟩ : α i) = v from Subtype.ext hrv] using hvt
          rw [hxt] at hl; simp at hl
    have hall_lift : allOnesRows (k' + 2) (n i) (lift i x) =
        if x (Fin.last (k' + 1)) v = false then ∅ else {v.1} := by
      ext r; simp only [allOnesRows, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrS : r ∈ S i
      · have hu0 : ¬ ∀ j : Fin (k' + 2), lift i x j r = true := fun h => by
          have := h (Fin.last (k' + 1)); simp [lift, hrS, u0Row] at this
        split_ifs
        · simp [hu0]
        · rw [Finset.mem_singleton]
          refine ⟨fun h => False.elim (hu0 h), fun h => False.elim (v.2 (h ▸ hrS))⟩
      · have hpre_r : (∀ p : Fin (k' + 1), x p.castSucc ⟨r, hrS⟩ = true) ↔ r = v.1 := by
          have hmem : (⟨r, hrS⟩ : α i) ∈ prefixInter x ↔ ⟨r, hrS⟩ = v := by rw [hv, Finset.mem_singleton]
          rw [Subtype.ext_iff] at hmem
          simpa [prefixInter] using hmem
        split_ifs with hlast
        · simp only [Finset.notMem_empty, iff_false]; intro hall
          have hrv := hpre_r.mp fun p => by simpa [lift, hrS] using hall p.castSucc
          have hvt : x (Fin.last (k' + 1)) v = true := by
            have := hall (Fin.last (k' + 1))
            simpa [lift, hrS, show (⟨r, hrS⟩ : α i) = v from Subtype.ext hrv] using this
          rw [hlast] at hvt; cases hvt
        · rw [Finset.mem_singleton]; constructor
          · intro hall; exact hpre_r.mp fun p => by simpa [lift, hrS] using hall p.castSucc
          · intro hrv; subst hrv; intro j; refine Fin.lastCases ?_ ?_ j
            · simp [lift, hrS]; exact Bool.eq_true_of_not_eq_false hlast
            · intro q; simp only [lift, hrS, ↓reduceDIte]
              have hvp : v ∈ prefixInter x := by rw [hv]; exact Finset.mem_singleton_self v
              exact (Finset.mem_filter.mp hvp).2 q
    have hrest_good (r : Fin (n i)) (hrS : r ∉ S i) (hne : r ≠ v.1) :
        (fun j => lift i x j r) ∈ sigmaGoodRows (k' + 2) (k' + 2) := by
      refine (Finset.mem_sdiff.mp ((hRest_iff _).mpr ?_)).1
      intro hall; apply hne
      have hmem : (⟨r, hrS⟩ : α i) ∈ prefixInter x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => by
        simpa [lift, hrS] using hall p⟩
      rw [hv, Finset.mem_singleton, Subtype.ext_iff] at hmem; exact hmem
    have hcard_mu : ((muSupp k' (α i)).card : ℝ) =
        2 * ((n i - (S i).card : Nat) : ℝ) * (((2 ^ (k' + 2) - 2 : Nat) : ℝ) ^ (n i - 1 - (S i).card)) := by
      rw [card_muSupp, hα_card]
      have hsub1 : n i - (S i).card = (n i - 1 - (S i).card) + 1 := by have := hSn i; omega
      have hsub2 : 2 ^ (k' + 2) - 2 = 2 * (2 ^ (k' + 1) - 1) := by
        have : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by rw [pow_succ']
        have := Nat.one_le_pow (k' + 1) 2 (by decide); omega
      push_cast; rw [hsub2, hsub1]; push_cast; rw [pow_succ', mul_pow]; ring
    have hx_valid : IsMuValid x := (Finset.mem_filter.mp hx).2
    dsimp only [mixPair, muProb]; rw [ite_t hx_valid, hcard_mu]
    by_cases hlast : x (Fin.last (k' + 1)) v = false
    · have h1_zero : sigmaCond1 (n i) (k' + 2) (S i) (lift i x) = 0 := by
        dsimp only [sigmaCond1]; rw [ite_f (fun h => by
          have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1
          rw [hall_lift, ite_t hlast, Finset.card_empty] at hc; omega)]
      have h0_sing : (∑ r₀ ∈ Finset.univ.filter (fun r : Fin (n i) => r ∉ S i),
            sigmaCond0 (n i) (k' + 2) (insert r₀ (S i)) (lift i x)) =
          (((2 ^ (k' + 2) - 2) ^ (n i - 1 - (S i).card) : Nat) : ℝ)⁻¹ := by
        have hmem0 : lift i x ∈ sigmaSupp0 (n i) (k' + 2) (k' + 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => by
            by_cases hrS : r ∈ S i
            · simp only [lift, hrS, ↓reduceDIte]; exact u0Row_mem_sigmaGoodRows (by omega) le_rfl
            · by_cases hrv : r = v.1
              · subst hrv
                have hrh : (fun j => lift i x j v.1) = u0Row (k' + 2) := by
                  have hmem_v : v.1 ∈ hitRows (n i) (k' + 2) (lift i x) := by
                    rw [hhit_lift, ite_t hlast]; exact Finset.mem_insert_self v.1 (S i)
                  exact (Finset.mem_filter.mp hmem_v).2
                rw [hrh]; exact u0Row_mem_sigmaGoodRows (by omega) le_rfl
              · exact hrest_good r hrS hrv⟩
        rw [Finset.sum_eq_single v.1
          (fun r₀ _ hne => by
            dsimp only [sigmaCond0]; rw [ite_f (fun hm => by
              have heq := (Finset.mem_filter.mp hm).2
              rw [hhit_lift, ite_t hlast] at heq
              have hrv : v.1 ∈ insert r₀ (S i) := heq ▸ Finset.mem_insert_self v.1 (S i)
              exact hne ((Finset.mem_insert.mp hrv).resolve_right v.2).symm)])
          (fun hnot => by exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩))]
        dsimp only [sigmaCond0]
        rw [ite_t (Finset.mem_filter.mpr ⟨hmem0, by rw [hhit_lift, ite_t hlast]⟩),
          card_sigmaCond0 (by omega), Finset.card_insert_of_notMem v.2,
          show n i - ((S i).card + 1) = n i - 1 - (S i).card by omega]
      rw [h1_zero, add_zero, h0_sing]
      push_cast; ring
    · have h0_zero : ∀ r₀ ∈ Finset.univ.filter (fun r : Fin (n i) => r ∉ S i),
          sigmaCond0 (n i) (k' + 2) (insert r₀ (S i)) (lift i x) = 0 := fun r₀ hr₀ => by
        dsimp only [sigmaCond0]; rw [ite_f (fun hm => by
          have heq := (Finset.mem_filter.mp hm).2
          rw [hhit_lift, ite_f hlast] at heq
          have hmem : r₀ ∈ S i := heq ▸ Finset.mem_insert_self r₀ (S i)
          exact (Finset.mem_filter.mp hr₀).2 hmem)]
      have hmem1 : lift i x ∈ sigmaSupp1 (n i) (k' + 2) (k' + 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hall_lift, ite_f hlast, Finset.card_singleton], fun r hrA => by
          rw [hall_lift, ite_f hlast, Finset.mem_singleton] at hrA
          by_cases hrS : r ∈ S i
          · simp only [lift, hrS, ↓reduceDIte]; exact u0Row_mem_sigmaGoodRows (by omega) le_rfl
          · exact hrest_good r hrS hrA⟩
      rw [Finset.sum_eq_zero h0_zero, mul_zero, zero_add]
      dsimp only [sigmaCond1]
      rw [ite_t (Finset.mem_filter.mpr ⟨hmem1, by rw [hhit_lift, ite_f hlast]⟩),
        card_sigmaCond1 (by omega)]
      push_cast; ring
  let F := fun i (X : NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) => some (disjPS17 (k' + 2) (n i) X)
  let eDom : ((i : ι) → NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) ≃
      NOFDomain (k' + 2) (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) :=
    { toFun := fun f j i => f i.1 j, invFun := fun y i j => y j ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hsgn_lift (i : ι) (x : BlockMat k' (α i)) :
      ps17SgnOpt (F i (lift i x)) = -blockSgn x := by
    have hdisj_iff : disjPS17 (k' + 2) (n i) (lift i x) = !blockDisj x := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true']
      have hiff : disjPS17 (k' + 2) (n i) (lift i x) = true ↔ blockDisj x = false := by
        rw [disjPS17_eq_true_iff, blockDisj, decide_eq_false_iff_not]
        simp only [Finset.eq_empty_iff_forall_notMem, allOnesRows, Finset.mem_filter,
          Finset.mem_univ, true_and, not_exists, not_forall]
        constructor
        · intro hall e
          by_contra h
          push Not at h
          obtain ⟨j, hj⟩ := hall e.1
          exact hj (by simpa [lift, e.2] using h j)
        · intro hno r
          by_contra hn
          push Not at hn
          by_cases hrS : r ∈ S i
          · have hf := hn (Fin.last (k' + 1)); simp [lift, hrS, u0Row] at hf
          · obtain ⟨p, hp⟩ := hno ⟨r, hrS⟩
            exact hp (by simpa [lift, hrS] using hn p)
      exact hiff
    dsimp only [F, blockSgn]; rw [hdisj_iff]
    cases blockDisj x <;> norm_num [ps17SgnOpt, ps17Sgn, SherstovApproxDegreeDualCore.sgn]
  have hmix_prod_zero (f : (i : ι) → NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool))
      (hnot : ¬ ∃ x : MultiBlock k' ι α, (∀ i, x i ∈ muSupp k' (α i)) ∧ (fun i => lift i (x i)) = f) :
      (∏ i : ι, mixPair (n i) (k' + 2) (S i) (f i)) = 0 := by
    have hex : ∃ i, ¬ ∃ y ∈ muSupp k' (α i), lift i y = f i := by
      by_contra hall; push Not at hall
      exact hnot ⟨fun i => Classical.choose (hall i), fun i => (Classical.choose_spec (hall i)).1,
        funext fun i => (Classical.choose_spec (hall i)).2⟩
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hmix_zero i₀ (f i₀) hi₀)
  let C_block : BlockCyl k' ι α :=
    { coord := fun j x => C j (nofViewOf j (eDom fun i => lift i (x i)))
      indep := fun p x y hxy => by
        refine congrArg (C p) (funext fun q => funext fun hqp => funext fun i => funext fun r => ?_)
        simp only [nofViewOf, eDom, Equiv.coe_fn_mk]
        by_cases hr : r ∈ S i.1
        · simp [lift, hr]
        · simp only [lift, hr, ↓reduceDIte]; exact congrFun (hxy i.1 q hqp) ⟨r, hr⟩ }
  have hC_eval (x : MultiBlock k' ι α) :
      C_block.eval x = if cylInterEval C (eDom fun i => lift i (x i)) = true then 1 else 0 := by
    dsimp only [BlockCyl.eval, C_block]
    by_cases hc : cylInterEval C (eDom fun i => lift i (x i)) = true
    · rw [ite_t hc]
      exact Finset.prod_eq_one fun j _ => by rw [ite_t ((cylInterEval_eq_true_iff _ _).mp hc j)]
    · rw [ite_f hc]
      have hne : ∃ j, C j (nofViewOf j (eDom fun i => lift i (x i))) ≠ true := by
        by_contra hall; push Not at hall; exact hc ((cylInterEval_eq_true_iff _ _).mpr hall)
      obtain ⟨j₀, hj₀⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [ite_f hj₀])
  have hrew : cylCorrReal (xorPartialFun F Finset.univ)
        (prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ) C =
      (-1 : ℝ) ^ Fintype.card ι *
        ∑ x : MultiBlock k' ι α, muProdProb k' α x * C_block.eval x * prodBlockSgn x := by
    rw [cylCorrReal, ← Fintype.sum_equiv eDom _ _ (fun _ => rfl)]
    let Lset : Finset ((i : ι) → NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) :=
      Finset.univ.filter fun f =>
        ∃ x : MultiBlock k' ι α, (∀ i, x i ∈ muSupp k' (α i)) ∧ (fun i => lift i (x i)) = f
    have hL : (∑ f : (i : ι) → NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool),
          if cylInterEval C (eDom f) = true then
            prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ (eDom f) *
              ps17SgnOpt (xorPartialFun F Finset.univ (eDom f)) else 0) =
        ∑ f ∈ Lset, if cylInterEval C (eDom f) = true then
          prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ (eDom f) *
            ps17SgnOpt (xorPartialFun F Finset.univ (eDom f)) else 0 := by
      symm; refine Finset.sum_subset (Finset.subset_univ Lset) fun f _ hnot => ?_
      have hn : ¬ ∃ x : MultiBlock k' ι α, (∀ i, x i ∈ muSupp k' (α i)) ∧ (fun i => lift i (x i)) = f :=
        fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hpd : prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ (eDom f) = 0 := by
        dsimp only [prodDist]
        rw [Finset.prod_coe_sort (Finset.univ : Finset ι)
          (fun i => mixPair (n i) (k' + 2) (S i) (fun j => eDom f j ⟨i, Finset.mem_univ i⟩))]
        exact hmix_prod_zero f hn
      simp [hpd]
    let Mset : Finset (MultiBlock k' ι α) := Finset.univ.filter fun x => ∀ i, x i ∈ muSupp k' (α i)
    have hbij : (∑ f ∈ Lset, if cylInterEval C (eDom f) = true then
          prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ (eDom f) *
            ps17SgnOpt (xorPartialFun F Finset.univ (eDom f)) else 0) =
        (-1 : ℝ) ^ Fintype.card ι * ∑ x ∈ Mset, muProdProb k' α x * C_block.eval x * prodBlockSgn x := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun x _ => fun i => lift i (x i))
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, (Finset.mem_filter.mp hx).2, rfl⟩)
        (fun x₁ _ x₂ _ h => funext fun i => hlift_inj i (congrFun h i))
        (fun f hf => by
          obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hf).2
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun x hx => ?_)
      have hx_mem := (Finset.mem_filter.mp hx).2
      rw [prodDist, ps17SgnOpt_xorPartialFun]
      dsimp only [eDom, Equiv.coe_fn_mk]
      rw [Finset.prod_coe_sort (Finset.univ : Finset ι) (fun i => mixPair (n i) (k' + 2) (S i) (lift i (x i))),
        Finset.prod_coe_sort (Finset.univ : Finset ι) (fun i => ps17SgnOpt (F i (lift i (x i))))]
      have hmu_eq : (∏ i : ι, mixPair (n i) (k' + 2) (S i) (lift i (x i))) = muProdProb k' α x :=
        Finset.prod_congr rfl fun i _ => hmix_eq i (x i) (hx_mem i)
      have hsgn_eq : (∏ i : ι, ps17SgnOpt (F i (lift i (x i)))) = (-1 : ℝ) ^ Fintype.card ι * prodBlockSgn x := by
        simp_rw [hsgn_lift]; rw [Finset.prod_neg, Finset.card_univ]; rfl
      rw [hmu_eq, hsgn_eq, hC_eval]
      dsimp only [eDom, Equiv.coe_fn_mk]
      split_ifs <;> ring
    have hM : (∑ x : MultiBlock k' ι α, muProdProb k' α x * C_block.eval x * prodBlockSgn x) =
        ∑ x ∈ Mset, muProdProb k' α x * C_block.eval x * prodBlockSgn x := by
      symm; refine Finset.sum_subset (Finset.subset_univ Mset) fun x _ hnot => ?_
      have hex : ∃ i, x i ∉ muSupp k' (α i) := by
        by_contra hall; push Not at hall; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      have hnv : ¬ IsMuValid (x i₀) := fun hv => hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      have hp0 : muProdProb k' α x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [muProb, hnv])
      simp [hp0]
    rw [hL, hbij, hM]
  rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (mu_parity_discrepancy k' hα C_block).trans_eq ?_
  exact Finset.prod_congr rfl fun i _ => by rw [hα_card i]

private theorem sigmaTilde_tensor_disc {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → Nat} (hn : ∀ i, 1 ≤ n i) {k : Nat} (hk : 2 ≤ k) :
    HasSDiscrepancyBound
      (xorPartialFun (fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X))
        Finset.univ)
      (prodDist (fun i => sigmaTilde (n i) k) Finset.univ) Finset.univ
      (∏ i : ι, Real.sqrt ((2 ^ k - 1 : Nat) : ℝ) * Real.sqrt ((2 ^ k - 2 : Nat) : ℝ) /
        (2 * Real.sqrt ((n i : Nat) : ℝ))) := by
  intro C _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  let p : ℝ := ((2 ^ (k' + 2) - 1 : Nat) : ℝ)⁻¹
  have h4_le : 4 ≤ 2 ^ (k' + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k' + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hp_pos : (0 : ℝ) < p := inv_pos.mpr (by exact_mod_cast (by omega : 0 < 2 ^ (k' + 2) - 1))
  have hp_lt : p < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < 2 ^ (k' + 2) - 1))
  have h1p : 1 - p = ((2 ^ (k' + 2) - 2 : Nat) : ℝ) / ((2 ^ (k' + 2) - 1 : Nat) : ℝ) := by
    dsimp only [p]
    have hne : ((2 ^ (k' + 2) - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ (k' + 2) - 1 ≠ 0)
    have hc : ((2 ^ (k' + 2) - 2 : Nat) : ℝ) + 1 = ((2 ^ (k' + 2) - 1 : Nat) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (k' + 2) - 2 + 1 = 2 ^ (k' + 2) - 1)
    field_simp [hne]; linarith
  let F := fun i (X : NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) => some (disjPS17 (k' + 2) (n i) X)
  let eDom : ((i : ι) → NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) ≃
      NOFDomain (k' + 2) (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) :=
    { toFun := fun f j i => f i.1 j, invFun := fun y i j => y j ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let w (i : ι) (s : Nat) : ℝ := binomProb (n i - 1) p s * ((n i).choose s : ℝ)⁻¹
  have hw_nn (i : ι) (s : Nat) : 0 ≤ w i s := by dsimp only [w, binomProb]; positivity
  let term (i : ι) (S : Finset (Fin (n i))) (X : NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) : ℝ :=
    w i S.card * mixPair (n i) (k' + 2) S X
  let Pset (i : ι) : Finset (Finset (Fin (n i))) :=
    Finset.univ.filter fun S : Finset (Fin (n i)) => S.card < n i
  have hst_eq (i : ι) (X : NOFDomain (k' + 2) (fun _ => Fin (n i) → Bool)) :
      sigmaTilde (n i) (k' + 2) X = ∑ S ∈ Pset i, term i S X := by
    rw [sigmaTilde_eq_mixPair_sum (hn i)]
    have hpart : Pset i = (range (n i)).biUnion fun s => (Finset.univ : Finset (Fin (n i))).powersetCard s := by
      ext S; simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨_, hs, hc⟩ => hc ▸ hs⟩
    have hdisj : ((range (n i) : Finset Nat) : Set Nat).PairwiseDisjoint
        (fun s => (Finset.univ : Finset (Fin (n i))).powersetCard s) := fun s₁ _ s₂ _ hne =>
      Finset.disjoint_left.mpr fun S h1 h2 =>
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    dsimp only [term, w]; rw [(Finset.mem_powersetCard.mp hS).2]; ring
  let Ptuple : Finset ((i : ι) → Finset (Fin (n i))) := Fintype.piFinset Pset
  have hcorr_rew : cylCorrReal (xorPartialFun F Finset.univ)
        (prodDist (fun i => sigmaTilde (n i) (k' + 2)) Finset.univ) C =
      ∑ S ∈ Ptuple, (∏ i : ι, w i (S i).card) *
        cylCorrReal (xorPartialFun F Finset.univ)
          (prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ) C := by
    rw [cylCorrReal]
    have hpd_eq (y : NOFDomain (k' + 2) (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool)) :
        prodDist (fun i => sigmaTilde (n i) (k' + 2)) Finset.univ y =
          ∑ S ∈ Ptuple, (∏ i : ι, w i (S i).card) *
            prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ y := by
      dsimp only [prodDist]
      rw [Finset.prod_coe_sort (Finset.univ : Finset ι)
          (fun i => sigmaTilde (n i) (k' + 2) (fun j => y j ⟨i, Finset.mem_univ i⟩)),
        Finset.prod_congr rfl (fun i _ => hst_eq i (fun j => y j ⟨i, Finset.mem_univ i⟩)),
        Finset.prod_sum (s := (Finset.univ : Finset ι)) (t := Pset)]
      refine Finset.sum_bij (fun S _ i => S i (Finset.mem_univ i))
        (fun S hS => Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hS i (Finset.mem_univ i))
        (fun _ _ _ _ h => by funext i _; exact congrFun h i)
        (fun S hS => ⟨fun i _ => S i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hS i, rfl⟩)
        (fun S _ => by
          dsimp only [term]
          rw [Finset.prod_mul_distrib,
            Finset.prod_coe_sort (Finset.univ : Finset ι)
              (fun i => mixPair (n i) (k' + 2) (S i (Finset.mem_univ i)) (fun j => y j ⟨i, Finset.mem_univ i⟩)),
            Finset.prod_attach (Finset.univ : Finset ι) (fun i => w i (S i (Finset.mem_univ i)).card),
            Finset.prod_attach (Finset.univ : Finset ι)
              (fun i => mixPair (n i) (k' + 2) (S i (Finset.mem_univ i)) (fun j => y j ⟨i, Finset.mem_univ i⟩))])
    have hterm (y : NOFDomain (k' + 2) (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool)) :
        (if cylInterEval C y = true then prodDist (fun i => sigmaTilde (n i) (k' + 2)) Finset.univ y *
            ps17SgnOpt (xorPartialFun F Finset.univ y) else 0) =
          ∑ S ∈ Ptuple, (∏ i : ι, w i (S i).card) *
            (if cylInterEval C y = true then
              prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ y *
                ps17SgnOpt (xorPartialFun F Finset.univ y) else 0) := by
      rw [hpd_eq y, Finset.sum_mul]; split_ifs with hc
      · refine Finset.sum_congr rfl fun _ _ => by ring
      · simp
    simp_rw [hterm, Finset.sum_comm (s := Finset.univ) (t := Ptuple)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [cylCorrReal, Finset.mul_sum]
  rw [hcorr_rew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let fS (i : ι) (S : Finset (Fin (n i))) : ℝ :=
    w i S.card * (((2 ^ (k' + 1) - 1 : Nat) : ℝ) / Real.sqrt ((n i - S.card : Nat) : ℝ))
  have hterm_le : (∑ S ∈ Ptuple, |(∏ i : ι, w i (S i).card) *
        cylCorrReal (xorPartialFun F Finset.univ)
          (prodDist (fun i => mixPair (n i) (k' + 2) (S i)) Finset.univ) C|) ≤
      ∑ S ∈ Ptuple, ∏ i : ι, fS i (S i) := by
    refine Finset.sum_le_sum fun S hS => ?_
    have hSn : ∀ i, (S i).card < n i := fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hS i)).2
    have hwnn : 0 ≤ ∏ i : ι, w i (S i).card := Finset.prod_nonneg fun i _ => hw_nn i (S i).card
    rw [abs_mul, abs_of_nonneg hwnn]
    refine (mul_le_mul_of_nonneg_left (mixPair_disc_le S hSn C) hwnn).trans_eq ?_
    dsimp only [fS]
    exact (Finset.prod_mul_distrib).symm
  refine hterm_le.trans ?_
  have hprod_eq : (∑ S ∈ Ptuple, ∏ i : ι, fS i (S i)) = ∏ i : ι, ∑ S ∈ Pset i, fS i S := by
    symm
    rw [Finset.prod_sum (s := (Finset.univ : Finset ι)) (t := Pset)]
    refine Finset.sum_bij (fun S _ i => S i (Finset.mem_univ i))
      (fun S hS => Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hS i (Finset.mem_univ i))
      (fun _ _ _ _ h => by funext i _; exact congrFun h i)
      (fun S hS => ⟨fun i _ => S i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hS i, rfl⟩)
      (fun S _ => Finset.prod_attach (Finset.univ : Finset ι) (fun i => fS i (S i (Finset.mem_univ i))))
  rw [hprod_eq]
  refine Finset.prod_le_prod₀
    (fun i _ => Finset.sum_nonneg fun S _ => by dsimp only [fS, w, binomProb]; positivity) ?_
  intro i _
  have hpart : Pset i = (range (n i)).biUnion fun s => (Finset.univ : Finset (Fin (n i))).powersetCard s := by
    ext S; simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨_, hs, hc⟩ => hc ▸ hs⟩
  have hdisj : ((range (n i) : Finset Nat) : Set Nat).PairwiseDisjoint
      (fun s => (Finset.univ : Finset (Fin (n i))).powersetCard s) := fun s₁ _ s₂ _ hne =>
    Finset.disjoint_left.mpr fun S h1 h2 =>
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hs_eq (s : Nat) (hs : s ∈ range (n i)) :
      (∑ S ∈ (Finset.univ : Finset (Fin (n i))).powersetCard s, fS i S) =
        ((2 ^ (k' + 1) - 1 : Nat) : ℝ) *
          (((n i - 1).choose s : ℝ) * p ^ s * (1 - p) ^ (n i - 1 - s) / Real.sqrt ((n i - s : Nat) : ℝ)) := by
    have hslt : s < n i := Finset.mem_range.mp hs
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin (n i))).powersetCard s, fS i S =
        w i s * (((2 ^ (k' + 1) - 1 : Nat) : ℝ) / Real.sqrt ((n i - s : Nat) : ℝ)) := fun S hS => by
      dsimp only [fS]; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [w, binomProb]
    have hch_ne : ((n i).choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    field_simp [hch_ne]
  rw [Finset.sum_congr rfl hs_eq, ← Finset.mul_sum]
  have hfact := ps17_fact2_1_inv_sub (hn i) (le_of_lt hp_pos) hp_lt
  have hle : ((2 ^ (k' + 1) - 1 : Nat) : ℝ) *
        ∑ s ∈ range (n i), ((n i - 1).choose s : ℝ) * p ^ s * (1 - p) ^ (n i - 1 - s) /
          Real.sqrt ((n i - s : Nat) : ℝ) ≤
      ((2 ^ (k' + 1) - 1 : Nat) : ℝ) * (1 / Real.sqrt ((1 - p) * (n i : ℝ))) :=
    mul_le_mul_of_nonneg_left hfact (by positivity)
  refine hle.trans_eq ?_
  have hnum : ((2 ^ (k' + 1) - 1 : Nat) : ℝ) * 2 = ((2 ^ (k' + 2) - 2 : Nat) : ℝ) := by
    exact_mod_cast (by
      have : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by rw [pow_succ']
      have := Nat.one_le_pow (k' + 1) 2 (by decide)
      omega : (2 ^ (k' + 1) - 1) * 2 = 2 ^ (k' + 2) - 2)
  have h2_pos : (0 : ℝ) < ((2 ^ (k' + 2) - 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ (k' + 2) - 2)
  have h1_pos : (0 : ℝ) < ((2 ^ (k' + 2) - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ (k' + 2) - 1)
  have hn_pos : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast hn i
  rw [h1p, div_mul_eq_mul_div, Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt h2_pos)]
  have hsq2 : Real.sqrt ((2 ^ (k' + 2) - 2 : Nat) : ℝ) * Real.sqrt ((2 ^ (k' + 2) - 2 : Nat) : ℝ) =
      ((2 ^ (k' + 2) - 2 : Nat) : ℝ) := Real.mul_self_sqrt (le_of_lt h2_pos)
  field_simp [ne_of_gt (Real.sqrt_pos.mpr h2_pos), ne_of_gt (Real.sqrt_pos.mpr h1_pos),
    ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
  nlinarith [hnum, hsq2]

/-- Adapts a `Univ`-indexed tensor `S`-discrepancy bound to any subset `A : Finset ι`. -/
theorem hasSDiscrepancyBound_prodDist_sub {k : Nat} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Type} [∀ i, Fintype (X i)]
    (F : (i : ι) → NOFDomain k (fun _ => X i) → Option Bool)
    (μ : (i : ι) → NOFDomain k (fun _ => X i) → ℝ)
    (S : Finset (Fin k)) (a : ι → ℝ)
    (huniv : ∀ A : Finset ι,
      HasSDiscrepancyBound (xorPartialFun (fun i : A => F i.1) Finset.univ)
        (prodDist (fun i : A => μ i.1) Finset.univ) S (∏ i : A, a i.1))
    (A : Finset ι) :
    HasSDiscrepancyBound (xorPartialFun F A) (prodDist μ A) S (∏ i ∈ A, a i) := by
  intro C' hC'
  let eA : (NOFDomain k fun _ => (i : (Finset.univ : Finset A)) → X i.1.1) ≃
      (NOFDomain k fun _ => (i : A) → X i.1) :=
    { toFun := fun y j i => y j ⟨i, Finset.mem_univ i⟩
      invFun := fun x j i => x j i.1
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let C'' : CylPred k fun _ => (i : (Finset.univ : Finset A)) → X i.1.1 :=
    fun j w => C' j (fun r hr i => w r hr ⟨i, Finset.mem_univ i⟩)
  have heq_f : cylCorrReal (xorPartialFun F A) (prodDist μ A) C' =
      cylCorrReal (xorPartialFun (fun i : A => F i.1) Finset.univ)
        (prodDist (fun i : A => μ i.1) Finset.univ) C'' := by
    dsimp only [cylCorrReal]
    rw [← Fintype.sum_equiv eA]
    intro y
    have hcyl : cylInterEval C' (eA y) = cylInterEval C'' y := rfl
    have hpd : prodDist μ A (eA y) = prodDist (fun i : A => μ i.1) Finset.univ y := by
      dsimp only [prodDist]
      exact (Finset.prod_coe_sort (Finset.univ : Finset A)
        (fun i => μ i.1 (fun j => y j ⟨i, Finset.mem_univ i⟩))).symm
    have hfx : ps17SgnOpt (xorPartialFun F A (eA y)) =
        ps17SgnOpt (xorPartialFun (fun i : A => F i.1) Finset.univ y) := by
      rw [ps17SgnOpt_xorPartialFun, ps17SgnOpt_xorPartialFun]
      exact (Finset.prod_coe_sort (Finset.univ : Finset A)
        (fun i => ps17SgnOpt (F i.1 (fun j => y j ⟨i, Finset.mem_univ i⟩)))).symm
    rw [hcyl, hpd, hfx]
  rw [heq_f]
  exact (huniv A C'' (fun j hj _ => hC' j hj _)).trans_eq (Finset.prod_coe_sort A a)

/-- **Theorem 4.2 (`ps17_sigma_discrepancy_ub`):**
For any `k ≥ 1`, finite index set `ι`, and `n i ≥ 1`, the `k`-party discrepancy of the tensor
product `⊕_{i : ι} DISJ_{n_i, k}` under `⊗_{i : ι} σ_{n_i, k}` satisfies
`disc_k(⊕ᵢ DISJ_{nᵢ,k}, ⊗ᵢ σ_{nᵢ,k}) ≤ ∏ᵢ ((√(2^k - 1) + 1) √(2^k - 2) / (2 √nᵢ))`. -/
theorem ps17_sigma_discrepancy_ub {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ι → Nat} (hn : ∀ i, 1 ≤ n i) {k : Nat} (hk : 1 ≤ k) :
    HasLDiscrepancyBound
      (xorPartialFun (fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X))
        Finset.univ)
      (prodDist (fun i => sigmaDist (n i) k k) Finset.univ) k
      (∏ i : ι, (Real.sqrt ((2 ^ k - 1 : Nat) : ℝ) + 1) * Real.sqrt ((2 ^ k - 2 : Nat) : ℝ) /
        (2 * Real.sqrt ((n i : Nat) : ℝ))) := by
  by_cases hE : IsEmpty ι
  · intro C _
    have hprod_one : (∏ i : ι, (Real.sqrt ((2 ^ k - 1 : Nat) : ℝ) + 1) *
        Real.sqrt ((2 ^ k - 2 : Nat) : ℝ) / (2 * Real.sqrt ((n i : Nat) : ℝ))) = 1 :=
      Finset.prod_eq_one fun i _ => False.elim (hE.false i)
    rw [hprod_one]
    let x0 : NOFDomain k (fun _ => (i : (Finset.univ : Finset ι)) → Fin (n i.1) → Bool) :=
      fun _ i => False.elim (hE.false i.1)
    rw [cylCorrReal, Fintype.sum_subsingleton _ x0]
    have hpd1 : prodDist (fun i => sigmaDist (n i) k k) Finset.univ x0 = 1 := by
      dsimp only [prodDist]; exact Finset.prod_eq_one fun i _ => False.elim (hE.false i.1)
    have hsgn_le : |ps17SgnOpt (xorPartialFun (fun i X => some (disjPS17 k (n i) X)) Finset.univ x0)| ≤ 1 := by
      rw [ps17SgnOpt_xorPartialFun, Finset.prod_eq_one fun i _ => False.elim (hE.false i.1)]; norm_num
    rw [hpd1]; split_ifs
    · simpa using hsgn_le
    · norm_num
  · have hNE : Nonempty ι := not_isEmpty_iff.mp hE
    rcases eq_or_lt_of_le hk with rfl | hk2
    · intro C _
      rw [sigma_k_eq_one_cyl_corr_zero hn 1 le_rfl le_rfl C, abs_zero]
      exact Finset.prod_nonneg fun i _ => by positivity
    · intro C _
      let F := fun i (X : NOFDomain k (fun _ => Fin (n i) → Bool)) => some (disjPS17 k (n i) X)
      let a (i : ι) : ℝ :=
        Real.sqrt ((2 ^ k - 1 : Nat) : ℝ) * Real.sqrt ((2 ^ k - 2 : Nat) : ℝ) / (2 * Real.sqrt ((n i : Nat) : ℝ))
      let b (i : ι) : ℝ := Real.sqrt ((2 ^ k - 2 : Nat) : ℝ) / (2 * Real.sqrt ((n i : Nat) : ℝ))
      let D (A : Finset ι) : ℝ := ∏ i ∈ A, a i
      have hD_nn (A : Finset ι) : 0 ≤ D A := Finset.prod_nonneg fun i _ => by dsimp only [a]; positivity
      have hD : ∀ A : Finset ι, HasSDiscrepancyBound (xorPartialFun F A)
          (prodDist (fun i => sigmaTilde (n i) k) A) Finset.univ (D A) :=
        hasSDiscrepancyBound_prodDist_sub F (fun i => sigmaTilde (n i) k) Finset.univ a
          fun A => sigmaTilde_tensor_disc (ι := A) (n := fun i => n i.1) (fun i => hn i.1) hk2
      have hcont := ps17_discrepancy_l1_continuity_S F (fun i => sigmaDist (n i) k k)
        (fun i => sigmaTilde (n i) k) Finset.univ D hD_nn hD C (fun _ hj => absurd (Finset.mem_univ _) hj)
      refine hcont.trans ?_
      have hsum_le : (∑ A : Finset ι, D A * ∏ i ∈ Finset.univ \ A,
            l1Dist (sigmaDist (n i) k k) (sigmaTilde (n i) k)) ≤
          ∑ A : Finset ι, (∏ i ∈ A, a i) * ∏ i ∈ Finset.univ \ A, b i :=
        Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            fun i _ => l1Dist_sigmaDist_sigmaTilde (hn i) hk2) (hD_nn A)
      refine hsum_le.trans_eq ?_
      have hpow : (Finset.univ : Finset (Finset ι)) = (Finset.univ : Finset ι).powerset := by ext; simp
      rw [hpow, ← Finset.prod_add]
      exact Finset.prod_congr rfl fun i _ => by dsimp only [a, b]; ring

end PNP.PS17BeyondLogDisjCore
