/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HHH21DiscrepancyMatrixCore
import PNP.HHH21FourForestEQProtocolCore

/-!
# Stable Factorial-Speed Counterexample (`Theorem 3.1` & `Theorem 1.2`, `HHH21`)

This module proves the main probabilistic existence theorem (`Theorem 3.1`), the main separation
theorem (`Theorem 1.2`), and the intermediate growth witness refuting the `O(1)` vs. `Ω(log log n)`
gap conjecture in Lianna Hambardzumyan, Hamed Hatami, and Pooya Hatami, *"A counter-example to the
probabilistic universal graph conjecture via randomized communication complexity"*
(`https://arxiv.org/abs/2111.10436`; *Discrete Applied Mathematics*,
`https://doi.org/10.1016/j.dam.2022.07.023`):

1. **Elementary Exponential & Exact Binomial Mode Bounds (`Section 1`):**
   - Derives `exp t ≤ 1 + t + 2 * t ^ 2` for `|t| ≤ 1 / 2` and `exp (-x) ≤ (4 / 9) ^ ⌊x⌋₊`
     purely from `Real.add_one_le_exp`.
   - Proves unimodality of `binomProb (n^2) (r / n) k` around `k = r * n` via
     `Nat.choose_succ_right_eq`, yielding `1 / (n^2 + 1) ≤ binomProb (n^2) (r / n) (r * n)`
     (`binomProb_mode_ge_inv`).
2. **Direct Exact Slice Conditioning & Rational MGF Chernoff Discrepancy (`Section 2`):**
   - Replaces monotone hypergeometric coupling with direct conditioning on the exact weight slice
     `matWeight M = r * n` (`slice_conditioning_bound`), paying only the polynomial factor `n^2 + 1`.
   - Proves unified upper and lower MGF Chernoff tails via `Fintype.prod_sum` (correcting signs
     on both tails) and uses the `r ≤ n / 2` discrepancy guard (`2 * r * (n - r) ≥ r * n`)
     to bound the fraction of high-discrepancy matrices by `< 1 / 3` (`bad_disc_count_lt`).
3. **Factorial-Free `5`-Ones-Per-Row/Column Union Bound (`Section 3`):**
   - Uses `Nat.choose n k ≤ n ^ k` and `C(N - k, M - k) * N ^ k ≤ C(N, M) * M ^ k` to avoid
     Stirling estimates, bounding both row-dense and column-dense `(≤ √n) × (≤ √n)` submatrices by
     `< 1 / 3` (`bad_fiveOnes_count_lt`) via `Prod.swap` symmetry.
4. **`Theorem 3.1`, `Theorem 1.2`, `|cl(M)_n| ≤ 2^{O(n log n)}`, & Gap Witness (`Section 4`):**
   - Pins `M n = 0` for `n < max N₀ 256` (`GT₁₆` exclusion), applies row-zeroing discrete IVT
     to achieve `R(M_n) = w(n)` while preserving `R(F) ≤ 41` on every `(≤ √n) × (≤ √n)` submatrix
     `F` (`hhh21_theorem_3_1`), proves `|cl(M)_n| ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)`
     (`closureCard_le_of_sqrt_submatrix_41`), and establishes `hhh21_theorem_1_2`
     (`w(n) = ⌊log₂ n / 1000⌋`) plus the `o(log log n)` intermediate witness
     `hhh21_intermediate_gap_witness` (`w(n) = ⌊log₂ log₂ log₂ n⌋`).

## References

- Lianna Hambardzumyan, Hamed Hatami, and Pooya Hatami (2022), *A counter-example to the
  probabilistic universal graph conjecture via randomized communication complexity*,
  *Discrete Applied Mathematics*, `https://doi.org/10.1016/j.dam.2022.07.023`;
  `https://arxiv.org/abs/2111.10436`.
-/

set_option autoImplicit false

namespace PNP.HHH21StableMatrixCounterexampleTheorem

open scoped BigOperators
open PNP.RandomizedQueryAndCommCore (InputDist HasRandCCCost)
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.HHH21DiscrepancyMatrixCore (BoolMat MatSeq InClosure mem_inClosure_self
  closureCard greaterThanMat IsStable randCCThird randCCThird_le_of_isSubmatrix
  randCCThird_le_clog randCCThird_zero_mat rectDisc rectDisc_eq_abs_sub
  lt_randCCThird_of_rectDisc_lt prop2_3_randCC_matrix_count_le zeroRowsPrefix zeroRowsPrefix_le
  row_zeroing_discrete_ivt)
open PNP.HHH21FourForestEQProtocolCore (IsSparsePeelable isSparsePeelable_of_le
  isStable_of_submatrix_sparse sparsePeelable_hasRandCCCost_41)

/-! ## Section 1: Elementary Exponential & Exact Binomial Mode Bounds -/

/-- Elementary quadratic exponential upper bound: for `|t| ≤ 1 / 2`,
`Real.exp t ≤ 1 + t + 2 * t ^ 2`. -/
theorem exp_le_one_add_two_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have hhi : t ≤ 1 / 2 := (abs_le.mp ht).2
  have h1t : 0 < 1 - t := by linarith
  have hexp_neg : 1 - t ≤ Real.exp (-t) := by
    linarith [Real.add_one_le_exp (-t)]
  have hmul_exp : (1 - t) * Real.exp t ≤ 1 := by
    have hpos : 0 < Real.exp t := Real.exp_pos t
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right hexp_neg hpos.le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by
    have hdiff : (1 - t) * (1 + t + 2 * t ^ 2) - 1 = t ^ 2 * (1 - 2 * t) := by ring
    have hnonneg : 0 ≤ t ^ 2 * (1 - 2 * t) := mul_nonneg (sq_nonneg t) (by linarith)
    linarith
  have hdiv : Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀' h1t).mpr hmul_exp
  have hdiv2 : 1 / (1 - t) ≤ 1 + t + 2 * t ^ 2 := (div_le_iff₀' h1t).mpr hpoly
  linarith

/-- Elementary negative exponential decay bound: for `0 ≤ x`,
`Real.exp (-x) ≤ (4 / 9 : ℝ) ^ Nat.floor x`. -/
theorem exp_neg_le_four_ninths_floor {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (4 / 9 : ℝ) ^ Nat.floor x := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hone : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hsq : Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    nlinarith
  have hneg1 : Real.exp (-1) ≤ (4 / 9 : ℝ) := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
  have hle_fl : Real.exp (-x) ≤ Real.exp (-(Nat.floor x : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : Real.exp (-(Nat.floor x : ℝ)) = (Real.exp (-1)) ^ Nat.floor x := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hpow] at hle_fl
  exact hle_fl.trans (pow_le_pow_left₀ (Real.exp_pos (-1)).le hneg1 (Nat.floor x))

/-- Exact binomial probability weight `C(N, k) * p ^ k * (1 - p) ^ (N - k)`. -/
noncomputable def binomProb (N : Nat) (p : ℝ) (k : Nat) : ℝ :=
  (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- Sum of `binomProb N p k` over `k ∈ 0 .. N` equals `1`. -/
theorem binomProb_sum_eq_one (N : Nat) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), binomProb N p k = 1 := by
  have h := add_pow p (1 - p) N
  simp only [add_sub_cancel, one_pow] at h
  have hsum : ∑ k ∈ Finset.range (N + 1), binomProb N p k =
      ∑ m ∈ Finset.range (N + 1), p ^ m * (1 - p) ^ (N - m) * (Nat.choose N m : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [binomProb]
    ring
  rw [hsum, ← h]

private theorem binomProb_step_le_of_lt {n r k : Nat} (hn : 1 ≤ n) (hr : r ≤ n)
    (hk : k < r * n) :
    binomProb (n * n) ((r : ℝ) / n) k ≤ binomProb (n * n) ((r : ℝ) / n) (k + 1) := by
  have hkn : k < n * n := lt_of_lt_of_le hk (Nat.mul_le_mul_right n hr)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hchoose : (Nat.choose (n * n) k : ℝ) * ((n * n - k : Nat) : ℝ) =
      (Nat.choose (n * n) (k + 1) : ℝ) * (k + 1 : ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq (n * n) k).symm
  let p : ℝ := (r : ℝ) / n
  let q : ℝ := 1 - p
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q, p]
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hr
  have hp_nonneg : 0 ≤ p := div_nonneg (Nat.cast_nonneg r) hn_pos.le
  have hq_eq : (n : ℝ) * q = ((n - r : Nat) : ℝ) := by
    dsimp only [q, p]
    have hnr : ((n - r : Nat) : ℝ) = (n : ℝ) - r := Nat.cast_sub hr
    field_simp [hn_pos.ne']
    rw [hnr]
  have hp_eq : (n : ℝ) * p = r := by dsimp only [p]; field_simp [hn_pos.ne']
  have hpow_q : q ^ (n * n - k) = q * q ^ (n * n - (k + 1)) := by
    have hsub : n * n - k = (n * n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have hfactor : (k + 1 : ℝ) * (n : ℝ) *
      (binomProb (n * n) p (k + 1) - binomProb (n * n) p k) =
      (Nat.choose (n * n) k : ℝ) * p ^ k * q ^ (n * n - (k + 1)) *
        (((n * n - k : Nat) : ℝ) * r - (k + 1 : ℝ) * ((n - r : Nat) : ℝ)) := by
    dsimp only [binomProb]
    rw [hpow_q, pow_succ p k]
    calc (k + 1 : ℝ) * (n : ℝ) *
          ((Nat.choose (n * n) (k + 1) : ℝ) * (p ^ k * p) * q ^ (n * n - (k + 1)) -
            (Nat.choose (n * n) k : ℝ) * p ^ k * (q * q ^ (n * n - (k + 1))))
        = (((Nat.choose (n * n) (k + 1) : ℝ) * (k + 1 : ℝ)) * ((n : ℝ) * p) -
            (Nat.choose (n * n) k : ℝ) * (k + 1 : ℝ) * ((n : ℝ) * q)) *
            p ^ k * q ^ (n * n - (k + 1)) := by ring
      _ = ((Nat.choose (n * n) k : ℝ) * ((n * n - k : Nat) : ℝ) * r -
            (Nat.choose (n * n) k : ℝ) * (k + 1 : ℝ) * ((n - r : Nat) : ℝ)) *
            p ^ k * q ^ (n * n - (k + 1)) := by rw [← hchoose, hp_eq, hq_eq]
      _ = (Nat.choose (n * n) k : ℝ) * p ^ k * q ^ (n * n - (k + 1)) *
            (((n * n - k : Nat) : ℝ) * r - (k + 1 : ℝ) * ((n - r : Nat) : ℝ)) := by ring
  have hnat_ineq : (k + 1) * (n - r) ≤ (n * n - k) * r := by
    zify [le_of_lt hkn, hr]
    nlinarith
  have hdiff_nonneg : 0 ≤ ((n * n - k : Nat) : ℝ) * r - (k + 1 : ℝ) * ((n - r : Nat) : ℝ) := by
    have hreal : ((k + 1 : ℝ) * ((n - r : Nat) : ℝ)) ≤ ((n * n - k : Nat) : ℝ) * r := by
      exact_mod_cast hnat_ineq
    linarith
  have hprod_nn : 0 ≤ (k + 1 : ℝ) * (n : ℝ) *
      (binomProb (n * n) p (k + 1) - binomProb (n * n) p k) := by
    rw [hfactor]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_nonneg k))
      (pow_nonneg hq_nonneg _)) hdiff_nonneg
  have hkn_pos : (0 : ℝ) < (k + 1 : ℝ) * n := mul_pos (by positivity) hn_pos
  have hsub_nn : 0 ≤ binomProb (n * n) p (k + 1) - binomProb (n * n) p k :=
    nonneg_of_mul_nonneg_right hprod_nn hkn_pos
  linarith

private theorem binomProb_step_ge_of_ge {n r k : Nat} (hn : 1 ≤ n) (hr : r ≤ n)
    (hk_ge : r * n ≤ k) (hkn : k < n * n) :
    binomProb (n * n) ((r : ℝ) / n) (k + 1) ≤ binomProb (n * n) ((r : ℝ) / n) k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hchoose : (Nat.choose (n * n) k : ℝ) * ((n * n - k : Nat) : ℝ) =
      (Nat.choose (n * n) (k + 1) : ℝ) * (k + 1 : ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq (n * n) k).symm
  let p : ℝ := (r : ℝ) / n
  let q : ℝ := 1 - p
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q, p]
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hr
  have hp_nonneg : 0 ≤ p := div_nonneg (Nat.cast_nonneg r) hn_pos.le
  have hq_eq : (n : ℝ) * q = ((n - r : Nat) : ℝ) := by
    dsimp only [q, p]
    have hnr : ((n - r : Nat) : ℝ) = (n : ℝ) - r := Nat.cast_sub hr
    field_simp [hn_pos.ne']
    rw [hnr]
  have hp_eq : (n : ℝ) * p = r := by dsimp only [p]; field_simp [hn_pos.ne']
  have hpow_q : q ^ (n * n - k) = q * q ^ (n * n - (k + 1)) := by
    have hsub : n * n - k = (n * n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have hfactor : (k + 1 : ℝ) * (n : ℝ) *
      (binomProb (n * n) p k - binomProb (n * n) p (k + 1)) =
      (Nat.choose (n * n) k : ℝ) * p ^ k * q ^ (n * n - (k + 1)) *
        ((k + 1 : ℝ) * ((n - r : Nat) : ℝ) - ((n * n - k : Nat) : ℝ) * r) := by
    dsimp only [binomProb]
    rw [hpow_q, pow_succ p k]
    calc (k + 1 : ℝ) * (n : ℝ) *
          ((Nat.choose (n * n) k : ℝ) * p ^ k * (q * q ^ (n * n - (k + 1))) -
            (Nat.choose (n * n) (k + 1) : ℝ) * (p ^ k * p) * q ^ (n * n - (k + 1)))
        = ((Nat.choose (n * n) k : ℝ) * (k + 1 : ℝ) * ((n : ℝ) * q) -
            ((Nat.choose (n * n) (k + 1) : ℝ) * (k + 1 : ℝ)) * ((n : ℝ) * p)) *
            p ^ k * q ^ (n * n - (k + 1)) := by ring
      _ = ((Nat.choose (n * n) k : ℝ) * (k + 1 : ℝ) * ((n - r : Nat) : ℝ) -
            (Nat.choose (n * n) k : ℝ) * ((n * n - k : Nat) : ℝ) * r) *
            p ^ k * q ^ (n * n - (k + 1)) := by rw [← hchoose, hp_eq, hq_eq]
      _ = (Nat.choose (n * n) k : ℝ) * p ^ k * q ^ (n * n - (k + 1)) *
            ((k + 1 : ℝ) * ((n - r : Nat) : ℝ) - ((n * n - k : Nat) : ℝ) * r) := by ring
  have hnat_ineq : (n * n - k) * r ≤ (k + 1) * (n - r) := by
    zify [le_of_lt hkn, hr]
    nlinarith
  have hdiff_nonneg : 0 ≤ (k + 1 : ℝ) * ((n - r : Nat) : ℝ) - ((n * n - k : Nat) : ℝ) * r := by
    have hreal : ((n * n - k : Nat) : ℝ) * r ≤ (k + 1 : ℝ) * ((n - r : Nat) : ℝ) := by
      exact_mod_cast hnat_ineq
    linarith
  have hprod_nn : 0 ≤ (k + 1 : ℝ) * (n : ℝ) *
      (binomProb (n * n) p k - binomProb (n * n) p (k + 1)) := by
    rw [hfactor]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_nonneg k))
      (pow_nonneg hq_nonneg _)) hdiff_nonneg
  have hkn_pos : (0 : ℝ) < (k + 1 : ℝ) * n := mul_pos (by positivity) hn_pos
  have hsub_nn : 0 ≤ binomProb (n * n) p k - binomProb (n * n) p (k + 1) :=
    nonneg_of_mul_nonneg_right hprod_nn hkn_pos
  linarith

/-- Binomial unimodality: `k = r * n` maximizes `binomProb (n * n) (r / n) k` across all
`k ≤ n * n`. -/
theorem binomProb_mode_le {n r k : Nat} (hn : 1 ≤ n) (hr : r ≤ n) (hk : k ≤ n * n) :
    binomProb (n * n) ((r : ℝ) / n) k ≤ binomProb (n * n) ((r : ℝ) / n) (r * n) := by
  by_cases hle : k ≤ r * n
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hinc : ∀ m : Nat, k + m ≤ r * n →
        binomProb (n * n) ((r : ℝ) / n) k ≤ binomProb (n * n) ((r : ℝ) / n) (k + m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          have h1 := ih (by omega)
          have h2 := binomProb_step_le_of_lt hn hr (by omega : k + m < r * n)
          rw [Nat.add_assoc] at h2
          exact h1.trans h2
    have hres := hinc d (by omega)
    rwa [← hd] at hres
  · have hk_ge : r * n ≤ k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_ge
    have hdec : ∀ m : Nat, r * n + m ≤ n * n →
        binomProb (n * n) ((r : ℝ) / n) (r * n + m) ≤ binomProb (n * n) ((r : ℝ) / n) (r * n) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          have h1 := binomProb_step_ge_of_ge hn hr (by omega : r * n ≤ r * n + m)
            (by omega : r * n + m < n * n)
          have h2 := ih (by omega)
          rw [← Nat.add_assoc]
          exact h1.trans h2
    have hres := hdec d (by omega)
    rwa [← hd] at hres

/-- Mode lower bound: `binomProb (n * n) (r / n) (r * n) ≥ 1 / (n ^ 2 + 1)`. -/
theorem binomProb_mode_ge_inv {n r : Nat} (hn : 1 ≤ n) (hr : r ≤ n) :
    (1 : ℝ) / ((n : ℝ) ^ 2 + 1) ≤ binomProb (n * n) ((r : ℝ) / n) (r * n) := by
  have hsum : (1 : ℝ) = ∑ k ∈ Finset.range (n * n + 1), binomProb (n * n) ((r : ℝ) / n) k :=
    (binomProb_sum_eq_one (n * n) ((r : ℝ) / n)).symm
  have hle : ∑ k ∈ Finset.range (n * n + 1), binomProb (n * n) ((r : ℝ) / n) k ≤
      ((n * n + 1 : Nat) : ℝ) * binomProb (n * n) ((r : ℝ) / n) (r * n) := by
    calc ∑ k ∈ Finset.range (n * n + 1), binomProb (n * n) ((r : ℝ) / n) k
        ≤ ∑ _k ∈ Finset.range (n * n + 1), binomProb (n * n) ((r : ℝ) / n) (r * n) :=
          Finset.sum_le_sum fun k hk => binomProb_mode_le hn hr
            (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = ((n * n + 1 : Nat) : ℝ) * binomProb (n * n) ((r : ℝ) / n) (r * n) := by
          simp [Finset.sum_const]
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
  have hcast : ((n * n + 1 : Nat) : ℝ) = (n : ℝ) ^ 2 + 1 := by push_cast; ring
  rw [← hsum, hcast] at hle
  exact (div_le_iff₀' hpos).mpr hle

/-! ## Section 2: Exact Slice Conditioning & Rational MGF Chernoff Discrepancy Bound -/

/-- Total number of `1`-entries in `M : BoolMat n n`. -/
def matWeight {n : Nat} (M : BoolMat n n) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true).card

/-- Product Bernoulli(`p`) weight on `n × n` Boolean matrices. -/
noncomputable def bernWeight {n : Nat} (p : ℝ) (M : BoolMat n n) : ℝ :=
  ∏ e : Fin n × Fin n, if M e.1 e.2 then p else 1 - p

/-- `bernWeight` is nonnegative when `0 ≤ p ≤ 1`. -/
theorem bernWeight_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M : BoolMat n n) :
    0 ≤ bernWeight p M :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> linarith

/-- Equivalence between `BoolMat n n` and `Fin n × Fin n → Bool`. -/
def flatBoolEquiv (n : Nat) : BoolMat n n ≃ (Fin n × Fin n → Bool) where
  toFun := fun M p => M p.1 p.2
  invFun := fun f i j => f (i, j)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Product Bernoulli weight depends only on `matWeight M`:
`bernWeight p M = p ^ matWeight M * (1 - p) ^ (n * n - matWeight M)`. -/
theorem bernWeight_eq_pow {n : Nat} (p : ℝ) (M : BoolMat n n) :
    bernWeight p M = p ^ matWeight M * (1 - p) ^ (n * n - matWeight M) := by
  classical
  have hgen : ∀ T : Finset (Fin n × Fin n),
      (∏ e ∈ T, if M e.1 e.2 then p else 1 - p) =
        p ^ (T.filter fun e => M e.1 e.2 = true).card *
        (1 - p) ^ (T.card - (T.filter fun e => M e.1 e.2 = true).card) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.filter_insert, Finset.card_insert_of_notMem ha]
        have hle : (T.filter fun e => M e.1 e.2 = true).card ≤ T.card := Finset.card_filter_le _ _
        have hna : a ∉ T.filter fun e => M e.1 e.2 = true := fun h => ha (Finset.mem_filter.mp h).1
        by_cases hMa : M a.1 a.2 = true
        · simp only [hMa, ↓reduceIte, Finset.card_insert_of_notMem hna]
          have hsub : T.card + 1 - ((T.filter fun e => M e.1 e.2 = true).card + 1) =
              T.card - (T.filter fun e => M e.1 e.2 = true).card := by omega
          rw [hsub, pow_succ]
          ring
        · simp only [hMa, Bool.false_eq_true, ↓reduceIte]
          have hsub : T.card + 1 - (T.filter fun e => M e.1 e.2 = true).card =
              (T.card - (T.filter fun e => M e.1 e.2 = true).card) + 1 := by omega
          rw [hsub, pow_succ]
          ring
  simpa [bernWeight, matWeight] using hgen Finset.univ

/-- Equivalence between `{M : BoolMat n n | matWeight M = k}` and `k`-subsets of `Fin n × Fin n`. -/
noncomputable def weightSetEquiv (n k : Nat) :
    {M : BoolMat n n // matWeight M = k} ≃
      {S : Finset (Fin n × Fin n) //
        S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))} where
  toFun := fun M => ⟨Finset.univ.filter fun e => M.1 e.1 e.2 = true,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, M.2⟩⟩
  invFun := fun S => ⟨fun i j => decide ((i, j) ∈ S.1), by
    have hcard : (Finset.univ.filter fun e : Fin n × Fin n =>
        decide (e ∈ S.1) = true).card = S.1.card := by
      congr 1; ext e; simp
    rw [matWeight, hcard]
    exact (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv := fun M => by
    ext i j; simp
  right_inv := fun S => by
    ext e; simp

/-- Number of `n × n` Boolean matrices with exactly `k` ones is `Nat.choose (n * n) k`. -/
theorem card_matWeight_eq (n k : Nat) :
    (Finset.univ.filter fun M : BoolMat n n => matWeight M = k).card = Nat.choose (n * n) k := by
  classical
  have hnbij : (Finset.univ.filter fun M : BoolMat n n => matWeight M = k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).card := by
    refine Finset.card_nbij'
      (fun M => Finset.univ.filter fun e : Fin n × Fin n => M e.1 e.2 = true)
      (fun S i j => decide ((i, j) ∈ S)) ?_ ?_ ?_ ?_
    · intro M hM
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hM).2⟩
    · intro S hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcard : (Finset.univ.filter fun e : Fin n × Fin n =>
          decide (e ∈ S) = true).card = S.card := by
        congr 1; ext e; simp
      rw [matWeight, hcard]
      exact (Finset.mem_powersetCard.mp hS).2
    · intro M _; ext i j; simp
    · intro S _; ext e; simp
  rw [hnbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Exact slice conditioning bound: the number of `r * n`-weight matrices satisfying `E` is at
most `(n ^ 2 + 1) * C(n^2, rn) * ∑_{M : E M} bernWeight (r / n) M`. -/
theorem slice_conditioning_bound {n r : Nat} (hn : 1 ≤ n) (hr : r ≤ n)
    (E : BoolMat n n → Prop) [DecidablePred E] :
    ((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ) ≤
      ((n : ℝ) ^ 2 + 1) * (Nat.choose (n * n) (r * n) : ℝ) *
        ∑ M : BoolMat n n, if E M then bernWeight ((r : ℝ) / n) M else 0 := by
  classical
  let p : ℝ := (r : ℝ) / n
  let w0 : ℝ := p ^ (r * n) * (1 - p) ^ (n * n - r * n)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg n)
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hr)
  have hsum_ge : ((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ) *
      w0 ≤ ∑ M : BoolMat n n, if E M then bernWeight p M else 0 := by
    have hpt : ∀ M ∈ Finset.univ.filter (fun M : BoolMat n n => matWeight M = r * n ∧ E M),
        w0 = if E M then bernWeight p M else 0 := by
      intro M hM
      rcases Finset.mem_filter.mp hM with ⟨_, hwt, hEM⟩
      simp only [hEM, ↓reduceIte]
      dsimp only [w0]
      rw [bernWeight_eq_pow, hwt]
    calc ((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ) * w0
        = ∑ _M ∈ Finset.univ.filter (fun M : BoolMat n n => matWeight M = r * n ∧ E M), w0 := by
          simp [Finset.sum_const]
      _ = ∑ M ∈ Finset.univ.filter (fun M : BoolMat n n => matWeight M = r * n ∧ E M),
            if E M then bernWeight p M else 0 := Finset.sum_congr rfl hpt
      _ ≤ ∑ M : BoolMat n n, if E M then bernWeight p M else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun M _ _ => by
            split_ifs
            · exact bernWeight_nonneg hp0 hp1 M
            · exact le_rfl
  have hmode : (1 : ℝ) / ((n : ℝ) ^ 2 + 1) ≤ (Nat.choose (n * n) (r * n) : ℝ) * w0 := by
    simpa [binomProb, p, w0, mul_assoc] using binomProb_mode_ge_inv hn hr
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
  have h1_le : 1 ≤ ((n : ℝ) ^ 2 + 1) * ((Nat.choose (n * n) (r * n) : ℝ) * w0) := by
    have := mul_le_mul_of_nonneg_left hmode hn2_pos.le
    simpa [one_div, hn2_pos.ne'] using this
  have hcard_nn : (0 : ℝ) ≤ (Finset.univ.filter fun M : BoolMat n n =>
      matWeight M = r * n ∧ E M).card := Nat.cast_nonneg _
  calc ((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ)
      = ((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ) * 1 :=
        (mul_one _).symm
    _ ≤ ((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ) *
          (((n : ℝ) ^ 2 + 1) * ((Nat.choose (n * n) (r * n) : ℝ) * w0)) :=
        mul_le_mul_of_nonneg_left h1_le hcard_nn
    _ = ((n : ℝ) ^ 2 + 1) * (Nat.choose (n * n) (r * n) : ℝ) *
          (((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ) * w0) := by
        ring
    _ ≤ ((n : ℝ) ^ 2 + 1) * (Nat.choose (n * n) (r * n) : ℝ) *
          ∑ M : BoolMat n n, if E M then bernWeight p M else 0 :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Number of `1`-entries of `M` inside rectangle `A ×ˢ B`. -/
def rectCount {n : Nat} (M : BoolMat n n) (A B : Finset (Fin n)) : Nat :=
  ((A ×ˢ B).filter fun p => M p.1 p.2 = true).card

private theorem rectCount_cast_eq_sum {n : Nat} (M : BoolMat n n) (A B : Finset (Fin n)) :
    (rectCount M A B : ℝ) = ∑ e ∈ A ×ˢ B, if M e.1 e.2 then (1 : ℝ) else 0 := by
  dsimp only [rectCount]
  rw [Finset.sum_boole]

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hag ih' hs0 (ha0.trans hag)

private theorem bern_mgf_le {n r : Nat} (hn : 1 ≤ n) (hr : r ≤ n)
    (A B : Finset (Fin n)) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    let p : ℝ := (r : ℝ) / n
    ∑ M : BoolMat n n, bernWeight p M *
        Real.exp (t * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) ≤
      Real.exp (2 * (r : ℝ) * n * t ^ 2) := by
  classical
  intro p
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg n)
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hr)
  let R := A ×ˢ B
  have hR_card : (R.card : ℝ) = (A.card * B.card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]
  let g : Fin n × Fin n → Bool → ℝ := fun e b =>
    (if b then p else 1 - p) *
      (if e ∈ R then Real.exp (t * ((if b then (1 : ℝ) else 0) - p)) else 1)
  have hprod_eq : ∀ M : BoolMat n n,
      bernWeight p M * Real.exp (t * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) =
        ∏ e : Fin n × Fin n, g e (M e.1 e.2) := by
    intro M
    have hsum_R : t * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p) =
        ∑ e ∈ R, t * ((if M e.1 e.2 then (1 : ℝ) else 0) - p) := by
      rw [rectCount_cast_eq_sum, ← hR_card]
      have hcard_sum : (R.card : ℝ) * p = ∑ _e ∈ R, p := by simp [Finset.sum_const]
      rw [hcard_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hexp_prod : Real.exp (t * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) =
        ∏ e : Fin n × Fin n,
          if e ∈ R then Real.exp (t * ((if M e.1 e.2 then (1 : ℝ) else 0) - p)) else 1 := by
      rw [hsum_R, Real.exp_sum, ← Finset.prod_filter (p := fun e => e ∈ R)]
      congr 1
      ext e
      simp
    rw [hexp_prod]
    dsimp only [bernWeight, g]
    rw [← Finset.prod_mul_distrib]
  have hsum_equiv : (∑ M : BoolMat n n, ∏ e : Fin n × Fin n, g e (M e.1 e.2)) =
      ∑ f : Fin n × Fin n → Bool, ∏ e : Fin n × Fin n, g e (f e) :=
    Fintype.sum_equiv (flatBoolEquiv n) _ _ fun _ => rfl
  have hfactor : (∑ f : Fin n × Fin n → Bool, ∏ e : Fin n × Fin n, g e (f e)) =
      ∏ e : Fin n × Fin n, (g e false + g e true) := by
    rw [← Fintype.prod_sum g]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool, add_comm]
  have heach : ∀ e : Fin n × Fin n,
      g e false + g e true ≤ if e ∈ R then Real.exp (2 * p * t ^ 2) else 1 := by
    intro e
    by_cases heR : e ∈ R
    · simp only [g, heR, ↓reduceIte]
      have hexp_t := exp_le_one_add_two_sq ht
      have hlin : (1 - p) + p * Real.exp t ≤ Real.exp (p * t + 2 * p * t ^ 2) := by
        have h1 : (1 - p) + p * Real.exp t ≤ 1 + (p * t + 2 * p * t ^ 2) := by
          have := mul_le_mul_of_nonneg_left hexp_t hp0
          linarith
        exact h1.trans (add_comm (1 : ℝ) _ ▸ Real.add_one_le_exp _)
      have hfactor_e : (1 - p) * Real.exp (t * (0 - p)) + p * Real.exp (t * (1 - p)) =
          Real.exp (-(p * t)) * ((1 - p) + p * Real.exp t) := by
        have h0 : t * (0 - p) = -(p * t) := by ring
        have h1 : t * (1 - p) = -(p * t) + t := by ring
        rw [h0, h1, Real.exp_add]
        ring
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfactor_e]
      calc Real.exp (-(p * t)) * ((1 - p) + p * Real.exp t)
          ≤ Real.exp (-(p * t)) * Real.exp (p * t + 2 * p * t ^ 2) :=
            mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
        _ = Real.exp (2 * p * t ^ 2) := by rw [← Real.exp_add]; ring_nf
    · simp only [g, heR, ↓reduceIte, mul_one, Bool.false_eq_true, sub_add_cancel, le_rfl]
  have heach_nn : ∀ e : Fin n × Fin n, 0 ≤ g e false + g e true := fun e => by
    dsimp only [g]
    apply add_nonneg <;> apply mul_nonneg <;> first | linarith | split_ifs <;> positivity
  calc ∑ M : BoolMat n n, bernWeight p M *
        Real.exp (t * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p))
      = ∑ M : BoolMat n n, ∏ e : Fin n × Fin n, g e (M e.1 e.2) :=
        Finset.sum_congr rfl fun M _ => hprod_eq M
    _ = ∏ e : Fin n × Fin n, (g e false + g e true) := hsum_equiv.trans hfactor
    _ ≤ ∏ e : Fin n × Fin n, (if e ∈ R then Real.exp (2 * p * t ^ 2) else 1) :=
        prod_le_prod_nonneg Finset.univ _ _ (fun e _ => heach_nn e) (fun e _ => heach e)
    _ = Real.exp ((R.card : ℝ) * (2 * p * t ^ 2)) := by
        rw [← Finset.prod_filter (p := fun (e : Fin n × Fin n) => e ∈ R)]
        have hflt : (Finset.univ.filter fun e : Fin n × Fin n => e ∈ R) = R := by
          ext e; simp
        rw [hflt, Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp (2 * (r : ℝ) * n * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hRle : (R.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hnat : R.card ≤ n * n := by
            have := Finset.card_le_univ R
            simpa using this
          have hreal : (R.card : ℝ) ≤ ((n * n : Nat) : ℝ) := by exact_mod_cast hnat
          have hcast : ((n * n : Nat) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
          exact hreal.trans_eq hcast
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hr_nn : 0 ≤ 2 * p * t ^ 2 := by positivity
        calc (R.card : ℝ) * (2 * p * t ^ 2)
            ≤ (n : ℝ) ^ 2 * (2 * p * t ^ 2) := mul_le_mul_of_nonneg_right hRle hr_nn
          _ = 2 * (r : ℝ) * n * t ^ 2 := by
              dsimp only [p]; field_simp [hn_pos.ne']

/-- Unified upper and lower Bernoulli Chernoff tail for a rectangle `A ×ˢ B`. -/
theorem bern_chernoff_rect_abs_tail {n r : Nat} (hn : 1 ≤ n) (hr : r ≤ n)
    (A B : Finset (Fin n)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3 / 2) :
    let p : ℝ := (r : ℝ) / n
    ∑ M : BoolMat n n,
        (if ε * (r : ℝ) * n ≤ |(rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p|
         then bernWeight p M else 0) ≤
      2 * Real.exp (-(1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n) := by
  classical
  intro p
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg n)
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hr)
  let lam : ℝ := ε / 3
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; linarith
  have hlam_half : |lam| ≤ 1 / 2 := by
    rw [abs_of_nonneg hlam_nn]; dsimp only [lam]; linarith
  have hlam_neg_half : |-lam| ≤ 1 / 2 := by rwa [abs_neg]
  have hup : ∑ M : BoolMat n n,
      (if ε * (r : ℝ) * n ≤ (rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p
       then bernWeight p M else 0) ≤ Real.exp (-(1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n) := by
    have hpt : ∀ M : BoolMat n n,
        Real.exp (lam * (ε * (r : ℝ) * n)) *
          (if ε * (r : ℝ) * n ≤ (rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p
           then bernWeight p M else 0) ≤
        bernWeight p M *
          Real.exp (lam * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) := by
      intro M
      split_ifs with h
      · have hexp_le : Real.exp (lam * (ε * (r : ℝ) * n)) ≤
            Real.exp (lam * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam_nn)
        calc Real.exp (lam * (ε * (r : ℝ) * n)) * bernWeight p M
            = bernWeight p M * Real.exp (lam * (ε * (r : ℝ) * n)) := mul_comm _ _
          _ ≤ bernWeight p M *
                Real.exp (lam * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) :=
              mul_le_mul_of_nonneg_left hexp_le (bernWeight_nonneg hp0 hp1 M)
      · rw [mul_zero]
        exact mul_nonneg (bernWeight_nonneg hp0 hp1 M) (Real.exp_pos _).le
    have hsum : Real.exp (lam * (ε * (r : ℝ) * n)) *
        ∑ M : BoolMat n n, (if ε * (r : ℝ) * n ≤ (rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p
          then bernWeight p M else 0) ≤
        ∑ M : BoolMat n n, bernWeight p M *
          Real.exp (lam * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun M _ => hpt M
    have hmgf := bern_mgf_le hn hr A B hlam_half
    have hle := hsum.trans hmgf
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * (ε * (r : ℝ) * n)))).mpr hle
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    dsimp only [lam]
    ring
  have hlo : ∑ M : BoolMat n n,
      (if ε * (r : ℝ) * n ≤ (A.card * B.card : ℝ) * p - (rectCount M A B : ℝ)
       then bernWeight p M else 0) ≤ Real.exp (-(1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n) := by
    have hpt : ∀ M : BoolMat n n,
        Real.exp (lam * (ε * (r : ℝ) * n)) *
          (if ε * (r : ℝ) * n ≤ (A.card * B.card : ℝ) * p - (rectCount M A B : ℝ)
           then bernWeight p M else 0) ≤
        bernWeight p M *
          Real.exp ((-lam) * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) := by
      intro M
      split_ifs with h
      · have hineq : lam * (ε * (r : ℝ) * n) ≤
            (-lam) * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p) := by
          have heq : (-lam) * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p) =
              lam * ((A.card * B.card : ℝ) * p - (rectCount M A B : ℝ)) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left h hlam_nn
        have hexp_le := Real.exp_le_exp.mpr hineq
        calc Real.exp (lam * (ε * (r : ℝ) * n)) * bernWeight p M
            = bernWeight p M * Real.exp (lam * (ε * (r : ℝ) * n)) := mul_comm _ _
          _ ≤ bernWeight p M *
                Real.exp ((-lam) * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) :=
              mul_le_mul_of_nonneg_left hexp_le (bernWeight_nonneg hp0 hp1 M)
      · rw [mul_zero]
        exact mul_nonneg (bernWeight_nonneg hp0 hp1 M) (Real.exp_pos _).le
    have hsum : Real.exp (lam * (ε * (r : ℝ) * n)) *
        ∑ M : BoolMat n n, (if ε * (r : ℝ) * n ≤ (A.card * B.card : ℝ) * p - (rectCount M A B : ℝ)
          then bernWeight p M else 0) ≤
        ∑ M : BoolMat n n, bernWeight p M *
          Real.exp ((-lam) * ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun M _ => hpt M
    have hmgf := bern_mgf_le hn hr A B hlam_neg_half
    have hle := hsum.trans hmgf
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * (ε * (r : ℝ) * n)))).mpr hle
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    dsimp only [lam]
    ring
  have hsplit : ∑ M : BoolMat n n,
      (if ε * (r : ℝ) * n ≤ |(rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p|
       then bernWeight p M else 0) ≤
      (∑ M : BoolMat n n,
        (if ε * (r : ℝ) * n ≤ (rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p
         then bernWeight p M else 0)) +
      (∑ M : BoolMat n n,
        (if ε * (r : ℝ) * n ≤ (A.card * B.card : ℝ) * p - (rectCount M A B : ℝ)
         then bernWeight p M else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun M _ => ?_
    have hw_nn := bernWeight_nonneg hp0 hp1 M
    rcases le_total 0 ((rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      split_ifs with h1 h2
      · linarith
      · linarith
      · exact le_add_of_nonneg_right hw_nn
      · positivity
    · have habs : |(rectCount M A B : ℝ) - (A.card * B.card : ℝ) * p| =
          (A.card * B.card : ℝ) * p - (rectCount M A B : ℝ) := by
        rw [abs_of_nonpos hneg]; ring
      rw [habs]
      split_ifs with h1 h2
      · linarith
      · linarith
      · positivity
      · positivity
  linarith

/-- Non-uniform balanced input distribution on `Fin n × Fin n` assigning total mass `1 / 2` to
`1`-entries and `1 / 2` to `0`-entries of `M` when `matWeight M = r * n` (`1 ≤ r`, `r < n`). -/
noncomputable def rnInputDist {n r : Nat} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrn : r < n)
    (M : BoolMat n n) (hwt : matWeight M = r * n) : InputDist (Fin n × Fin n) where
  prob := fun p => if M p.1 p.2 then 1 / (2 * (r : ℝ) * n) else 1 / (2 * ((n - r : Nat) : ℝ) * n)
  nonneg := fun p => by split_ifs <;> positivity
  sum_one := by
    classical
    let M1 := Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true
    let M0 := Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = false
    have hdisj : Disjoint M1 M0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    have hunion : M1 ∪ M0 = Finset.univ := by
      ext p; simp only [M1, M0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases M p.1 p.2 <;> simp
    have hM1_card : M1.card = r * n := hwt
    have hM0_card : M0.card = (n - r) * n := by
      have htot : M1.card + M0.card = n * n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]
      have hrle : r ≤ n := hrn.le
      calc M0.card
          = n * n - r * n := by omega
        _ = (n - r) * n := (Nat.sub_mul n r n).symm
    have hsum1 : ∑ p ∈ M1, (if M p.1 p.2 then 1 / (2 * (r : ℝ) * n) else
        1 / (2 * ((n - r : Nat) : ℝ) * n)) = 1 / 2 := by
      have hpt : ∀ p ∈ M1, (if M p.1 p.2 then 1 / (2 * (r : ℝ) * n) else
          1 / (2 * ((n - r : Nat) : ℝ) * n)) = 1 / (2 * (r : ℝ) * n) := fun p hp => by
        simp [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hM1_card]
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [nsmul_eq_mul, Nat.cast_mul]
      field_simp [hr_pos.ne', hn_pos.ne']
    have hsum0 : ∑ p ∈ M0, (if M p.1 p.2 then 1 / (2 * (r : ℝ) * n) else
        1 / (2 * ((n - r : Nat) : ℝ) * n)) = 1 / 2 := by
      have hpt : ∀ p ∈ M0, (if M p.1 p.2 then 1 / (2 * (r : ℝ) * n) else
          1 / (2 * ((n - r : Nat) : ℝ) * n)) = 1 / (2 * ((n - r : Nat) : ℝ) * n) := fun p hp => by
        simp [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hM0_card]
      have hnr_pos : (0 : ℝ) < ((n - r : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [nsmul_eq_mul, Nat.cast_mul]
      field_simp [hnr_pos.ne', hn_pos.ne']
    rw [← hunion, Finset.sum_union hdisj, hsum1, hsum0]
    norm_num

/-- **Discrepancy Identity with `r ≤ n / 2` Guard:**
When `2 * r ≤ n`, `rectDisc (rnInputDist ...) M A B < ε` follows whenever
`|(rectCount M A B : ℝ) - (A.card * B.card : ℝ) * ((r : ℝ) / n)| < ε * (r : ℝ) * n`. -/
theorem rectDisc_lt_of_rectCount_dev_lt {n r : Nat} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ n)
    (M : BoolMat n n) (hwt : matWeight M = r * n) (A B : Finset (Fin n)) {ε : ℝ}
    (hdev : |(rectCount M A B : ℝ) - (A.card * B.card : ℝ) * ((r : ℝ) / n)| < ε * (r : ℝ) * n) :
    rectDisc (rnInputDist hn hr1 (by omega) M hwt) M A B < ε := by
  classical
  let μ := rnInputDist hn hr1 (by omega) M hwt
  rw [rectDisc_eq_abs_sub]
  let k := rectCount M A B
  have hk_sum : ∑ i ∈ A, ∑ j ∈ B, (if M i j = true then μ.prob (i, j) else 0) =
      (k : ℝ) / (2 * (r : ℝ) * n) := by
    have h1 : ∀ i ∈ A, ∑ j ∈ B, (if M i j = true then μ.prob (i, j) else 0) =
        ∑ j ∈ B, (if M i j = true then 1 / (2 * (r : ℝ) * n) else 0) := fun i _ =>
      Finset.sum_congr rfl fun j _ => by
        by_cases hM : M i j = true <;> simp [μ, rnInputDist, hM]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
    have hboole : ∑ p ∈ A ×ˢ B, (if M p.1 p.2 = true then (1 : ℝ) / (2 * (r : ℝ) * n) else 0) =
        (k : ℝ) * (1 / (2 * (r : ℝ) * n)) := by
      rw [← Finset.sum_filter (p := fun (p : Fin n × Fin n) => M p.1 p.2 = true)]
      simp [k, rectCount, Finset.sum_const]
    rw [hboole, mul_one_div]
  have hk0_sum : ∑ i ∈ A, ∑ j ∈ B, (if M i j = false then μ.prob (i, j) else 0) =
      ((A.card * B.card - k : Nat) : ℝ) / (2 * ((n - r : Nat) : ℝ) * n) := by
    have h1 : ∀ i ∈ A, ∑ j ∈ B, (if M i j = false then μ.prob (i, j) else 0) =
        ∑ j ∈ B, (if M i j = false then 1 / (2 * ((n - r : Nat) : ℝ) * n) else 0) := fun i _ =>
      Finset.sum_congr rfl fun j _ => by
        by_cases hM : M i j = true
        · simp [hM]
        · have hMf : M i j = false := Bool.eq_false_iff.mpr hM
          simp [μ, rnInputDist, hMf]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
    have hcard0 : ((A ×ˢ B).filter fun p => M p.1 p.2 = false).card = A.card * B.card - k := by
      have hdisj : Disjoint ((A ×ˢ B).filter fun p => M p.1 p.2 = true)
          ((A ×ˢ B).filter fun p => M p.1 p.2 = false) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
      have hunion : ((A ×ˢ B).filter fun p => M p.1 p.2 = true) ∪
          ((A ×ˢ B).filter fun p => M p.1 p.2 = false) = A ×ˢ B := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          by_cases hM : M p.1 p.2 = true
          · exact Or.inl ⟨hp, hM⟩
          · exact Or.inr ⟨hp, Bool.eq_false_iff.mpr hM⟩
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product] at htot
      change k + ((A ×ˢ B).filter fun p => M p.1 p.2 = false).card = A.card * B.card at htot
      omega
    rw [← Finset.sum_filter (p := fun (p : Fin n × Fin n) => M p.1 p.2 = false)]
    simp [hcard0, Finset.sum_const, div_eq_mul_inv]
  rw [hk0_sum, hk_sum]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hnr_pos : (0 : ℝ) < ((n - r : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkle : k ≤ A.card * B.card := by
    calc k = ((A ×ˢ B).filter fun p => M p.1 p.2 = true).card := rfl
      _ ≤ (A ×ˢ B).card := Finset.card_filter_le _ _
      _ = A.card * B.card := Finset.card_product A B
  have hcast_sub : ((A.card * B.card - k : Nat) : ℝ) = (A.card * B.card : ℝ) - k := by
    rw [Nat.cast_sub hkle, Nat.cast_mul]
  have hcast_nr : ((n - r : Nat) : ℝ) = (n : ℝ) - r := Nat.cast_sub (by omega)
  have hdiff_eq : ((A.card * B.card - k : Nat) : ℝ) / (2 * ((n - r : Nat) : ℝ) * n) -
      (k : ℝ) / (2 * (r : ℝ) * n) =
      ((A.card * B.card : ℝ) * ((r : ℝ) / n) - k) / (2 * (r : ℝ) * ((n - r : Nat) : ℝ)) := by
    rw [hcast_sub]
    field_simp [hn_pos.ne', hr_pos.ne', hnr_pos.ne']
    rw [hcast_nr]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (by positivity : 0 < 2 * (r : ℝ) * ((n - r : Nat) : ℝ))]
  have hdenom : (r : ℝ) * n ≤ 2 * (r : ℝ) * ((n - r : Nat) : ℝ) := by
    have hnat : r * n ≤ 2 * r * (n - r) := by
      have : n ≤ 2 * (n - r) := by omega
      calc r * n ≤ r * (2 * (n - r)) := Nat.mul_le_mul_left r this
        _ = 2 * r * (n - r) := by ring
    exact_mod_cast hnat
  have hnum : |(A.card * B.card : ℝ) * ((r : ℝ) / n) - k| < ε * (r : ℝ) * n := by
    rwa [abs_sub_comm]
  calc |(A.card * B.card : ℝ) * ((r : ℝ) / n) - k| / (2 * (r : ℝ) * ((n - r : Nat) : ℝ))
      < (ε * (r : ℝ) * n) / (2 * (r : ℝ) * ((n - r : Nat) : ℝ)) :=
        div_lt_div_of_pos_right hnum (by positivity)
    _ ≤ (ε * (r : ℝ) * n) / ((r : ℝ) * n) := by
        have hε_nn : 0 ≤ ε * (r : ℝ) * n := by
          have h0 : (0 : ℝ) ≤ |(k : ℝ) - (A.card * B.card : ℝ) * ((r : ℝ) / n)| := abs_nonneg _
          linarith
        exact div_le_div_of_nonneg_left hε_nn (by positivity) hdenom
    _ = ε := by field_simp [hr_pos.ne', hn_pos.ne']

private theorem six_mul_sq_add_one_lt_pow_five (n : Nat) (hn : 1 ≤ n) :
    6 * (n ^ 2 + 1) < 2 ^ (5 * n) := by
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm; decide
      · have ih' := ih (by omega)
        have h32 : 2 ^ (5 * (m + 1)) = 32 * 2 ^ (5 * m) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        rw [h32]
        nlinarith

/-- **Discrepancy Bad-Event Union Bound (`bad_disc_count_lt`):**
For `1 ≤ n`, `10 ≤ w`, `r = 2 ^ (3 * w)`, `2 * r ≤ n`, strictly fewer than `1 / 3` of all
`r * n`-weight `n × n` matrices violate `∀ A B, rectDisc (rnInputDist ...) M A B < 1 / (3 * 2 ^ w)`. -/
theorem bad_disc_count_lt {n w : Nat} (hn : 1 ≤ n) (hw : 10 ≤ w)
    (hr2 : 2 * 2 ^ (3 * w) ≤ n) :
    let r := 2 ^ (3 * w)
    3 * (Finset.univ.filter fun M : BoolMat n n =>
      ∃ hwt : matWeight M = r * n,
        ¬ ∀ (A B : Finset (Fin n)),
          rectDisc (rnInputDist hn Nat.one_le_two_pow (by omega) M hwt) M A B <
            1 / (3 * (2 : ℝ) ^ w)).card <
      Nat.choose (n * n) (r * n) := by
  classical
  intro r
  let ε : ℝ := 1 / (3 * (2 : ℝ) ^ w)
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 3 / 2 := by
    have h1 : (1 : ℝ) ≤ 3 * (2 : ℝ) ^ w := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
      linarith
    have : ε ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith
  let E : BoolMat n n → Prop := fun M =>
    ∃ A B : Finset (Fin n),
      ε * (r : ℝ) * n ≤ |(rectCount M A B : ℝ) - (A.card * B.card : ℝ) * ((r : ℝ) / n)|
  have hsub_card : (Finset.univ.filter fun M : BoolMat n n =>
      ∃ hwt : matWeight M = r * n,
        ¬ ∀ (A B : Finset (Fin n)),
          rectDisc (rnInputDist hn Nat.one_le_two_pow (by omega) M hwt) M A B < ε).card ≤
      (Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card := by
    refine Finset.card_le_card fun M hM => ?_
    obtain ⟨hwt, hbad⟩ := (Finset.mem_filter.mp hM).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, hwt, ?_⟩
    push Not at hbad
    obtain ⟨A, B, hdisc⟩ := hbad
    refine ⟨A, B, ?_⟩
    by_contra hlt
    exact not_lt_of_ge hdisc (rectDisc_lt_of_rectCount_dev_lt hn Nat.one_le_two_pow hr2 M hwt A B
      (lt_of_not_ge hlt))
  have hr_le : r ≤ n := by omega
  have hslice := slice_conditioning_bound hn hr_le E
  have hsum_E : ∑ M : BoolMat n n, (if E M then bernWeight ((r : ℝ) / n) M else 0) ≤
      ∑ p : Finset (Fin n) × Finset (Fin n),
        ∑ M : BoolMat n n,
          if ε * (r : ℝ) * n ≤ |(rectCount M p.1 p.2 : ℝ) -
              (p.1.card * p.2.card : ℝ) * ((r : ℝ) / n)|
          then bernWeight ((r : ℝ) / n) M else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun M _ => ?_
    have hw_nn := bernWeight_nonneg (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg n))
      ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hr_le)) M
    by_cases hEM : E M
    · obtain ⟨A, B, hAB⟩ := hEM
      have hEM' : E M := ⟨A, B, hAB⟩
      have hge : ∀ p : Finset (Fin n) × Finset (Fin n),
          0 ≤ if ε * (r : ℝ) * n ≤ |(rectCount M p.1 p.2 : ℝ) -
              (p.1.card * p.2.card : ℝ) * ((r : ℝ) / n)|
            then bernWeight ((r : ℝ) / n) M else 0 := by
        intro p
        by_cases hp : ε * (r : ℝ) * n ≤ |(rectCount M p.1 p.2 : ℝ) -
            (p.1.card * p.2.card : ℝ) * ((r : ℝ) / n)|
        · simp [hp, hw_nn]
        · simp [hp]
      have hsingle := Finset.single_le_sum (fun p _ => hge p) (Finset.mem_univ (A, B))
      simp only [hEM', ↓reduceIte]
      have hAB' : (if ε * (r : ℝ) * n ≤ |(rectCount M A B : ℝ) -
            (A.card * B.card : ℝ) * ((r : ℝ) / n)|
          then bernWeight ((r : ℝ) / n) M else 0) = bernWeight ((r : ℝ) / n) M := by
        simp [hAB]
      exact hAB'.symm.trans_le hsingle
    · simp only [hEM, ↓reduceIte]
      refine Finset.sum_nonneg fun p _ => ?_
      by_cases hp : ε * (r : ℝ) * n ≤ |(rectCount M p.1 p.2 : ℝ) -
          (p.1.card * p.2.card : ℝ) * ((r : ℝ) / n)|
      · simp [hp, hw_nn]
      · simp [hp]
  have hexp_bound : 2 * Real.exp (-(1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n) ≤
      2 * (1 / 2 : ℝ) ^ (7 * n) := by
    have hr_val : (r : ℝ) = (2 : ℝ) ^ (3 * w) := by push_cast [r]; rfl
    have hident : (1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n = ((2 : ℝ) ^ w / 81) * n := by
      dsimp only [ε]
      have hmul : (2 : ℝ) ^ (3 * w) = ((2 : ℝ) ^ w) ^ 3 := by rw [← pow_mul, mul_comm 3 w]
      rw [hr_val, hmul]
      have h2ne : (2 : ℝ) ^ w ≠ 0 := (pow_pos (by norm_num) w).ne'
      field_simp [h2ne]
      ring
    have h2w : (7 * 81 : ℝ) ≤ (2 : ℝ) ^ w := by
      have hnat : 7 * 81 ≤ 2 ^ w :=
        le_trans (by decide : 7 * 81 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hw)
      exact_mod_cast hnat
    have h7n : (7 : ℝ) * n ≤ (1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n := by
      rw [hident]
      have hdiv : (7 : ℝ) ≤ (2 : ℝ) ^ w / 81 := (le_div_iff₀ (by norm_num)).mpr h2w
      exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg n)
    have hexp_le : Real.exp (-(1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n) ≤
        Real.exp (-(7 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have hfloor : 7 * n ≤ Nat.floor (7 * (n : ℝ)) := by
      have heq : 7 * (n : ℝ) = ((7 * n : Nat) : ℝ) := by push_cast; ring
      rw [heq, Nat.floor_natCast]
    have h49 : Real.exp (-(7 * (n : ℝ))) ≤ (4 / 9 : ℝ) ^ (7 * n) := by
      refine (exp_neg_le_four_ninths_floor (by positivity)).trans ?_
      have heq : Nat.floor (7 * (n : ℝ)) = 7 * n := by
        have : 7 * (n : ℝ) = ((7 * n : Nat) : ℝ) := by push_cast; ring
        rw [this, Nat.floor_natCast]
      rw [heq]
    have hhalf : (4 / 9 : ℝ) ^ (7 * n) ≤ (1 / 2 : ℝ) ^ (7 * n) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (7 * n)
    linarith
  have hpairs_card : ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).card : ℝ) =
      (2 : ℝ) ^ (2 * n) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rw [← pow_add, show n + n = 2 * n by omega]
  have htot_sum : ∑ M : BoolMat n n, (if E M then bernWeight ((r : ℝ) / n) M else 0) ≤
      (2 : ℝ) ^ (2 * n) * (2 * (1 / 2 : ℝ) ^ (7 * n)) := by
    calc ∑ M : BoolMat n n, (if E M then bernWeight ((r : ℝ) / n) M else 0)
        ≤ ∑ p : Finset (Fin n) × Finset (Fin n),
            2 * Real.exp (-(1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n) :=
          hsum_E.trans (Finset.sum_le_sum fun p _ =>
            bern_chernoff_rect_abs_tail hn hr_le p.1 p.2 hε0 hε1)
      _ = ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).card : ℝ) *
            (2 * Real.exp (-(1 / 9 : ℝ) * ε ^ 2 * (r : ℝ) * n)) := by
          simp [Finset.sum_const]
      _ ≤ (2 : ℝ) ^ (2 * n) * (2 * (1 / 2 : ℝ) ^ (7 * n)) := by
          rw [hpairs_card]
          exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
  have hchoose_pos : (0 : ℝ) < (Nat.choose (n * n) (r * n) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith))
  have h6_lt : (6 : ℝ) * ((n : ℝ) ^ 2 + 1) < (2 : ℝ) ^ (5 * n) := by
    exact_mod_cast six_mul_sq_add_one_lt_pow_five n hn
  have hfactor_lt : (3 : ℝ) * ((n : ℝ) ^ 2 + 1) * ((2 : ℝ) ^ (2 * n) * (2 * (1 / 2 : ℝ) ^ (7 * n))) < 1 := by
    have hpow_eq : (2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ (7 * n) = 1 / (2 : ℝ) ^ (5 * n) := by
      have h7 : (7 * n) = 2 * n + 5 * n := by omega
      rw [h7, pow_add, one_div_pow, one_div_pow]
      field_simp
    calc (3 : ℝ) * ((n : ℝ) ^ 2 + 1) * ((2 : ℝ) ^ (2 * n) * (2 * (1 / 2 : ℝ) ^ (7 * n)))
        = (6 * ((n : ℝ) ^ 2 + 1)) * ((2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ (7 * n)) := by ring
      _ = (6 * ((n : ℝ) ^ 2 + 1)) / (2 : ℝ) ^ (5 * n) := by rw [hpow_eq, mul_one_div]
      _ < 1 := (div_lt_one (by positivity)).mpr h6_lt
  have hreal_lt : (3 : ℝ) * ((Finset.univ.filter fun M : BoolMat n n =>
      ∃ hwt : matWeight M = r * n,
        ¬ ∀ (A B : Finset (Fin n)),
          rectDisc (rnInputDist hn Nat.one_le_two_pow (by omega) M hwt) M A B < ε).card : ℝ) <
      (Nat.choose (n * n) (r * n) : ℝ) := by
    have hsub_real : ((Finset.univ.filter fun M : BoolMat n n =>
        ∃ hwt : matWeight M = r * n,
          ¬ ∀ (A B : Finset (Fin n)),
            rectDisc (rnInputDist hn Nat.one_le_two_pow (by omega) M hwt) M A B < ε).card : ℝ) ≤
        ((Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n ∧ E M).card : ℝ) := by
      exact_mod_cast hsub_card
    calc (3 : ℝ) * _ ≤ (3 : ℝ) * ((Finset.univ.filter fun M : BoolMat n n =>
          matWeight M = r * n ∧ E M).card : ℝ) := by linarith
      _ ≤ (3 : ℝ) * (((n : ℝ) ^ 2 + 1) * (Nat.choose (n * n) (r * n) : ℝ) *
            ∑ M : BoolMat n n, if E M then bernWeight ((r : ℝ) / n) M else 0) := by linarith
      _ ≤ (3 : ℝ) * (((n : ℝ) ^ 2 + 1) * (Nat.choose (n * n) (r * n) : ℝ) *
            ((2 : ℝ) ^ (2 * n) * (2 * (1 / 2 : ℝ) ^ (7 * n)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left htot_sum (by positivity)
      _ = (Nat.choose (n * n) (r * n) : ℝ) *
            ((3 : ℝ) * ((n : ℝ) ^ 2 + 1) * ((2 : ℝ) ^ (2 * n) * (2 * (1 / 2 : ℝ) ^ (7 * n)))) := by
          ring
      _ < (Nat.choose (n * n) (r * n) : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hfactor_lt hchoose_pos
      _ = (Nat.choose (n * n) (r * n) : ℝ) := mul_one _
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  exact hreal_lt

/-! ## Section 3: Factorial-Free `5`-Ones-Per-Row/Column Union Bound -/

/-- Factorial-free binomial upper bound `Nat.choose n k ≤ n ^ k`. -/
theorem choose_le_pow (n k : Nat) : Nat.choose n k ≤ n ^ k := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hkpos : 1 ≤ k.factorial := Nat.factorial_pos k
  calc Nat.choose n k
      ≤ k.factorial * Nat.choose n k := Nat.le_mul_of_pos_left _ hkpos
    _ ≤ n ^ k := h

/-- Factorial-free falling-ratio inequality:
`Nat.choose (N - k) (M - k) * N ^ k ≤ Nat.choose N M * M ^ k` whenever `k ≤ M ≤ N`. -/
theorem choose_sub_ratio_le (N M k : Nat) (hkM : k ≤ M) (hMN : M ≤ N) :
    Nat.choose (N - k) (M - k) * N ^ k ≤ Nat.choose N M * M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkM' : k ≤ M := by omega
      have hih := ih hkM'
      have hMk : 1 ≤ M - k := by omega
      have hNk : 1 ≤ N - k := by omega
      have hstep : Nat.choose (N - (k + 1)) (M - (k + 1)) * (N - k) =
          Nat.choose (N - k) (M - k) * (M - k) := by
        let n' := N - (k + 1)
        let m' := M - (k + 1)
        have h1 : N - k = n' + 1 := by omega
        have h2 : M - k = m' + 1 := by omega
        have hmn' : m' ≤ n' := by omega
        have hrec := Nat.choose_succ_right_eq n' m'
        have hpas := Nat.choose_succ_succ n' m'
        rw [h1, h2]
        have hsplit : n'.choose m' * (n' + 1) = n'.choose m' * (n' - m') + n'.choose m' * (m' + 1) := by
          have : n' + 1 = (n' - m') + (m' + 1) := by omega
          conv_lhs => rw [this, mul_add]
        have hpas2 : (n' + 1).choose (m' + 1) * (m' + 1) =
            n'.choose (m' + 1) * (m' + 1) + n'.choose m' * (m' + 1) := by
          rw [hpas, add_comm (n'.choose m'), add_mul]
        linarith
      have hratio : Nat.choose (N - (k + 1)) (M - (k + 1)) * N ≤
          Nat.choose (N - k) (M - k) * M := by
        have hN_pos : 0 < N - k := hNk
        apply Nat.le_of_mul_le_mul_left _ hN_pos
        calc (N - k) * (Nat.choose (N - (k + 1)) (M - (k + 1)) * N)
            = (Nat.choose (N - (k + 1)) (M - (k + 1)) * (N - k)) * N := by ring
          _ = (Nat.choose (N - k) (M - k) * (M - k)) * N := by rw [hstep]
          _ = Nat.choose (N - k) (M - k) * ((M - k) * N) := by ring
          _ ≤ Nat.choose (N - k) (M - k) * ((N - k) * M) := by
              apply Nat.mul_le_mul_left
              have hkN : k ≤ N := hkM'.trans hMN
              zify [hkM', hkN]
              nlinarith
          _ = (N - k) * (Nat.choose (N - k) (M - k) * M) := by ring
      calc Nat.choose (N - (k + 1)) (M - (k + 1)) * N ^ (k + 1)
          = (Nat.choose (N - (k + 1)) (M - (k + 1)) * N) * N ^ k := by
              rw [Nat.pow_succ']; ring
        _ ≤ (Nat.choose (N - k) (M - k) * M) * N ^ k := Nat.mul_le_mul_right _ hratio
        _ = (Nat.choose (N - k) (M - k) * N ^ k) * M := by ring
        _ ≤ (Nat.choose N M * M ^ k) * M := Nat.mul_le_mul_right _ hih
        _ = Nat.choose N M * M ^ (k + 1) := by rw [Nat.pow_succ]; ring

private theorem fiveOnes_row_arith {n r a b : Nat} (hn : 256 ≤ n) (hr100 : r ^ 100 ≤ n)
    (ha5 : 5 ≤ a) (hb : b ^ 2 ≤ n) :
    3 * n * (n ^ (2 * a) * b ^ (5 * a) * (r * n) ^ (5 * a)) < (n * n) ^ (5 * a) := by
  have hn_pos : 0 < n := by omega
  have hpow_eq : (n * n) ^ (5 * a) = n ^ (7 * a) * n ^ (3 * a) := by
    calc (n * n) ^ (5 * a)
        = (n ^ 2) ^ (5 * a) := by ring
      _ = n ^ (10 * a) := by rw [← Nat.pow_mul]; ring_nf
      _ = n ^ (7 * a + 3 * a) := by ring_nf
      _ = n ^ (7 * a) * n ^ (3 * a) := Nat.pow_add n (7 * a) (3 * a)
  have hlhs_eq : 3 * n * (n ^ (2 * a) * b ^ (5 * a) * (r * n) ^ (5 * a)) =
      (3 * n * b ^ (5 * a) * r ^ (5 * a)) * n ^ (7 * a) := by
    calc 3 * n * (n ^ (2 * a) * b ^ (5 * a) * (r * n) ^ (5 * a))
        = 3 * n * b ^ (5 * a) * r ^ (5 * a) * (n ^ (2 * a) * n ^ (5 * a)) := by
          rw [Nat.mul_pow]; ring
      _ = (3 * n * b ^ (5 * a) * r ^ (5 * a)) * n ^ (7 * a) := by
          rw [← Nat.pow_add, show 2 * a + 5 * a = 7 * a by omega]
  rw [hpow_eq, hlhs_eq, mul_comm (n ^ (7 * a)) (n ^ (3 * a))]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos hn_pos)
  suffices hsq : (3 * n * b ^ (5 * a) * r ^ (5 * a)) ^ 2 < (n ^ (3 * a)) ^ 2 by
    by_contra hge
    have hge' : n ^ (3 * a) ≤ 3 * n * b ^ (5 * a) * r ^ (5 * a) := by omega
    have := Nat.pow_le_pow_left hge' 2
    omega
  have hb_pow : (b ^ (5 * a)) ^ 2 ≤ n ^ (5 * a) := by
    calc (b ^ (5 * a)) ^ 2 = (b ^ 2) ^ (5 * a) := by rw [← Nat.pow_mul, Nat.mul_comm (5 * a) 2, Nat.pow_mul]
      _ ≤ n ^ (5 * a) := Nat.pow_le_pow_left hb (5 * a)
  have hr50 : 9 * r ^ 50 < n := by
    suffices hsq2 : (9 * r ^ 50) ^ 2 < n ^ 2 by
      by_contra hge
      have hge' : n ≤ 9 * r ^ 50 := by omega
      have := Nat.pow_le_pow_left hge' 2
      omega
    have hr100' : (r ^ 50) ^ 2 = r ^ 100 := by rw [← Nat.pow_mul]
    calc (9 * r ^ 50) ^ 2 = 81 * (r ^ 50) ^ 2 := by ring
      _ = 81 * r ^ 100 := by rw [hr100']
      _ ≤ 81 * n := Nat.mul_le_mul_left 81 hr100
      _ < n * n := by nlinarith
      _ = n ^ 2 := by ring
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha5
  have hr10 : r ^ 10 ≤ n := by
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      exact le_trans (Nat.pow_le_pow_right hr1 (by decide : 10 ≤ 100)) hr100
  have hra : 9 * n ^ 2 * r ^ (10 * a) < n ^ a := by
    have hr_base : 9 * n ^ 2 * r ^ 50 < n ^ 5 := by
      calc 9 * n ^ 2 * r ^ 50
          = n ^ 2 * (9 * r ^ 50) := by ring
        _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_left hr50 (Nat.pow_pos hn_pos)
        _ = n ^ 3 := by ring
        _ ≤ n ^ 5 := Nat.pow_le_pow_right hn_pos (by decide)
    calc 9 * n ^ 2 * r ^ (10 * a)
        = (9 * n ^ 2 * r ^ 50) * (r ^ 10) ^ d := by
          rw [hd, Nat.mul_add, Nat.pow_add, ← Nat.pow_mul]; ring
      _ ≤ (9 * n ^ 2 * r ^ 50) * n ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr10 d)
      _ < n ^ 5 * n ^ d := Nat.mul_lt_mul_of_pos_right hr_base (Nat.pow_pos hn_pos)
      _ = n ^ a := by rw [← Nat.pow_add, ← hd]
  calc (3 * n * b ^ (5 * a) * r ^ (5 * a)) ^ 2
      = 9 * n ^ 2 * (b ^ (5 * a)) ^ 2 * r ^ (10 * a) := by
          rw [mul_pow, mul_pow, mul_pow, ← Nat.pow_mul]; ring
    _ ≤ 9 * n ^ 2 * n ^ (5 * a) * r ^ (10 * a) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ hb_pow
    _ = (9 * n ^ 2 * r ^ (10 * a)) * n ^ (5 * a) := by ring
    _ < n ^ a * n ^ (5 * a) := Nat.mul_lt_mul_of_pos_right hra (Nat.pow_pos hn_pos)
    _ = (n ^ (3 * a)) ^ 2 := by
          rw [← Nat.pow_add, ← Nat.pow_mul]; ring_nf

private noncomputable def rowBadSets (n r a b : Nat) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
    ∃ A B : Finset (Fin n), A.card = a ∧ B.card = b ∧
      ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card

private noncomputable def colBadSets (n r a b : Nat) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
    ∃ A B : Finset (Fin n), A.card = a ∧ B.card = b ∧
      ∀ j ∈ B, 5 ≤ (A.filter fun i => (i, j) ∈ S).card

private theorem powerset_ext_card_le {n k p : Nat} (P : Finset (Fin n × Fin n))
    (hP : P.card = p) (hpk : p ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter fun S => P ⊆ S).card ≤
      Nat.choose (n * n - p) (k - p) := by
  classical
  let T : Finset (Finset (Fin n × Fin n)) :=
    (Finset.univ \ P).powersetCard (k - p)
  have hcard_up : (Finset.univ \ P).card = n * n - p := by
    have h1 := Finset.card_union_of_disjoint (disjoint_sdiff_self_left : Disjoint (Finset.univ \ P) P)
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at h1
    omega
  have hT_card : T.card = Nat.choose (n * n - p) (k - p) := by
    rw [Finset.card_powersetCard, hcard_up]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun S => S \ P) ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSk, hPS⟩
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hSk).2
    have hsp : (S \ P).card = k - p := by
      have h1 := Finset.card_union_of_disjoint (disjoint_sdiff_self_left : Disjoint (S \ P) P)
      rw [Finset.sdiff_union_of_subset hPS] at h1
      omega
    refine Finset.mem_powersetCard.mpr ⟨?_, hsp⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨_, hxP⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxP⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    have hPS₁ : P ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
    have hPS₂ : P ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
    calc S₁ = (S₁ \ P) ∪ P := (Finset.sdiff_union_of_subset hPS₁).symm
      _ = (S₂ \ P) ∪ P := by rw [heq]
      _ = S₂ := Finset.sdiff_union_of_subset hPS₂

private theorem rowBadFor_card_le {n r a b : Nat} (hr5a : 5 * a ≤ r * n)
    (A B : Finset (Fin n)) (hA : A.card = a) (hB : B.card = b) :
    ((Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
      ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card).card ≤
      b ^ (5 * a) * Nat.choose (n * n - 5 * a) (r * n - 5 * a) := by
  classical
  let eA : Fin a ≃ ↑A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let GoodG : Finset (Fin a → Fin 5 → ↑B) :=
    Finset.univ.filter fun g => ∀ k, Function.Injective (g k)
  let edges : (Fin a → Fin 5 → ↑B) → Finset (Fin n × Fin n) := fun g =>
    Finset.univ.image fun p : Fin a × Fin 5 => ((eA p.1).1, (g p.1 p.2).1)
  have hedge_card : ∀ g ∈ GoodG, (edges g).card = 5 * a := by
    intro g hg
    have hinj_g : ∀ k, Function.Injective (g k) := (Finset.mem_filter.mp hg).2
    have hinj : Function.Injective (fun p : Fin a × Fin 5 => ((eA p.1).1, (g p.1 p.2).1)) := by
      intro p₁ p₂ hp
      have hp1 : (eA p₁.1).1 = (eA p₂.1).1 := congrArg Prod.fst hp
      have hfst : p₁.1 = p₂.1 := eA.injective (Subtype.val_injective hp1)
      have hp2 : (g p₁.1 p₁.2).1 = (g p₂.1 p₂.2).1 := congrArg Prod.snd hp
      rw [← hfst] at hp2
      have hsnd : p₁.2 = p₂.2 := (hinj_g p₁.1) (Subtype.val_injective hp2)
      exact Prod.ext hfst hsnd
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hGood_card : GoodG.card ≤ b ^ (5 * a) := by
    calc GoodG.card
        ≤ (Finset.univ : Finset (Fin a → Fin 5 → ↑B)).card := Finset.card_filter_le _ _
      _ = Fintype.card (Fin a → Fin 5 → ↑B) := Finset.card_univ
      _ = (b ^ 5) ^ a := by simp [hB]
      _ = b ^ (5 * a) := by rw [← Nat.pow_mul, Nat.mul_comm 5 a]
  have hsub : ((Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
      ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card) ⊆
      GoodG.biUnion fun g =>
        (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
          edges g ⊆ S := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSr, hrows⟩
    have hT : ∀ k : Fin a, ∃ T : Finset (Fin n),
        T ⊆ (B.filter fun j => ((eA k).1, j) ∈ S) ∧ T.card = 5 := fun k =>
      Finset.exists_subset_card_eq (hrows (eA k).1 (eA k).2)
    choose T hTsub hTcard using hT
    let eT : ∀ k : Fin a, Fin 5 ≃ ↑(T k) := fun k =>
      (Fintype.equivFinOfCardEq (by simp [hTcard k])).symm
    let g : Fin a → Fin 5 → ↑B := fun k m =>
      ⟨(eT k m).1, Finset.mem_of_mem_filter _ (hTsub k (eT k m).2)⟩
    have hg_inj : ∀ k, Function.Injective (g k) := by
      intro k m₁ m₂ hm
      have hv : (eT k m₁).1 = (eT k m₂).1 := congrArg (fun x : ↑B => x.1) hm
      exact (eT k).injective (Subtype.val_injective hv)
    have hg_mem : g ∈ GoodG := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_inj⟩
    refine Finset.mem_biUnion.mpr ⟨g, hg_mem, Finset.mem_filter.mpr ⟨hSr, ?_⟩⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    have hmem : (eT p.1 p.2).1 ∈ B.filter fun j => ((eA p.1).1, j) ∈ S :=
      hTsub p.1 (eT p.1 p.2).2
    exact (Finset.mem_filter.mp hmem).2
  calc ((Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
        ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card).card
      ≤ (GoodG.biUnion fun g =>
          (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
            edges g ⊆ S).card := Finset.card_le_card hsub
    _ ≤ ∑ g ∈ GoodG, ((Finset.powersetCard (r * n)
          (Finset.univ : Finset (Fin n × Fin n))).filter fun S => edges g ⊆ S).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ GoodG, Nat.choose (n * n - 5 * a) (r * n - 5 * a) :=
        Finset.sum_le_sum fun g hg => powerset_ext_card_le (edges g) (hedge_card g hg) hr5a
    _ = GoodG.card * Nat.choose (n * n - 5 * a) (r * n - 5 * a) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ b ^ (5 * a) * Nat.choose (n * n - 5 * a) (r * n - 5 * a) :=
        Nat.mul_le_mul_right _ hGood_card

private theorem rowBadSets_card_le {n r a b : Nat} (hn : 256 ≤ n) (hr5 : 5 ≤ r)
    (hrn : r ≤ n) (hr100 : r ^ 100 ≤ n) (hba : b ≤ a) (ha5 : 5 ≤ a)
    (ha_sqrt : a ≤ Nat.sqrt n) (hb_sqrt : b ≤ Nat.sqrt n) :
    3 * n * (rowBadSets n r a b).card < Nat.choose (n * n) (r * n) := by
  classical
  have ha_le : a ≤ n := ha_sqrt.trans (Nat.sqrt_le_self n)
  have hr5a : 5 * a ≤ r * n := Nat.mul_le_mul hr5 ha_le
  have hrnn : r * n ≤ n * n := Nat.mul_le_mul_right n hrn
  let U := (Finset.univ : Finset (Fin n)).powersetCard a
  let V := (Finset.univ : Finset (Fin n)).powersetCard b
  have hsub : rowBadSets n r a b ⊆ U.biUnion fun A => V.biUnion fun B =>
      (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
        ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSr, A, B, hAc, hBc, hrows⟩
    refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩,
      Finset.mem_filter.mpr ⟨hSr, hrows⟩⟩
  have hcard_bad : (rowBadSets n r a b).card ≤
      Nat.choose n a * Nat.choose n b * b ^ (5 * a) *
        Nat.choose (n * n - 5 * a) (r * n - 5 * a) := by
    calc (rowBadSets n r a b).card
        ≤ (U.biUnion fun A => V.biUnion fun B =>
            (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
              ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ A ∈ U, (V.biUnion fun B =>
            (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
              ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ A ∈ U, ∑ B ∈ V,
            ((Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).filter fun S =>
              ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ U, ∑ _B ∈ V, b ^ (5 * a) * Nat.choose (n * n - 5 * a) (r * n - 5 * a) := by
          refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun B hB => ?_
          exact rowBadFor_card_le hr5a A B (Finset.mem_powersetCard.mp hA).2
            (Finset.mem_powersetCard.mp hB).2
      _ = U.card * (V.card * (b ^ (5 * a) * Nat.choose (n * n - 5 * a) (r * n - 5 * a))) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose n a * Nat.choose n b * b ^ (5 * a) *
            Nat.choose (n * n - 5 * a) (r * n - 5 * a) := by
          simp only [U, V, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring
  have hch_ab : Nat.choose n a * Nat.choose n b ≤ n ^ (2 * a) := by
    calc Nat.choose n a * Nat.choose n b
        ≤ n ^ a * n ^ b := Nat.mul_le_mul (choose_le_pow n a) (choose_le_pow n b)
      _ = n ^ (a + b) := (Nat.pow_add n a b).symm
      _ ≤ n ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have hratio := choose_sub_ratio_le (n * n) (r * n) (5 * a) hr5a hrnn
  have hb2 : b ^ 2 ≤ n := by
    calc b ^ 2 = b * b := by ring
      _ ≤ n := Nat.le_sqrt.mp hb_sqrt
  have harith := fiveOnes_row_arith hn hr100 ha5 hb2
  have hch_pos : 0 < Nat.choose (n * n) (r * n) := Nat.choose_pos hrnn
  have hnn_pos : 0 < (n * n) ^ (5 * a) := Nat.pow_pos (by nlinarith)
  have hmul_lt : 3 * n * (rowBadSets n r a b).card * (n * n) ^ (5 * a) <
      Nat.choose (n * n) (r * n) * (n * n) ^ (5 * a) := by
    calc 3 * n * (rowBadSets n r a b).card * (n * n) ^ (5 * a)
        ≤ 3 * n * (n ^ (2 * a) * b ^ (5 * a) *
            Nat.choose (n * n - 5 * a) (r * n - 5 * a)) * (n * n) ^ (5 * a) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          calc (rowBadSets n r a b).card
              ≤ Nat.choose n a * Nat.choose n b * b ^ (5 * a) *
                  Nat.choose (n * n - 5 * a) (r * n - 5 * a) := hcard_bad
            _ ≤ n ^ (2 * a) * b ^ (5 * a) * Nat.choose (n * n - 5 * a) (r * n - 5 * a) := by
                apply Nat.mul_le_mul_right
                exact Nat.mul_le_mul_right _ hch_ab
      _ = 3 * n * (n ^ (2 * a) * b ^ (5 * a)) *
            (Nat.choose (n * n - 5 * a) (r * n - 5 * a) * (n * n) ^ (5 * a)) := by ring
      _ ≤ 3 * n * (n ^ (2 * a) * b ^ (5 * a)) *
            (Nat.choose (n * n) (r * n) * (r * n) ^ (5 * a)) := by
          exact Nat.mul_le_mul_left _ hratio
      _ = (3 * n * (n ^ (2 * a) * b ^ (5 * a) * (r * n) ^ (5 * a))) *
            Nat.choose (n * n) (r * n) := by ring
      _ < (n * n) ^ (5 * a) * Nat.choose (n * n) (r * n) :=
          Nat.mul_lt_mul_of_pos_right harith hch_pos
      _ = Nat.choose (n * n) (r * n) * (n * n) ^ (5 * a) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

private theorem colBadSets_card_le {n r a b : Nat} (hn : 256 ≤ n) (hr5 : 5 ≤ r)
    (hrn : r ≤ n) (hr100 : r ^ 100 ≤ n) (hab : a ≤ b) (hb5 : 5 ≤ b)
    (ha_sqrt : a ≤ Nat.sqrt n) (hb_sqrt : b ≤ Nat.sqrt n) :
    3 * n * (colBadSets n r a b).card < Nat.choose (n * n) (r * n) := by
  classical
  have hswap_inj : Function.Injective (@Prod.swap (Fin n) (Fin n)) := fun p₁ p₂ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hle : (colBadSets n r a b).card ≤ (rowBadSets n r b a).card := by
    refine Finset.card_le_card_of_injOn (fun S => S.image Prod.swap) ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSr, A, B, hAc, hBc, hcols⟩
      rcases Finset.mem_powersetCard.mp hSr with ⟨_, hSc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        B, A, hBc, hAc, ?_⟩
      · rw [Finset.card_image_of_injective S hswap_inj, hSc]
      · intro j hj
        have hfeq : (A.filter fun i => (j, i) ∈ S.image Prod.swap) =
            (A.filter fun i => (i, j) ∈ S) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
          constructor
          · rintro ⟨hiA, a', b', hab', hp⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨hiA, hab'⟩
          · rintro ⟨hiA, hij⟩
            exact ⟨hiA, i, j, hij, rfl⟩
        rw [hfeq]
        exact hcols j hj
    · intro S₁ _ S₂ _ heq
      ext p
      have hmem := Finset.ext_iff.mp heq p.swap
      simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk] at hmem
      constructor
      · intro hp
        have h1 : ∃ a b, (a, b) ∈ S₁ ∧ (b, a) = (p.2, p.1) := ⟨p.1, p.2, hp, rfl⟩
        obtain ⟨a, b, hab, hpeq⟩ := hmem.mp h1
        have hpa : a = p.1 := congrArg Prod.snd hpeq
        have hpb : b = p.2 := congrArg Prod.fst hpeq
        rwa [hpa, hpb] at hab
      · intro hp
        have h2 : ∃ a b, (a, b) ∈ S₂ ∧ (b, a) = (p.2, p.1) := ⟨p.1, p.2, hp, rfl⟩
        obtain ⟨a, b, hab, hpeq⟩ := hmem.mpr h2
        have hpa : a = p.1 := congrArg Prod.snd hpeq
        have hpb : b = p.2 := congrArg Prod.fst hpeq
        rwa [hpa, hpb] at hab
  have hrow := rowBadSets_card_le hn hr5 hrn hr100 hab hb5 hb_sqrt ha_sqrt
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (3 * n) hle) hrow

section
open Classical in
/-- **Row/Column `5`-Ones Bad-Event Union Bound (`bad_fiveOnes_count_lt`):**
For `256 ≤ n`, `5 ≤ r`, `r ≤ n`, `r ^ 100 ≤ n`, strictly fewer than `1 / 3` of all
`r * n`-weight `n × n` matrices contain a non-sparse-peelable `(≤ √n) × (≤ √n)` submatrix. -/
theorem bad_fiveOnes_count_lt {n r : Nat} (hn : 256 ≤ n) (hr5 : 5 ≤ r)
    (hrn : r ≤ n) (hr100 : r ^ 100 ≤ n) :
    3 * (Finset.univ.filter fun M : BoolMat n n =>
      matWeight M = r * n ∧
      ∃ (a b : Nat) (F : BoolMat a b),
        a ≤ Nat.sqrt n ∧ b ≤ Nat.sqrt n ∧ F.IsSubmatrix M ∧ ¬ IsSparsePeelable F).card <
      Nat.choose (n * n) (r * n) := by
  let BadM := Finset.univ.filter fun M : BoolMat n n =>
    matWeight M = r * n ∧
    ∃ (a b : Nat) (F : BoolMat a b),
      a ≤ Nat.sqrt n ∧ b ≤ Nat.sqrt n ∧ F.IsSubmatrix M ∧ ¬ IsSparsePeelable F
  let rng := (Finset.range (Nat.sqrt n + 1)).filter fun x => 5 ≤ x
  let pairs := rng ×ˢ rng
  let pairSets : Nat × Nat → Finset (Finset (Fin n × Fin n)) := fun p =>
    if p.2 ≤ p.1 then rowBadSets n r p.1 p.2 else colBadSets n r p.1 p.2
  have hbad_le : BadM.card ≤ (pairs.biUnion pairSets).card := by
    refine Finset.card_le_card_of_injOn
      (fun M => Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true) ?_ ?_
    · intro M hM
      rcases (Finset.mem_filter.mp hM).2 with ⟨hwt, a, b, F, ha_sq, hb_sq, ⟨rx, ry, hrx, hry, hF⟩, hnsp⟩
      dsimp only [IsSparsePeelable] at hnsp
      push Not at hnsp
      obtain ⟨U, V, hUne, hVne, hrow5, hcol5⟩ := hnsp
      let A := U.image rx
      let B := V.image ry
      have hA_card : A.card = U.card := Finset.card_image_of_injective U hrx
      have hB_card : B.card = V.card := Finset.card_image_of_injective V hry
      have hA_sq : A.card ≤ Nat.sqrt n := hA_card.symm ▸ (Finset.card_le_univ U).trans (by simpa using ha_sq)
      have hB_sq : B.card ≤ Nat.sqrt n := hB_card.symm ▸ (Finset.card_le_univ V).trans (by simpa using hb_sq)
      let S := Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true
      have hS_pow : S ∈ Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hwt⟩
      have hrows_S : ∀ i ∈ A, 5 ≤ (B.filter fun j => (i, j) ∈ S).card := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
        have hu5 : 5 ≤ (V.filter fun v => F u v = true).card := hrow5 u hu
        have hinj : Function.Injective ry := hry
        calc 5 ≤ (V.filter fun v => F u v = true).card := hu5
          _ = ((V.filter fun v => F u v = true).image ry).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (B.filter fun j => (rx u, j) ∈ S).card := by
              refine Finset.card_le_card fun j hj => ?_
              rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
              rcases Finset.mem_filter.mp hv with ⟨hvV, hFuv⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ry hvV, ?_⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rwa [← hF u v]
      have hcols_S : ∀ j ∈ B, 5 ≤ (A.filter fun i => (i, j) ∈ S).card := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
        have hv5 : 5 ≤ (U.filter fun u => F u v = true).card := hcol5 v hv
        have hinj : Function.Injective rx := hrx
        calc 5 ≤ (U.filter fun u => F u v = true).card := hv5
          _ = ((U.filter fun u => F u v = true).image rx).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (A.filter fun i => (i, ry v) ∈ S).card := by
              refine Finset.card_le_card fun i hi => ?_
              rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
              rcases Finset.mem_filter.mp hu with ⟨huU, hFuv⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem rx huU, ?_⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rwa [← hF u v]
      have hA5 : 5 ≤ A.card := by
        obtain ⟨j₀, hj₀⟩ := hVne
        have h1 := hcols_S (ry j₀) (Finset.mem_image_of_mem ry hj₀)
        exact h1.trans (Finset.card_filter_le A _)
      have hB5 : 5 ≤ B.card := by
        obtain ⟨i₀, hi₀⟩ := hUne
        have h1 := hrows_S (rx i₀) (Finset.mem_image_of_mem rx hi₀)
        exact h1.trans (Finset.card_filter_le B _)
      have hp_mem : (A.card, B.card) ∈ pairs :=
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hA5⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hB5⟩⟩
      refine Finset.mem_biUnion.mpr ⟨(A.card, B.card), hp_mem, ?_⟩
      dsimp only [pairSets]
      by_cases hba : B.card ≤ A.card
      · simp only [hba, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hS_pow, A, B, rfl, rfl, hrows_S⟩
      · simp only [hba, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hS_pow, A, B, rfl, rfl, hcols_S⟩
    · intro M₁ _ M₂ _ heq
      ext i j
      have hm := Finset.ext_iff.mp heq (i, j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      cases h1 : M₁ i j <;> cases h2 : M₂ i j <;> simp [h1, h2] at hm ⊢
  have h16_sq : 16 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have h5_mem : (5, 5) ∈ pairs :=
    Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩⟩
  have hpairs_pos : 0 < pairs.card := Finset.card_pos.mpr ⟨(5, 5), h5_mem⟩
  have hrng_le : rng.card ≤ Nat.sqrt n := by
    have hsub_pos : rng ⊆ (Finset.range (Nat.sqrt n + 1)).filter fun x => 1 ≤ x := by
      intro x hx
      have hfx := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hfx.1, by omega⟩
    have h1 : ((Finset.range (Nat.sqrt n + 1)).filter fun x => 1 ≤ x).card = Nat.sqrt n := by
      have heq : ((Finset.range (Nat.sqrt n + 1)).filter fun x => 1 ≤ x) =
          (Finset.range (Nat.sqrt n + 1)).erase 0 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]; omega
      rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
      omega
    exact (Finset.card_le_card hsub_pos).trans_eq h1
  have hpairs_le : pairs.card ≤ n := by
    calc pairs.card = rng.card * rng.card := Finset.card_product rng rng
      _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hrng_le hrng_le
      _ ≤ n := Nat.sqrt_le n
  have hterm_lt : ∀ p ∈ pairs, 3 * n * (pairSets p).card < Nat.choose (n * n) (r * n) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have ha5 : 5 ≤ p.1 := (Finset.mem_filter.mp hp1).2
    have hb5 : 5 ≤ p.2 := (Finset.mem_filter.mp hp2).2
    have ha_sq : p.1 ≤ Nat.sqrt n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp1).1)
    have hb_sq : p.2 ≤ Nat.sqrt n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp2).1)
    dsimp only [pairSets]
    by_cases hba : p.2 ≤ p.1
    · simp only [hba, ↓reduceIte]
      exact rowBadSets_card_le hn hr5 hrn hr100 hba ha5 ha_sq hb_sq
    · simp only [hba, ↓reduceIte]
      exact colBadSets_card_le hn hr5 hrn hr100 (by omega) hb5 ha_sq hb_sq
  have hsum_lt : 3 * n * BadM.card < n * Nat.choose (n * n) (r * n) := by
    calc 3 * n * BadM.card
        ≤ 3 * n * (pairs.biUnion pairSets).card := Nat.mul_le_mul_left _ hbad_le
      _ ≤ 3 * n * ∑ p ∈ pairs, (pairSets p).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ pairs, 3 * n * (pairSets p).card := Finset.mul_sum _ _ _
      _ < ∑ _p ∈ pairs, Nat.choose (n * n) (r * n) :=
          Finset.sum_lt_sum_of_nonempty ⟨(5, 5), h5_mem⟩ hterm_lt
      _ = pairs.card * Nat.choose (n * n) (r * n) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ n * Nat.choose (n * n) (r * n) := Nat.mul_le_mul_right _ hpairs_le
  have hmul_eq : n * (3 * BadM.card) = 3 * n * BadM.card := by ring
  rw [← hmul_eq] at hsum_lt
  exact Nat.lt_of_mul_lt_mul_left hsum_lt
end

/-! ## Section 4: `Theorem 3.1`, `Theorem 1.2`, Closure Speed, & Gap Refutation -/

/-- **Fixed-`n` Existence of `R(M) = w` Matrix with Sparse `(≤ √n) × (≤ √n)` Submatrices:**
When `256 ≤ n`, `10 ≤ w`, and `1000 * w ≤ Nat.log 2 n`, there exists `M : BoolMat n n` with
`randCCThird M = w` such that every `a × b` submatrix `F` (`a, b ≤ √n`) is `IsSparsePeelable`. -/
theorem hhh21_existence_fixed_n {n w : Nat} (hn : 256 ≤ n) (hw : 10 ≤ w)
    (hwlog : 1000 * w ≤ Nat.log 2 n) :
    ∃ M : BoolMat n n,
      randCCThird M = w ∧
      ∀ {a b : Nat} (F : BoolMat a b),
        a ≤ Nat.sqrt n → b ≤ Nat.sqrt n → F.IsSubmatrix M → IsSparsePeelable F := by
  classical
  let r := 2 ^ (3 * w)
  have hr1 : 1 ≤ r := Nat.one_le_two_pow
  have hr5 : 5 ≤ r := by
    have : 2 ^ 30 ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 5 ≤ 2 ^ 30 := by decide
    omega
  have hr100 : r ^ 100 ≤ n := by
    calc r ^ 100
        = 2 ^ (300 * w) := by dsimp only [r]; rw [← Nat.pow_mul]; ring_nf
      _ ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hr2 : 2 * r ≤ n := by
    have hr2_sq : 2 * r ≤ r ^ 2 := by
      have : 2 ≤ r := by omega
      calc 2 * r ≤ r * r := Nat.mul_le_mul_right r this
        _ = r ^ 2 := by ring
    have hr2_100 : r ^ 2 ≤ r ^ 100 := Nat.pow_le_pow_right hr1 (by decide)
    omega
  have hrn : r ≤ n := by omega
  have hrn_lt : r < n := by omega
  have hdisc := bad_disc_count_lt (by omega : 1 ≤ n) hw hr2
  have hfive := bad_fiveOnes_count_lt hn hr5 hrn hr100
  let AllM := Finset.univ.filter fun M : BoolMat n n => matWeight M = r * n
  let BadDisc := Finset.univ.filter fun M : BoolMat n n =>
    ∃ hwt : matWeight M = r * n,
      ¬ ∀ (A B : Finset (Fin n)),
        rectDisc (rnInputDist (by omega : 1 ≤ n) hr1 hrn_lt M hwt) M A B <
          1 / (3 * (2 : ℝ) ^ w)
  let BadFive := Finset.univ.filter fun M : BoolMat n n =>
    matWeight M = r * n ∧
    ∃ (a b : Nat) (F : BoolMat a b),
      a ≤ Nat.sqrt n ∧ b ≤ Nat.sqrt n ∧ F.IsSubmatrix M ∧ ¬ IsSparsePeelable F
  have hAll_eq : AllM.card = Nat.choose (n * n) (r * n) := by
    have heq : AllM.card = (Finset.powersetCard (r * n) (Finset.univ : Finset (Fin n × Fin n))).card := by
      refine Finset.card_nbij'
        (fun M => Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 = true)
        (fun S i j => decide ((i, j) ∈ S)) ?_ ?_ ?_ ?_
      · intro M hM
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hM).2⟩
      · intro S hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [matWeight]
        have hSc := (Finset.mem_powersetCard.mp hS).2
        rw [← hSc]
        congr 1
        ext p
        simp
      · intro M _
        ext i j
        simp
      · intro S _
        ext p
        simp
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hAll_pos : 0 < AllM.card := by
    rw [hAll_eq]
    exact Nat.choose_pos (by nlinarith)
  have hex : ∃ M₀ ∈ AllM, M₀ ∉ BadDisc ∧ M₀ ∉ BadFive := by
    by_contra hnone
    push Not at hnone
    have hsub : AllM ⊆ BadDisc ∪ BadFive := by
      intro M hM
      by_cases hd : M ∈ BadDisc
      · exact Finset.mem_union_left _ hd
      · exact Finset.mem_union_right _ (hnone M hM hd)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le BadDisc BadFive)
    have h3 : 3 * AllM.card ≤ 3 * BadDisc.card + 3 * BadFive.card := by omega
    rw [hAll_eq] at h3 hAll_pos
    change 3 * BadDisc.card < Nat.choose (n * n) (r * n) at hdisc
    change 3 * BadFive.card < Nat.choose (n * n) (r * n) at hfive
    omega
  obtain ⟨M₀, hM₀_mem, hM₀_notD, hM₀_notF⟩ := hex
  have hwt₀ : matWeight M₀ = r * n := (Finset.mem_filter.mp hM₀_mem).2
  let μ := rnInputDist (by omega : 1 ≤ n) hr1 hrn_lt M₀ hwt₀
  have hdisc_lt : ∀ (A B : Finset (Fin n)), rectDisc μ M₀ A B < 1 / (3 * (2 : ℝ) ^ w) := by
    intro A B
    by_contra hbad
    exact hM₀_notD (Finset.mem_filter.mpr ⟨Finset.mem_univ M₀, hwt₀, fun h => hbad (h A B)⟩)
  let D : ℝ := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).sup'
    Finset.univ_nonempty fun p => rectDisc μ M₀ p.1 p.2
  have hD_le : ∀ (A B : Finset (Fin n)), rectDisc μ M₀ A B ≤ D := fun A B =>
    Finset.le_sup' (fun p : Finset (Fin n) × Finset (Fin n) => rectDisc μ M₀ p.1 p.2)
      (Finset.mem_univ (A, B))
  have hD_lt : D < 1 / (3 * (2 : ℝ) ^ w) :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun p _ => hdisc_lt p.1 p.2
  have h3D_lt : 3 * (2 : ℝ) ^ w * D < 1 := by
    have hpos : (0 : ℝ) < 3 * (2 : ℝ) ^ w := by positivity
    calc 3 * (2 : ℝ) ^ w * D
        < 3 * (2 : ℝ) ^ w * (1 / (3 * (2 : ℝ) ^ w)) := mul_lt_mul_of_pos_left hD_lt hpos
      _ = 1 := by field_simp
  have hw_lt : w < randCCThird M₀ := lt_randCCThird_of_rectDisc_lt M₀ μ D w hD_le h3D_lt
  obtain ⟨k, _, hk⟩ := row_zeroing_discrete_ivt M₀ w (by omega) hw_lt.le
  refine ⟨zeroRowsPrefix M₀ k, hk, fun {a b} F ha_sq hb_sq hsub => ?_⟩
  obtain ⟨rx, ry, hrx, hry, hF⟩ := hsub
  let F₀ : BoolMat a b := fun i j => M₀ (rx i) (ry j)
  have hF₀_sub : F₀.IsSubmatrix M₀ := ⟨rx, ry, hrx, hry, fun _ _ => rfl⟩
  have hF₀_sp : IsSparsePeelable F₀ := by
    by_contra hnsp
    exact hM₀_notF (Finset.mem_filter.mpr
      ⟨Finset.mem_univ M₀, hwt₀, a, b, F₀, ha_sq, hb_sq, hF₀_sub, hnsp⟩)
  refine isSparsePeelable_of_le (fun i j hij => ?_) hF₀_sp
  exact zeroRowsPrefix_le M₀ k (rx i) (ry j) (hF i j ▸ hij)

/-- **Factorial-Speed Closure Bound (`|cl(M)_n| ≤ 2^{2^{49} n log₂ n}`):**
If `M k = 0` for `k < N₀` and every `(≤ √k) × (≤ √k)` submatrix of `M k` (`k ≥ N₀`) has
randomized communication complexity `≤ 41`, then `closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)`
for all `n ≥ 2`. -/
theorem closureCard_le_of_sqrt_submatrix_41 (M : MatSeq) (N₀ : Nat)
    (hzero : ∀ k < N₀, M k = fun _ _ => false)
    (h41 : ∀ k ≥ N₀, ∀ {a b : Nat} (F : BoolMat a b),
      a ≤ Nat.sqrt k → b ≤ Nat.sqrt k → F.IsSubmatrix (M k) → randCCThird F ≤ 41) :
    ∀ n ≥ 2, closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n) := by
  classical
  intro n hn2
  have hn1 : 1 ≤ n := by omega
  have hlog1 : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr (by omega)
  let S₁ : Finset (BoolMat n n) := Finset.univ.filter fun F => randCCThird F ≤ 41
  let decode : Fin (n * n) × (Fin n → Fin (n * n)) × (Fin n → Fin (n * n)) → BoolMat n n :=
    fun ⟨k, rx, ry⟩ i j =>
      if h : (rx i).val < k.val ∧ (ry j).val < k.val then
        M k.val ⟨(rx i).val, h.1⟩ ⟨(ry j).val, h.2⟩
      else false
  let S₂ : Finset (BoolMat n n) := Finset.univ.image decode
  have hcov : (Finset.univ.filter fun F : BoolMat n n => InClosure M F) ⊆ S₁ ∪ S₂ := by
    intro F hF
    obtain ⟨k, hsub⟩ := (Finset.mem_filter.mp hF).2
    by_cases hkN : k < N₀
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, ?_⟩)
      obtain ⟨rx, ry, _, _, hFr⟩ := hsub
      have hFz : F = fun _ _ => false := by
        ext i j
        rw [hFr i j, hzero k hkN]
      rw [hFz, randCCThird_zero_mat]
      decide
    · have hkN' : N₀ ≤ k := by omega
      by_cases hkn : n * n ≤ k
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, ?_⟩)
        have hsq : n ≤ Nat.sqrt k := Nat.le_sqrt.mpr hkn
        exact h41 k hkN' F hsq hsq hsub
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        have hklt : k < n * n := by omega
        obtain ⟨rx, ry, _, _, hFr⟩ := hsub
        let k' : Fin (n * n) := ⟨k, hklt⟩
        let rx' : Fin n → Fin (n * n) := fun i => ⟨(rx i).val, (rx i).isLt.trans hklt⟩
        let ry' : Fin n → Fin (n * n) := fun j => ⟨(ry j).val, (ry j).isLt.trans hklt⟩
        refine ⟨(k', rx', ry'), Finset.mem_univ _, ?_⟩
        ext i j
        dsimp only [decode]
        have hi : (rx' i).val < k'.val := (rx i).isLt
        have hj : (ry' j).val < k'.val := (ry j).isLt
        simp only [hi, hj, and_self, ↓reduceDIte]
        exact (hFr i j).symm
  have hS₁ : S₁.card ≤ 2 ^ (2 ^ 48 * n * Nat.log 2 n) := by
    have hprop := prop2_3_randCC_matrix_count_le n 41
    have hexp : (n + 2) * 2 ^ 41 * (36 * Nat.log 2 n + 19) ≤ 2 ^ 48 * n * Nat.log 2 n := by
      have hn2n : n + 2 ≤ 2 * n := by omega
      have hlog36 : 36 * Nat.log 2 n + 19 ≤ 55 * Nat.log 2 n := by omega
      calc (n + 2) * 2 ^ 41 * (36 * Nat.log 2 n + 19)
          ≤ (2 * n) * 2 ^ 41 * (55 * Nat.log 2 n) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hn2n) hlog36
        _ = 110 * 2 ^ 41 * n * Nat.log 2 n := by ring
        _ ≤ 2 ^ 7 * 2 ^ 41 * n * Nat.log 2 n := by nlinarith
        _ = 2 ^ 48 * n * Nat.log 2 n := by
            have h248 : 2 ^ 7 * 2 ^ 41 = 2 ^ 48 := by decide
            rw [h248]
    exact hprop.trans (Nat.pow_le_pow_right (by decide) hexp)
  have hS₂ : S₂.card ≤ 2 ^ (2 ^ 48 * n * Nat.log 2 n) := by
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hn_le : n ≤ 2 ^ (2 * Nat.log 2 n) :=
      le_trans hn_lt.le (Nat.pow_le_pow_right (by decide) (by omega))
    have hnn_le : n * n ≤ 2 ^ (4 * Nat.log 2 n) := by
      calc n * n
          ≤ 2 ^ (2 * Nat.log 2 n) * 2 ^ (2 * Nat.log 2 n) := Nat.mul_le_mul hn_le hn_le
        _ = 2 ^ (4 * Nat.log 2 n) := by rw [← Nat.pow_add]; ring_nf
    have hexp2 : 12 * n * Nat.log 2 n ≤ 2 ^ 48 * n * Nat.log 2 n := by nlinarith
    calc S₂.card
        ≤ Fintype.card (Fin (n * n) × (Fin n → Fin (n * n)) × (Fin n → Fin (n * n))) :=
          Finset.card_image_le
      _ = (n * n) ^ (2 * n + 1) := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
          rw [← Nat.pow_add, ← pow_succ']
          congr 1; omega
      _ ≤ (2 ^ (4 * Nat.log 2 n)) ^ (3 * n) := by
          calc (n * n) ^ (2 * n + 1)
              ≤ (n * n) ^ (3 * n) := Nat.pow_le_pow_right (by nlinarith) (by omega)
            _ ≤ (2 ^ (4 * Nat.log 2 n)) ^ (3 * n) := Nat.pow_le_pow_left hnn_le _
      _ = 2 ^ (12 * n * Nat.log 2 n) := by rw [← Nat.pow_mul]; ring_nf
      _ ≤ 2 ^ (2 ^ 48 * n * Nat.log 2 n) := Nat.pow_le_pow_right (by decide) hexp2
  have hadd : S₁.card + S₂.card ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n) := by
    have hmul : 1 ≤ n * Nat.log 2 n := Nat.mul_pos hn1 hlog1
    have hexp_sum : 2 ^ 48 * n * Nat.log 2 n + 1 ≤ 2 ^ 49 * n * Nat.log 2 n := by
      calc 2 ^ 48 * n * Nat.log 2 n + 1
          ≤ 2 ^ 48 * n * Nat.log 2 n + 2 ^ 48 * n * Nat.log 2 n := by nlinarith
        _ = 2 ^ 49 * n * Nat.log 2 n := by ring
    calc S₁.card + S₂.card
        ≤ 2 ^ (2 ^ 48 * n * Nat.log 2 n) + 2 ^ (2 ^ 48 * n * Nat.log 2 n) :=
          Nat.add_le_add hS₁ hS₂
      _ = 2 ^ (2 ^ 48 * n * Nat.log 2 n + 1) := by rw [Nat.pow_succ]; ring
      _ ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n) := Nat.pow_le_pow_right (by decide) hexp_sum
  dsimp only [closureCard]
  exact ((Finset.card_le_card hcov).trans (Finset.card_union_le S₁ S₂)).trans hadd

/-- **Theorem 3.1 (`hhh21_theorem_3_1`):**
For any growth schedule `w : Nat → Nat` and threshold `N₀` satisfying
`∀ n ≥ N₀, 10 ≤ w n ∧ 1000 * w n ≤ Nat.log 2 n`, there exists `M : MatSeq` such that:
1. `M n = 0` for `n < max N₀ 256` and `randCCThird (M n) = w n` for `n ≥ max N₀ 256`;
2. `IsStable M` (and `¬ InClosure M (greaterThanMat 16)`);
3. every `a × b` submatrix `F` of `M n` (`n ≥ max N₀ 256`, `a, b ≤ √n`) satisfies
   `IsSparsePeelable F`, `HasRandCCCost F (1 / 3) 41`, and `randCCThird F ≤ 41`;
4. `closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)` for all `n ≥ 2`. -/
theorem hhh21_theorem_3_1 (w : Nat → Nat) (N₀ : Nat)
    (hN₀ : ∀ n ≥ N₀, 10 ≤ w n ∧ 1000 * w n ≤ Nat.log 2 n) :
    ∃ M : MatSeq,
      (∀ n < max N₀ 256, M n = fun _ _ => false) ∧
      (∀ n ≥ max N₀ 256, randCCThird (M n) = w n) ∧
      (IsStable M ∧ ¬ InClosure M (greaterThanMat 16)) ∧
      (∀ n ≥ max N₀ 256, ∀ {a b : Nat} (F : BoolMat a b),
        a ≤ Nat.sqrt n → b ≤ Nat.sqrt n → F.IsSubmatrix (M n) →
          IsSparsePeelable F ∧ HasRandCCCost F (1 / 3) 41 ∧ randCCThird F ≤ 41) ∧
      (∀ n ≥ 2, closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)) := by
  classical
  let M : MatSeq := fun n =>
    if hn : max N₀ 256 ≤ n then
      Classical.choose (hhh21_existence_fixed_n (by omega : 256 ≤ n)
        (hN₀ n (by omega)).1 (hN₀ n (by omega)).2)
    else fun _ _ => false
  have hzero : ∀ n < max N₀ 256, M n = fun _ _ => false := fun n hn => by
    have hnot : ¬ (max N₀ 256 ≤ n) := by omega
    dsimp only [M]
    split_ifs
    rfl
  have hspec : ∀ n ≥ max N₀ 256,
      randCCThird (M n) = w n ∧
      ∀ {a b : Nat} (F : BoolMat a b),
        a ≤ Nat.sqrt n → b ≤ Nat.sqrt n → F.IsSubmatrix (M n) → IsSparsePeelable F := by
    intro n hn
    dsimp only [M]
    split_ifs with h
    · exact Classical.choose_spec (hhh21_existence_fixed_n (by omega : 256 ≤ n)
        (hN₀ n (by omega)).1 (hN₀ n (by omega)).2)
    · exact absurd hn h
  have hsub_all : ∀ n ≥ max N₀ 256, ∀ {a b : Nat} (F : BoolMat a b),
      a ≤ Nat.sqrt n → b ≤ Nat.sqrt n → F.IsSubmatrix (M n) →
        IsSparsePeelable F ∧ HasRandCCCost F (1 / 3) 41 ∧ randCCThird F ≤ 41 := by
    intro n hn a b F ha hb hsub
    have hsp := (hspec n hn).2 F ha hb hsub
    exact ⟨hsp, sparsePeelable_hasRandCCCost_41 F hsp⟩
  have hstab := isStable_of_submatrix_sparse M (max N₀ 256) (le_max_right N₀ 256) hzero
    (fun n hn a b F ha hb hsub => (hspec n hn).2 F ha hb hsub)
  have hcl := closureCard_le_of_sqrt_submatrix_41 M (max N₀ 256) hzero
    (fun k hk a b F ha hb hsub => (hsub_all k hk F ha hb hsub).2.2)
  exact ⟨M, hzero, fun n hn => (hspec n hn).1, ⟨hstab.2, hstab.1⟩, hsub_all, hcl⟩

private theorem nat_log2_mono {m n : Nat} (hmn : m ≤ n) : Nat.log 2 m ≤ Nat.log 2 n := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
      ((Nat.pow_log_le_self 2 hm).trans hmn)

private theorem nat_log2_two_pow (k : Nat) : Nat.log 2 (2 ^ k) = k := by
  have hk1 : k ≤ Nat.log 2 (2 ^ k) :=
    (Nat.le_log_iff_pow_le (by decide) (Nat.pow_pos (by decide)).ne').mpr le_rfl
  have hlt : Nat.log 2 (2 ^ k) < k + 1 := by
    by_contra hge
    have hge' : k + 1 ≤ Nat.log 2 (2 ^ k) := by omega
    have h1 : 2 ^ (k + 1) ≤ 2 ^ (Nat.log 2 (2 ^ k)) := Nat.pow_le_pow_right (by decide) hge'
    have h2 : 2 ^ (Nat.log 2 (2 ^ k)) ≤ 2 ^ k :=
      Nat.pow_log_le_self 2 (Nat.pow_pos (by decide)).ne'
    have h3 : 2 ^ k < 2 ^ (k + 1) := by
      have hkpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    omega
  omega

private theorem theorem_1_2_aux (K : Nat) (hK : K = 10000) :
    ∃ M : MatSeq,
      IsStable M ∧
      (∀ n, 10000 ≤ Nat.log 2 n → randCCThird (M n) = Nat.log 2 n / 1000) ∧
      (∀ n, randCCThird (M n) ≤ Nat.clog 2 n + 1) ∧
      (∀ n ≥ 2, closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)) ∧
      (¬ ∃ C : Nat, ∀ n : Nat, randCCThird (M n) ≤ C) := by
  let w : Nat → Nat := fun n => Nat.log 2 n / 1000
  let N₀ := 2 ^ K
  have hN₀_pos : 0 < N₀ := Nat.pow_pos (by decide)
  have hN₀ : ∀ n ≥ N₀, 10 ≤ w n ∧ 1000 * w n ≤ Nat.log 2 n := by
    intro n hn
    have hnpos : n ≠ 0 := by omega
    have hlogK : K ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) hnpos).mpr hn
    have hlog : 10000 ≤ Nat.log 2 n := by omega
    exact ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩
  obtain ⟨M, _, hrcc, hstab, _, hcl⟩ := hhh21_theorem_3_1 w N₀ hN₀
  have h256 : 256 ≤ N₀ := by
    have h8K : 8 ≤ K := by omega
    exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) h8K)
  have hmax : max N₀ 256 = N₀ := max_eq_left h256
  refine ⟨M, hstab.1, fun n hn => ?_, fun n => randCCThird_le_clog (M n), hcl, ?_⟩
  · have hnpos : n ≠ 0 := by intro h0; subst h0; simp at hn
    have hlogK : K ≤ Nat.log 2 n := by omega
    have hpow : N₀ ≤ n := (Nat.le_log_iff_pow_le (by decide) hnpos).mp hlogK
    exact hrcc n (hmax.symm ▸ hpow)
  · rintro ⟨C, hC⟩
    let k := 1000 * (max C 10 + 1)
    have hk_ge : K ≤ k := by omega
    have hbig_le : N₀ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk_ge
    let n := 2 ^ k
    have hn_ge : max N₀ 256 ≤ n := hmax.symm ▸ hbig_le
    have hlog_eq : Nat.log 2 n = k := nat_log2_two_pow k
    have heq := hrcc n hn_ge
    have hle := hC n
    rw [heq] at hle
    dsimp only [w] at hle
    rw [hlog_eq] at hle
    clear n hbig_le hn_ge hlog_eq heq hrcc hcl
    omega

/-- **Theorem 1.2 (`hhh21_theorem_1_2`):**
There exists a stable sequence `M : MatSeq` with factorial closure speed
`closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)` (`n ≥ 2`) and
`randCCThird (M n) = Nat.log 2 n / 1000` whenever `10000 ≤ Nat.log 2 n`, so
`randCCThird (M n) = Θ(log n)` and in particular `¬ ∃ C, ∀ n, randCCThird (M n) ≤ C`. -/
theorem hhh21_theorem_1_2 :
    ∃ M : MatSeq,
      IsStable M ∧
      (∀ n, 10000 ≤ Nat.log 2 n → randCCThird (M n) = Nat.log 2 n / 1000) ∧
      (∀ n, randCCThird (M n) ≤ Nat.clog 2 n + 1) ∧
      (∀ n ≥ 2, closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)) ∧
      (¬ ∃ C : Nat, ∀ n : Nat, randCCThird (M n) ≤ C) :=
  theorem_1_2_aux 10000 rfl

private theorem log_double_bound_add10 {u : Nat} (hu : 10 ≤ u) :
    1000 * (10 + u) ≤ 2 ^ (2 ^ u) := by
  have hstep : ∀ d : Nat, 1000 * (10 + (10 + d)) ≤ 2 ^ (2 ^ (10 + d)) := by
    intro d
    induction d with
    | zero =>
        have h1 : 1000 * (10 + 10) ≤ 2 ^ 15 := by decide
        have h2 : 15 ≤ 2 ^ 10 := by decide
        exact h1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
    | succ d ih =>
        have h1 : 1000 * (10 + (10 + (d + 1))) ≤ (1000 * (10 + (10 + d))) ^ 2 := by nlinarith
        have h2 : (1000 * (10 + (10 + d))) ^ 2 ≤ (2 ^ (2 ^ (10 + d))) ^ 2 :=
          Nat.pow_le_pow_left ih 2
        have h3 : (2 ^ (2 ^ (10 + d))) ^ 2 = 2 ^ (2 ^ (10 + (d + 1))) := by
          rw [← Nat.pow_mul, Nat.mul_comm (2 ^ (10 + d)) 2, ← pow_succ', Nat.add_assoc]
        exact h1.trans (h2.trans_eq h3)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hu
  simpa [Nat.add_comm] using hstep d

private theorem sq_add11_lt_two_pow {s : Nat} (hs : 8 ≤ s) :
    s * (s + 11) < 2 ^ s := by
  have hstep : ∀ d : Nat, (8 + d) * (8 + d + 11) < 2 ^ (8 + d) := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
        have h1 : (8 + (d + 1)) * (8 + (d + 1) + 11) < 2 * ((8 + d) * (8 + d + 11)) := by nlinarith
        have h2 : 2 * ((8 + d) * (8 + d + 11)) < 2 * 2 ^ (8 + d) :=
          Nat.mul_lt_mul_of_pos_left ih (by decide)
        have h3 : 2 * 2 ^ (8 + d) = 2 ^ (8 + (d + 1)) := by
          rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
        omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa [Nat.add_comm] using hstep d

private theorem gap_witness_aux (Kgap : Nat) (hKgap : Kgap = 20000) :
    ∃ M : MatSeq,
      IsStable M ∧
      (∀ n ≥ 2, closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)) ∧
      (∀ n, 20000 ≤ Nat.log 2 n →
        randCCThird (M n) = 10 + Nat.log 2 (Nat.log 2 (Nat.log 2 n))) ∧
      (¬ ∃ B : Nat, ∀ (n : Nat) (F : BoolMat n n), InClosure M F → randCCThird F ≤ B) ∧
      (¬ ∃ K N : Nat, 1 ≤ K ∧ ∀ n ≥ N, ∃ F : BoolMat n n,
        InClosure M F ∧ Nat.log 2 (Nat.log 2 n) ≤ K * randCCThird F) := by
  let w : Nat → Nat := fun n => 10 + Nat.log 2 (Nat.log 2 (Nat.log 2 n))
  let N₀ := 2 ^ Kgap
  have hN₀_pos : 0 < N₀ := Nat.pow_pos (by decide)
  have hw_log : ∀ n ≥ N₀, 10 ≤ w n ∧ 1000 * w n ≤ Nat.log 2 n := by
    intro n hn
    have hnpos : n ≠ 0 := by omega
    have hLK : Kgap ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) hnpos).mpr hn
    have hL1 : 20000 ≤ Nat.log 2 n := by omega
    refine ⟨by dsimp only [w]; omega, ?_⟩
    set u := Nat.log 2 (Nat.log 2 (Nat.log 2 n))
    by_cases hu : u < 10
    · dsimp only [w]; change 1000 * (10 + u) ≤ Nat.log 2 n; omega
    · have hu10 : 10 ≤ u := by omega
      have hbd : 1000 * (10 + u) ≤ 2 ^ (2 ^ u) := log_double_bound_add10 hu10
      have hL1_ne : Nat.log 2 n ≠ 0 := by omega
      have hL2_ne : Nat.log 2 (Nat.log 2 n) ≠ 0 := by
        intro hz
        have : u = 0 := by simp [u, hz]
        omega
      have hpow1 : 2 ^ u ≤ Nat.log 2 (Nat.log 2 n) := Nat.pow_log_le_self 2 hL2_ne
      have hpow2 : 2 ^ (Nat.log 2 (Nat.log 2 n)) ≤ Nat.log 2 n := Nat.pow_log_le_self 2 hL1_ne
      have hpow12 : 2 ^ (2 ^ u) ≤ Nat.log 2 n :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hpow1).trans hpow2
      exact hbd.trans hpow12
  obtain ⟨M, hzero, hrcc, hstab, hsub_all, hcl⟩ := hhh21_theorem_3_1 w N₀ hw_log
  have h256 : 256 ≤ N₀ := by
    have h8K : 8 ≤ Kgap := by omega
    exact le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) h8K)
  have hmax_eq : max N₀ 256 = N₀ := max_eq_left h256
  have hge_of_log : ∀ n, 20000 ≤ Nat.log 2 n → max N₀ 256 ≤ n := by
    intro n hn
    have hnpos : n ≠ 0 := by intro h0; subst h0; simp at hn
    have hLK : Kgap ≤ Nat.log 2 n := by omega
    have hpow : N₀ ≤ n := (Nat.le_log_iff_pow_le (by decide) hnpos).mp hLK
    exact hmax_eq.symm ▸ hpow
  refine ⟨M, hstab.1, hcl, fun n hn => hrcc n (hge_of_log n hn), ?_, ?_⟩
  · rintro ⟨B, hB⟩
    let s := max 20 (B + 1)
    let n := 2 ^ (2 ^ (2 ^ s))
    have hlog_n : Nat.log 2 n = 2 ^ (2 ^ s) := by dsimp only [n]; rw [nat_log2_two_pow]
    have h20k_log : 20000 ≤ Nat.log 2 n := by
      rw [hlog_n]
      have h1 : 20000 ≤ 2 ^ 15 := by decide
      have h2 : 15 ≤ 2 ^ s := by
        have hs15 : 15 ≤ s := le_trans (by decide : 15 ≤ 20) (le_max_left _ _)
        exact hs15.trans Nat.lt_two_pow_self.le
      exact h1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
    have hwn : w n = 10 + s := by
      dsimp only [w, n]
      rw [nat_log2_two_pow, nat_log2_two_pow, nat_log2_two_pow]
    have hr := hrcc n (hge_of_log n h20k_log)
    have hle := hB n (M n) (mem_inClosure_self M n)
    rw [hr, hwn] at hle
    exact absurd hle (by have := le_max_right 20 (B + 1); omega)
  · rintro ⟨K, N, hK1, hGap⟩
    let s := max (max 20 N) (42 * K + 100)
    let n := 2 ^ (2 ^ (2 ^ s))
    have hs_ge_s : s ≤ n := by
      have h1 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
      have h2 : 2 ^ s ≤ 2 ^ (2 ^ s) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (2 ^ s) ≤ n := Nat.lt_two_pow_self.le
      exact h1.trans (h2.trans h3)
    have hnN : N ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs_ge_s
    obtain ⟨F, ⟨k, hsub⟩, hF_lb⟩ := hGap n hnN
    have hF_ub : randCCThird F ≤ max (s + 11) 41 := by
      by_cases hkN₀ : k < max N₀ 256
      · obtain ⟨rx, ry, _, _, hFr⟩ := hsub
        have hFz : F = fun _ _ => false := by
          ext i j; rw [hFr i j, hzero k hkN₀]
        rw [hFz, randCCThird_zero_mat]
        exact Nat.zero_le _
      · have hkN₀' : max N₀ 256 ≤ k := Nat.le_of_not_lt hkN₀
        by_cases hkn : n * n ≤ k
        · have hsq : n ≤ Nat.sqrt k := Nat.le_sqrt.mpr hkn
          have h41 := (hsub_all k hkN₀' F hsq hsq hsub).2.2
          exact h41.trans (le_max_right _ _)
        · have hklt : k ≤ n * n := (Nat.lt_of_not_le hkn).le
          have hsub_cc : randCCThird F ≤ w k := by
            calc randCCThird F ≤ randCCThird (M k) := randCCThird_le_of_isSubmatrix hsub
              _ = w k := hrcc k hkN₀'
          have hwk_le : w k ≤ s + 11 := by
            have hnn_le : n * n = 2 ^ (2 * 2 ^ (2 ^ s)) := by
              dsimp only [n]
              rw [← Nat.pow_add, Nat.two_mul]
            have hlog_n2 : Nat.log 2 k ≤ 2 * 2 ^ (2 ^ s) := by
              calc Nat.log 2 k ≤ Nat.log 2 (n * n) := nat_log2_mono hklt
                _ = 2 * 2 ^ (2 ^ s) := by rw [hnn_le, nat_log2_two_pow]
            have hlog_n2' : Nat.log 2 k ≤ 2 ^ (2 ^ s + 1) := by
              calc Nat.log 2 k ≤ 2 * 2 ^ (2 ^ s) := hlog_n2
                _ = 2 ^ (2 ^ s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hlog2_k : Nat.log 2 (Nat.log 2 k) ≤ 2 ^ s + 1 := by
              calc Nat.log 2 (Nat.log 2 k) ≤ Nat.log 2 (2 ^ (2 ^ s + 1)) :=
                    nat_log2_mono hlog_n2'
                _ = 2 ^ s + 1 := nat_log2_two_pow _
            have h2s_add : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
              have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
              rw [Nat.pow_succ, Nat.mul_comm]; omega
            have hlog3_k : Nat.log 2 (Nat.log 2 (Nat.log 2 k)) ≤ s + 1 := by
              calc Nat.log 2 (Nat.log 2 (Nat.log 2 k))
                  ≤ Nat.log 2 (2 ^ (s + 1)) := nat_log2_mono (hlog2_k.trans h2s_add)
                _ = s + 1 := nat_log2_two_pow _
            dsimp only [w]
            omega
          exact (hsub_cc.trans hwk_le).trans (le_max_left _ _)
    have hlog2_n : Nat.log 2 (Nat.log 2 n) = 2 ^ s := by
      dsimp only [n]; rw [nat_log2_two_pow, nat_log2_two_pow]
    rw [hlog2_n] at hF_lb
    have hs8 : 8 ≤ s := by
      have h20 : 20 ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
      exact le_trans (by decide : 8 ≤ 20) h20
    have hK_le_s : K ≤ s := by
      have : 42 * K + 100 ≤ s := le_max_right _ _
      exact le_trans (by omega : K ≤ 42 * K + 100) this
    have hK41 : K * 41 < 2 ^ s := by
      have h1 : 42 * K + 100 ≤ s := le_max_right _ _
      have h2 : s < 2 ^ s := Nat.lt_two_pow_self
      exact lt_of_le_of_lt (by omega : K * 41 ≤ s) h2
    have hKs11 : K * (s + 11) < 2 ^ s := by
      have h1 : K * (s + 11) ≤ s * (s + 11) := Nat.mul_le_mul_right (s + 11) hK_le_s
      exact h1.trans_lt (sq_add11_lt_two_pow hs8)
    have hK_ub : K * randCCThird F < 2 ^ s := by
      have h1 := Nat.mul_le_mul_left K hF_ub
      rcases le_total (s + 11) 41 with hle | hle
      · rw [max_eq_right hle] at h1; exact h1.trans_lt hK41
      · rw [max_eq_left hle] at h1; exact h1.trans_lt hKs11
    exact Nat.not_le_of_lt hK_ub hF_lb

/-- **Intermediate-Growth Witness Refuting the `O(1)` vs. `Ω(log log n)` Gap Conjecture:**
Taking `wGap n := 10 + Nat.log 2 (Nat.log 2 (Nat.log 2 n))` yields a stable sequence `M` with
factorial closure speed `≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)` whose closure slice `cl(M)_n`
neither stays bounded (`≠ O(1)`) nor satisfies `max_{F ∈ cl(M)_n} R(F) = Ω(log log n)`. -/
theorem hhh21_intermediate_gap_witness :
    ∃ M : MatSeq,
      IsStable M ∧
      (∀ n ≥ 2, closureCard M n ≤ 2 ^ (2 ^ 49 * n * Nat.log 2 n)) ∧
      (∀ n, 20000 ≤ Nat.log 2 n →
        randCCThird (M n) = 10 + Nat.log 2 (Nat.log 2 (Nat.log 2 n))) ∧
      (¬ ∃ B : Nat, ∀ (n : Nat) (F : BoolMat n n), InClosure M F → randCCThird F ≤ B) ∧
      (¬ ∃ K N : Nat, 1 ≤ K ∧ ∀ n ≥ N, ∃ F : BoolMat n n,
        InClosure M F ∧ Nat.log 2 (Nat.log 2 n) ≤ K * randCCThird F) :=
  gap_witness_aux 20000 rfl

end PNP.HHH21StableMatrixCounterexampleTheorem
