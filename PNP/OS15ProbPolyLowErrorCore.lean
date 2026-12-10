/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Smol93HilbertDimensionCore
import PNP.Smol93ExactModAndMajDegreeCore
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.RS17ProbPolyFormulaCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OS '15 Low-Error `MOD_q` Degree Lower Bounds & `AC⁰[p]` Probabilistic Polynomials

This module establishes the low-error algebraic approximation foundations of Igor Carboni Oliveira
and Rahul Santhanam, *Majority is Incompressible by `AC⁰[p]` Circuits*, *30th Conference on
Computational Complexity (CCC 2015)*, LIPIcs Vol. 33, pp. 124–157
(`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*,
`https://eccc.weizmann.ac.il/report/2014/173/`), covering Proposition 3.3, Proposition 3.4,
Appendix B (`Proposition 2.1`, `Lemma 2.4`), and Appendix C (`Proposition 3.2`):

1. **Wallis Central Binomial Lower Bound & Elementary Exponential Inequalities (`Section 1`):**
   - Proves the exact integer recurrence `(r + 1) * C(2r + 2, r + 1) = 2 * (2r + 1) * C(2r, r)`
     and the Wallis central binomial lower bound `16^r ≤ 4 * r * C(2r, r)^2` for all `r ≥ 1`
     (`wallis_central_binom_sq_lb`), together with the real lower bound
     `2^(2r) / (2 √r) ≤ C(2r, r)` (`central_binom_real_lb`) and the upper bound
     `4 * C(2r, r) ≤ 3 * 2^(2r)` for `r ≥ 2` (`central_binom_le_three_quarters_pow`).
   - Proves `exp(-2x) ≤ 1 - x` on `[0, 1/2]` purely algebraically from `1 + x ≤ exp(x)`
     (`one_sub_ge_exp_neg_two_mul`), `(1/8) * exp(-9/8) > 1/25`
     (`os15_exp_nine_eighths_gt_one_twentyfifth`), and `1/2 ≤ log 2` (`real_log_two_ge_half`).
2. **Repaired Reverse Binomial Tail (`Appendix B Lemma 2.4`, `Section 2`):**
   - Exhibits the integer-ceiling rounding catch at `r = 17` (`os15_appB_lemma_2_4_r17_rounding_catch`):
     the unique integer `t₀ = ⌈√17 / 4⌉` is `t₀ = 2`, at which the intermediate bound
     `(1/8) * exp(-16 t₀^2 / (2 * 17)) = (1/8) * exp(-32/17)` is strictly less than `1/15`.
   - Proves the direct small-`r` binomial tail bound for `1 ≤ r ≤ 63` (`os15_appB_lemma_2_4_small_r`,
     achieving constant `1/15`) and combines it with `t₀ = ⌈√r / 4⌉ ≤ (3/8) √r` for `r ≥ 64` to
     establish the universal `1/25` reverse binomial tail (`os15_appB_lemma_2_4_repaired`):
     `(1/25) * exp(-8 t^2 / r) ≤ binomSum (2r) (r - t) / 2^(2r)` for all `r ≥ 1` and `4 * t ≤ r`.
3. **Exponentially-Small-Error `MOD_q` Degree Lower Bound (`Proposition 3.3` / `App B Prop 2.1`,
   `Section 3`):**
   - Documents and witnesses the `2^(q-2)` shift-padding factor from Smolensky's root-of-unity
     reduction (`os15_general_prime_padding_factor_witness`: at `q = 11 ≥ 10`, `2^9 / 220 > 1`),
     showing why `ε ≤ 1 / (8 * 2^(q-2))` covers `ε ≤ 1 / (10q)` cleanly for `q ∈ {2, 3}` (which
     suffices for `Majority` across every prime `p`) and `ε ≤ 1 / (50 * 2^(q-2))` (hence
     `γ ≤ 1 / (100 * 2^(q-2))`) for arbitrary distinct primes `p ≠ q`.
   - Proves `os15_prop_3_3_modQ_low_error_deg_lb` and `os15_prop_3_3_modQZero_low_error_deg_lb`:
     for distinct primes `p ≠ q`, `n ≥ 2 * q + 64`, and `2^(-n) ≤ ε ≤ 1 / (8 * 2^(q-2))`, any
     `𝔽_p`-polynomial `P` approximating `MOD_q^n` within uniform error `ε` has degree
     `d ≥ (1 / (16 * q)) * √(n * log(1 / ε))`.
4. **Low-Error `AC⁰[p]` Probabilistic Polynomials (`Proposition 3.4` / `App C Prop 3.2`,
   `Section 4`):**
   - Implements Fermat `{0, 1}` Boolean normalization `ProbPoly.fermatNormalize` (`P ↦ P^(p-1)`)
     over `ZMod p`, guaranteeing `{0, 1}` outputs everywhere without increasing pointwise error.
   - Combines `AC0pDagCircuit.approxWire` (`Smol93AC0pLinearAlgebraLBTheorem`) on a shared
     depth-`(d - 1)` internal seed with an independent top-gate coin, Fermat `{0, 1}`
     normalization, and Kopparty–Srinivasan `MAJ` error amplification
     (`RS17ProbPolyFormulaCore.rs17_prob_poly_error_amp`) to prove `os15_prop_3_4_prob_poly` and
     its arbitrary-distribution (`os15_prop_3_4_dist_approx`) and uniform-distribution
     (`os15_prop_3_4_uniform_approx`) deterministic corollaries.

## References

- Igor Carboni Oliveira and Rahul Santhanam (2015), *Majority is Incompressible by `AC⁰[p]`
  Circuits*, *CCC 2015*, LIPIcs Vol. 33, pp. 124–157
  (`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*).
- Swastik Kopparty and Srikanth Srinivasan (2012), *Certifying Polynomials for `AC⁰[⊕]` Circuits,
  with Applications*, *FSTTCS 2012*, LIPIcs Vol. 18, pp. 36–47
  (`https://doi.org/10.4230/LIPIcs.FSTTCS.2012.36`).
- Alexander A. Razborov (1987), *Lower Bounds on the Size of Bounded-Depth Networks over a Complete
  Basis with Logical Addition*, *Math. Notes* 41(4):333–338.
- Roman Smolensky (1987), *Algebraic Methods in the Theory of Lower Bounds for Boolean Circuit
  Complexity*, *STOC 1987*, pp. 77–82 (`https://doi.org/10.1145/28395.28404`).
-/

set_option autoImplicit false

namespace PNP.OS15ProbPolyLowErrorCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.RS17ProbPolyFormulaCore

/-! ## Section 1: Wallis Central Binomial Lower Bound & Elementary Exponential Bounds -/

/-- Exact integer recurrence for central binomial coefficients:
`(r + 1) * C(2r + 2, r + 1) = 2 * (2r + 1) * C(2r, r)`. -/
theorem central_binom_succ_id (r : Nat) :
    (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 : Nat.choose (2 * r + 2) (r + 1) =
      Nat.choose (2 * r + 1) r + Nat.choose (2 * r + 1) (r + 1) :=
    Nat.choose_succ_succ (2 * r + 1) r
  have hsym : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
    have hs := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
    simpa [show 2 * r + 1 - r = r + 1 by omega] using hs.symm
  have h2 : Nat.choose (2 * r + 1) (r + 1) =
      Nat.choose (2 * r) r + Nat.choose (2 * r) (r + 1) :=
    Nat.choose_succ_succ (2 * r) r
  have h3 : Nat.choose (2 * r) (r + 1) * (r + 1) = Nat.choose (2 * r) r * r := by
    have hr := Nat.choose_succ_right_eq (2 * r) r
    simpa [show 2 * r - r = r by omega] using hr
  rw [show 2 * (r + 1) = 2 * r + 2 by omega, h1, hsym, h2]
  calc (r + 1) * (Nat.choose (2 * r) r + Nat.choose (2 * r) (r + 1) +
        (Nat.choose (2 * r) r + Nat.choose (2 * r) (r + 1)))
      = 2 * (Nat.choose (2 * r) r * (r + 1) + Nat.choose (2 * r) (r + 1) * (r + 1)) := by ring
    _ = 2 * (Nat.choose (2 * r) r * (r + 1) + Nat.choose (2 * r) r * r) := by rw [h3]
    _ = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by ring

/-- **Wallis Central Binomial Square Lower Bound:**
For every `r ≥ 1`, `16^r ≤ 4 * r * C(2r, r)^2`. -/
theorem wallis_central_binom_sq_lb {r : Nat} (hr : 1 ≤ r) :
    16 ^ r ≤ 4 * r * (Nat.choose (2 * r) r) ^ 2 := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have ih_m := ih hm1
      have hrec := central_binom_succ_id m
      have hquad : 4 * m * (m + 1) ≤ (2 * m + 1) ^ 2 := by nlinarith
      have hstep : (m + 1) * 16 ^ (m + 1) ≤
          (m + 1) * (4 * (m + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := by
        calc (m + 1) * 16 ^ (m + 1)
            = 16 * (m + 1) * 16 ^ m := by rw [pow_succ]; ring
          _ ≤ 16 * (m + 1) * (4 * m * (Nat.choose (2 * m) m) ^ 2) :=
              Nat.mul_le_mul_left _ ih_m
          _ = 16 * (4 * m * (m + 1)) * (Nat.choose (2 * m) m) ^ 2 := by ring
          _ ≤ 16 * (2 * m + 1) ^ 2 * (Nat.choose (2 * m) m) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hquad)
          _ = 4 * (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := by ring
          _ = 4 * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by rw [← hrec]
          _ = (m + 1) * (4 * (m + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos m)

/-- Real-valued central binomial lower bound `2^(2r) ≤ 2 * √r * C(2r, r)` for `r ≥ 1`. -/
theorem central_binom_real_lb {r : Nat} (hr : 1 ≤ r) :
    (2 : ℝ) ^ (2 * r) ≤ 2 * Real.sqrt (r : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
  have hw_nat := wallis_central_binom_sq_lb hr
  have hw_real : ((16 : ℝ) ^ r) ≤ 4 * (r : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
    exact_mod_cast hw_nat
  have h16 : ((2 : ℝ) ^ (2 * r)) ^ 2 = (16 : ℝ) ^ r := by
    rw [← pow_mul, show 2 * r * 2 = 4 * r by omega, pow_mul]
    norm_num
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hrhs_sq : (2 * Real.sqrt (r : ℝ) * (Nat.choose (2 * r) r : ℝ)) ^ 2 =
      4 * (r : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
    calc (2 * Real.sqrt (r : ℝ) * (Nat.choose (2 * r) r : ℝ)) ^ 2
        = 4 * (Real.sqrt (r : ℝ) ^ 2) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by ring
      _ = 4 * (r : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by rw [Real.sq_sqrt hr_nonneg]
  have hsq : ((2 : ℝ) ^ (2 * r)) ^ 2 ≤
      (2 * Real.sqrt (r : ℝ) * (Nat.choose (2 * r) r : ℝ)) ^ 2 := by
    linarith
  have hpos : (0 : ℝ) ≤ 2 * Real.sqrt (r : ℝ) * (Nat.choose (2 * r) r : ℝ) := by positivity
  exact le_of_sq_le_sq hsq hpos

/-- For `r ≥ 2`, the central binomial coefficient satisfies `4 * C(2r, r) ≤ 3 * 2^(2r)`. -/
theorem central_binom_le_three_quarters_pow {r : Nat} (hr : 2 ≤ r) :
    4 * Nat.choose (2 * r) r ≤ 3 * 2 ^ (2 * r) := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1; decide
    · have hm2 : 2 ≤ m := by omega
      have ihm := ih hm2
      have hrec := central_binom_succ_id m
      have hstep : (m + 1) * (4 * Nat.choose (2 * (m + 1)) (m + 1)) ≤
          (m + 1) * (3 * 2 ^ (2 * (m + 1))) := by
        calc (m + 1) * (4 * Nat.choose (2 * (m + 1)) (m + 1))
            = 4 * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) := by ring
          _ = 2 * (2 * m + 1) * (4 * Nat.choose (2 * m) m) := by rw [hrec]; ring
          _ ≤ 2 * (2 * m + 1) * (3 * 2 ^ (2 * m)) := Nat.mul_le_mul_left _ ihm
          _ ≤ 4 * (m + 1) * (3 * 2 ^ (2 * m)) :=
              Nat.mul_le_mul_right _ (by omega : 2 * (2 * m + 1) ≤ 4 * (m + 1))
          _ = (m + 1) * (3 * 2 ^ (2 * (m + 1))) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos m)

/-- Elementary exponential lower bound `exp(-2x) ≤ 1 - x` for all `x ∈ [0, 1/2]`, proved purely
algebraically from `1 + x ≤ exp(x)` via `(1 - x) * (1 + x)^2 = 1 + x * (1 - x - x^2) ≥ 1`. -/
theorem one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (- (2 * x)) ≤ 1 - x := by
  have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hx1_nonneg : 0 ≤ x + 1 := by linarith
  have hsq : (x + 1) ^ 2 ≤ (Real.exp x) ^ 2 :=
    pow_le_pow_left₀ hx1_nonneg hexp 2
  have hexp2 : (Real.exp x) ^ 2 = Real.exp (2 * x) := by
    rw [sq, ← Real.exp_add, two_mul]
  rw [hexp2] at hsq
  have hpoly : (1 : ℝ) ≤ (1 - x) * (x + 1) ^ 2 := by
    have hrem : 0 ≤ x * (1 - x - x ^ 2) :=
      mul_nonneg hx0 (by nlinarith)
    linarith
  have hmul : (1 : ℝ) ≤ (1 - x) * Real.exp (2 * x) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
  have hneg : Real.exp (- (2 * x)) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- Explicit universal tail constant inequality `1 / 25 < (1 / 8) * exp(-9 / 8)`. -/
theorem os15_exp_nine_eighths_gt_one_twentyfifth :
    (1 : ℝ) / 25 < (1 / 8 : ℝ) * Real.exp (- (9 / 8 : ℝ)) := by
  have hstep : (39 : ℝ) / 40 ≤ Real.exp (- (1 / 40 : ℝ)) := by
    have h := Real.add_one_le_exp (- (1 / 40 : ℝ))
    linarith
  have hpow : ((39 : ℝ) / 40) ^ 45 ≤ (Real.exp (- (1 / 40 : ℝ))) ^ 45 :=
    pow_le_pow_left₀ (by norm_num) hstep 45
  have hexp45 : (Real.exp (- (1 / 40 : ℝ))) ^ 45 = Real.exp (- (9 / 8 : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp45] at hpow
  have hnum : (8 : ℝ) / 25 < ((39 : ℝ) / 40) ^ 45 := by norm_num
  linarith

/-- Elementary lower bound `1 / 2 ≤ log 2` (since `1 / 2 ≤ exp(-1 / 2)` implies `exp(1 / 2) ≤ 2`). -/
theorem real_log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (- (1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (- (1 / 2 : ℝ))
    linarith
  have hprod : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log hpos he2

/-! ## Section 2: Repaired `Appendix B Lemma 2.4` (`r = 17` Catch & Universal `1 / 25` Tail) -/

/-- **Integer-Ceiling Rounding Catch in `Appendix B Lemma 2.4` at `r = 17`:**
At `r = 17`, the unique integer ceiling `t₀ = ⌈√17 / 4⌉` is `t₀ = 2` (`1 < √17 / 4 ≤ 2`), yet
the intermediate exponential expression `(1 / 8) * exp(-16 * t₀^2 / (2 * 17)) = (1 / 8) * exp(-32 / 17)`
strictly violates the published `≥ 1 / 15` step (`< 1 / 15`). -/
theorem os15_appB_lemma_2_4_r17_rounding_catch :
    (1 : ℝ) < Real.sqrt 17 / 4 ∧
    Real.sqrt 17 / 4 ≤ 2 ∧
    (1 / 8 : ℝ) * Real.exp (- (16 * (2 : ℝ) ^ 2 / (2 * 17))) < 1 / 15 := by
  have hgt4 : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hle8 : Real.sqrt 17 ≤ 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hexp_lb : (49 : ℝ) / 17 ≤ Real.exp (32 / 17 : ℝ) := by
    have h := Real.add_one_le_exp (32 / 17 : ℝ)
    linarith
  have hprod : Real.exp (- (32 / 17 : ℝ)) * Real.exp (32 / 17 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrew : - (16 * (2 : ℝ) ^ 2 / (2 * 17)) = - (32 / 17 : ℝ) := by norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hrew]
  have hpos : 0 < Real.exp (- (32 / 17 : ℝ)) := Real.exp_pos _
  nlinarith

private theorem factorial_add_eq_mul_prod (a j : Nat) :
    Nat.factorial (a + j) = Nat.factorial a * ∏ i ∈ Finset.range j, (a + 1 + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

/-- Exact cross-multiplied product ratio between `C(2r, r + j)` and `C(2r, r)` for `j ≤ r`. -/
theorem central_binom_shift_prod_eq {r j : Nat} (hjr : j ≤ r) :
    Nat.choose (2 * r) (r + j) * ∏ i ∈ Finset.range j, (r + 1 + i) =
      Nat.choose (2 * r) r * ∏ i ∈ Finset.range j, (r - j + 1 + i) := by
  have hchoose1 : Nat.choose (2 * r) (r + j) *
      (Nat.factorial (r + j) * Nat.factorial (r - j)) = Nat.factorial (2 * r) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r + j ≤ 2 * r by omega)
    rw [show 2 * r - (r + j) = r - j by omega] at h
    linarith
  have hchoose0 : Nat.choose (2 * r) r * (Nat.factorial r * Nat.factorial r) =
      Nat.factorial (2 * r) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    rw [show 2 * r - r = r by omega] at h
    linarith
  have hf_up : Nat.factorial (r + j) = Nat.factorial r * ∏ i ∈ Finset.range j, (r + 1 + i) :=
    factorial_add_eq_mul_prod r j
  have hf_dn : Nat.factorial r = Nat.factorial (r - j) * ∏ i ∈ Finset.range j, (r - j + 1 + i) := by
    have h := factorial_add_eq_mul_prod (r - j) j
    rwa [Nat.sub_add_cancel hjr] at h
  have hcomb : (Nat.factorial r * Nat.factorial (r - j)) *
      (Nat.choose (2 * r) (r + j) * ∏ i ∈ Finset.range j, (r + 1 + i)) =
      (Nat.factorial r * Nat.factorial (r - j)) *
      (Nat.choose (2 * r) r * ∏ i ∈ Finset.range j, (r - j + 1 + i)) := by
    calc (Nat.factorial r * Nat.factorial (r - j)) *
          (Nat.choose (2 * r) (r + j) * ∏ i ∈ Finset.range j, (r + 1 + i))
        = Nat.choose (2 * r) (r + j) *
            ((Nat.factorial r * ∏ i ∈ Finset.range j, (r + 1 + i)) * Nat.factorial (r - j)) := by
            ring
      _ = Nat.factorial (2 * r) := by rw [← hf_up, hchoose1]
      _ = Nat.choose (2 * r) r * (Nat.factorial r * Nat.factorial r) := hchoose0.symm
      _ = Nat.choose (2 * r) r * (Nat.factorial r *
            (Nat.factorial (r - j) * ∏ i ∈ Finset.range j, (r - j + 1 + i))) := by
            conv_lhs => rhs; rhs; rw [hf_dn]
      _ = (Nat.factorial r * Nat.factorial (r - j)) *
            (Nat.choose (2 * r) r * ∏ i ∈ Finset.range j, (r - j + 1 + i)) := by ring
  have hfac_pos : 0 < Nat.factorial r * Nat.factorial (r - j) :=
    Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (r - j))
  exact Nat.eq_of_mul_eq_mul_left hfac_pos hcomb

/-- Monotone ratio power lower bound `C(2r, r) * (r - 2t)^(2t) ≤ C(2r, r + j) * r^(2t)`
for every `j < 2t` with `2t ≤ r`. -/
theorem central_binom_shift_pow_lb {r t j : Nat} (hj2t : j ≤ 2 * t) (h2tr : 2 * t ≤ r) :
    Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t) ≤
      Nat.choose (2 * r) (r + j) * r ^ (2 * t) := by
  have hjr : j ≤ r := hj2t.trans h2tr
  have hprod_id := central_binom_shift_prod_eq hjr
  have hterm : ∀ i ∈ Finset.range j,
      (r + 1 + i) * (r - 2 * t) ≤ (r - j + 1 + i) * r := by
    intro i _
    have h1 : (r + 1 + i) * (r - 2 * t) ≤ (r + 1 + i) * (r - j) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (r + 1 + i) * (r - j) ≤ (r - j + 1 + i) * r := by
      have hid : (r - j + 1 + i) * r = (r + 1 + i) * (r - j) + j * (i + 1) := by
        zify [hjr]
        ring
      omega
    exact h1.trans h2
  have hprod_le : (∏ i ∈ Finset.range j, (r + 1 + i)) * (r - 2 * t) ^ j ≤
      (∏ i ∈ Finset.range j, (r - j + 1 + i)) * r ^ j := by
    calc (∏ i ∈ Finset.range j, (r + 1 + i)) * (r - 2 * t) ^ j
        = ∏ i ∈ Finset.range j, ((r + 1 + i) * (r - 2 * t)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range j, ((r - j + 1 + i) * r) :=
            Finset.prod_le_prod hterm
      _ = (∏ i ∈ Finset.range j, (r - j + 1 + i)) * r ^ j := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  let P := ∏ i ∈ Finset.range j, (r + 1 + i)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => by omega
  have hstep1 : P * (Nat.choose (2 * r) r * (r - 2 * t) ^ j) ≤
      P * (Nat.choose (2 * r) (r + j) * r ^ j) := by
    calc P * (Nat.choose (2 * r) r * (r - 2 * t) ^ j)
        = Nat.choose (2 * r) r * (P * (r - 2 * t) ^ j) := by ring
      _ ≤ Nat.choose (2 * r) r * ((∏ i ∈ Finset.range j, (r - j + 1 + i)) * r ^ j) :=
          Nat.mul_le_mul_left _ hprod_le
      _ = (Nat.choose (2 * r) r * ∏ i ∈ Finset.range j, (r - j + 1 + i)) * r ^ j := by ring
      _ = (Nat.choose (2 * r) (r + j) * P) * r ^ j := by rw [← hprod_id]
      _ = P * (Nat.choose (2 * r) (r + j) * r ^ j) := by ring
  have hj_pow : Nat.choose (2 * r) r * (r - 2 * t) ^ j ≤
      Nat.choose (2 * r) (r + j) * r ^ j :=
    Nat.le_of_mul_le_mul_left hstep1 hP_pos
  have hrem_pow : (r - 2 * t) ^ (2 * t - j) ≤ r ^ (2 * t - j) :=
    Nat.pow_le_pow_left (Nat.sub_le r (2 * t)) (2 * t - j)
  calc Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t)
      = (Nat.choose (2 * r) r * (r - 2 * t) ^ j) * (r - 2 * t) ^ (2 * t - j) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj2t]
    _ ≤ (Nat.choose (2 * r) (r + j) * r ^ j) * r ^ (2 * t - j) :=
          Nat.mul_le_mul hj_pow hrem_pow
    _ = Nat.choose (2 * r) (r + j) * r ^ (2 * t) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj2t]

/-- The block sum `∑_{j = t}^{2t - 1} C(2r, r + j)` is bounded above by `binomSum (2r) (r - t)`
whenever `2t ≤ r`. -/
theorem sum_ico_central_shift_le_binomSum {r t : Nat} (h2tr : 2 * t ≤ r) :
    (∑ j ∈ Finset.Ico t (2 * t), Nat.choose (2 * r) (r + j)) ≤ binomSum (2 * r) (r - t) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have himg_sub : (Finset.Ico t (2 * t)).image (fun j => r - j) ⊆ Finset.range (r - t + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun j : Nat => r - j) (Finset.Ico t (2 * t) : Set Nat) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
      dsimp only at hEq
      omega
    calc (∑ j ∈ Finset.Ico t (2 * t), Nat.choose (2 * r) (r + j))
        = ∑ j ∈ Finset.Ico t (2 * t), Nat.choose (2 * r) (r - j) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_Ico] at hj
            have hs := Nat.choose_symm (show r - j ≤ 2 * r by omega)
            rw [show 2 * r - (r - j) = r + j by omega] at hs
            exact hs
      _ = ∑ k ∈ (Finset.Ico t (2 * t)).image (fun j => r - j), Nat.choose (2 * r) k :=
            (Finset.sum_image hinj).symm
      _ ≤ ∑ k ∈ Finset.range (r - t + 1), Nat.choose (2 * r) k :=
            Finset.sum_le_sum_of_subset himg_sub
      _ = binomSum (2 * r) (r - t) := rfl

/-- Core exponential lower bound for `t ≥ 1` and `4 * t ≤ r`:
`((t : ℝ) / (2 * √r)) * exp(-8 * t^2 / r) ≤ binomSum (2r) (r - t) / 2^(2r)`. -/
theorem binomSum_tail_ge_t_div_two_sqrt_exp {r t : Nat} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (h4tr : 4 * t ≤ r) :
    ((t : ℝ) / (2 * Real.sqrt (r : ℝ))) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤
      (binomSum (2 * r) (r - t) : ℝ) / (2 : ℝ) ^ (2 * r) := by
  have h2tr : 2 * t ≤ r := by omega
  have hblock_nat :
      t * (Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t)) ≤
        binomSum (2 * r) (r - t) * r ^ (2 * t) := by
    have h1 : t * (Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t)) ≤
        ∑ j ∈ Finset.Ico t (2 * t), Nat.choose (2 * r) (r + j) * r ^ (2 * t) := by
      have hcard : (Finset.Ico t (2 * t)).card = t := by simp; omega
      calc t * (Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t))
          = ∑ _j ∈ Finset.Ico t (2 * t), (Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t)) := by
              rw [Finset.sum_const, hcard, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Ico t (2 * t), (Nat.choose (2 * r) (r + j) * r ^ (2 * t)) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_Ico] at hj
              exact central_binom_shift_pow_lb (Nat.le_of_lt hj.2) h2tr
    calc t * (Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t))
        ≤ ∑ j ∈ Finset.Ico t (2 * t), Nat.choose (2 * r) (r + j) * r ^ (2 * t) := h1
      _ = (∑ j ∈ Finset.Ico t (2 * t), Nat.choose (2 * r) (r + j)) * r ^ (2 * t) := by
            rw [Finset.sum_mul]
      _ ≤ binomSum (2 * r) (r - t) * r ^ (2 * t) :=
            Nat.mul_le_mul_right _ (sum_ico_central_shift_le_binomSum h2tr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ (2 * t) := pow_pos hr_pos (2 * t)
  have hblock_real :
      (t : ℝ) * (Nat.choose (2 * r) r : ℝ) * (1 - (2 * (t : ℝ)) / (r : ℝ)) ^ (2 * t) ≤
        (binomSum (2 * r) (r - t) : ℝ) := by
    have hcast : (t : ℝ) * ((Nat.choose (2 * r) r : ℝ) * ((r : ℝ) - 2 * (t : ℝ)) ^ (2 * t)) ≤
        (binomSum (2 * r) (r - t) : ℝ) * (r : ℝ) ^ (2 * t) := by
      have hsub : ((r - 2 * t : Nat) : ℝ) = (r : ℝ) - 2 * (t : ℝ) := by
        rw [Nat.cast_sub h2tr, Nat.cast_mul, Nat.cast_ofNat]
      have h0 : ((t * (Nat.choose (2 * r) r * (r - 2 * t) ^ (2 * t)) : Nat) : ℝ) ≤
          ((binomSum (2 * r) (r - t) * r ^ (2 * t) : Nat) : ℝ) := by exact_mod_cast hblock_nat
      simpa [Nat.cast_mul, Nat.cast_pow, hsub] using h0
    have hratio : (1 - (2 * (t : ℝ)) / (r : ℝ)) ^ (2 * t) * (r : ℝ) ^ (2 * t) =
        ((r : ℝ) - 2 * (t : ℝ)) ^ (2 * t) := by
      rw [← mul_pow]
      congr 1
      field_simp [ne_of_gt hr_pos]
    have hmul : ((t : ℝ) * (Nat.choose (2 * r) r : ℝ) *
        (1 - (2 * (t : ℝ)) / (r : ℝ)) ^ (2 * t)) * (r : ℝ) ^ (2 * t) ≤
        (binomSum (2 * r) (r - t) : ℝ) * (r : ℝ) ^ (2 * t) := by
      calc ((t : ℝ) * (Nat.choose (2 * r) r : ℝ) *
            (1 - (2 * (t : ℝ)) / (r : ℝ)) ^ (2 * t)) * (r : ℝ) ^ (2 * t)
          = (t : ℝ) * ((Nat.choose (2 * r) r : ℝ) *
              ((1 - (2 * (t : ℝ)) / (r : ℝ)) ^ (2 * t) * (r : ℝ) ^ (2 * t))) := by ring
        _ = (t : ℝ) * ((Nat.choose (2 * r) r : ℝ) * ((r : ℝ) - 2 * (t : ℝ)) ^ (2 * t)) := by
              rw [hratio]
        _ ≤ (binomSum (2 * r) (r - t) : ℝ) * (r : ℝ) ^ (2 * t) := hcast
    exact le_of_mul_le_mul_right hmul hrpow_pos
  have hx0 : (0 : ℝ) ≤ (2 * (t : ℝ)) / (r : ℝ) := by positivity
  have hx1 : (2 * (t : ℝ)) / (r : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)]
    have : (4 * t : ℝ) ≤ (r : ℝ) := by exact_mod_cast h4tr
    linarith
  have hexp1 : Real.exp (- (2 * ((2 * (t : ℝ)) / (r : ℝ)))) ≤ 1 - (2 * (t : ℝ)) / (r : ℝ) :=
    one_sub_ge_exp_neg_two_mul hx0 hx1
  have hexp_pow : Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤
      (1 - (2 * (t : ℝ)) / (r : ℝ)) ^ (2 * t) := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 (2 * t)
    have hrew : (Real.exp (- (2 * ((2 * (t : ℝ)) / (r : ℝ))))) ^ (2 * t) =
        Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [hrew] at hpow
  have hwallis := central_binom_real_lb hr
  have hsqrt_pos : (0 : ℝ) < 2 * Real.sqrt (r : ℝ) := by
    have : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    linarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := by positivity
  rw [le_div_iff₀ h2pow_pos]
  calc ((t : ℝ) / (2 * Real.sqrt (r : ℝ))) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) *
        (2 : ℝ) ^ (2 * r)
      ≤ ((t : ℝ) / (2 * Real.sqrt (r : ℝ))) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) *
        (2 * Real.sqrt (r : ℝ) * (Nat.choose (2 * r) r : ℝ)) :=
          mul_le_mul_of_nonneg_left hwallis (by positivity)
    _ = (t : ℝ) * (Nat.choose (2 * r) r : ℝ) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) := by
          field_simp [ne_of_gt hsqrt_pos]
    _ ≤ (t : ℝ) * (Nat.choose (2 * r) r : ℝ) * (1 - (2 * (t : ℝ)) / (r : ℝ)) ^ (2 * t) :=
          mul_le_mul_of_nonneg_left hexp_pow (by positivity)
    _ ≤ (binomSum (2 * r) (r - t) : ℝ) := hblock_real

/-- Direct small-`r` reverse binomial tail bound (`1 ≤ r ≤ 63`, `4 * t ≤ r`), achieving constant
`1 / 15` (and hence `1 / 25`) across all `1 ≤ r ≤ 63` including `r = 17`. -/
theorem os15_appB_lemma_2_4_small_r {r t : Nat} (hr1 : 1 ≤ r) (hr63 : r ≤ 63) (h4tr : 4 * t ≤ r) :
    ((1 : ℝ) / 15) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤
      (binomSum (2 * r) (r - t) : ℝ) / (2 : ℝ) ^ (2 * r) := by
  by_cases hbig : r ≤ 16 * t ^ 2
  · have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0; simp at hbig; omega
    have hmain := binomSum_tail_ge_t_div_two_sqrt_exp hr1 ht1 h4tr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    have h4t_ge : Real.sqrt (r : ℝ) ≤ 4 * (t : ℝ) := by
      have hcast : (r : ℝ) ≤ (4 * (t : ℝ)) ^ 2 := by
        have : (r : ℝ) ≤ 16 * (t : ℝ) ^ 2 := by exact_mod_cast hbig
        linarith
      calc Real.sqrt (r : ℝ) ≤ Real.sqrt ((4 * (t : ℝ)) ^ 2) := Real.sqrt_le_sqrt hcast
        _ = 4 * (t : ℝ) := Real.sqrt_sq (by positivity)
    have hcoeff : (1 : ℝ) / 15 ≤ (t : ℝ) / (2 * Real.sqrt (r : ℝ)) := by
      have h18 : (1 : ℝ) / 8 ≤ (t : ℝ) / (2 * Real.sqrt (r : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)]
        linarith
      linarith
    exact (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans hmain
  · have hlt64 : 16 * t ^ 2 < 64 := by omega
    have ht_le1 : t ≤ 1 := by nlinarith
    have hexp_le1 : Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ 8 * (t : ℝ) ^ 2 / (r : ℝ) := by positivity
      linarith
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := by positivity
    interval_cases t
    · have hsym := binomSum_symm_add (n := 2 * r) (k := r) (by omega)
      have hmono : binomSum (2 * r) (2 * r - 1 - r) ≤ binomSum (2 * r) r :=
        binomSum_mono (by omega)
      have hhalf_nat : 2 ^ (2 * r) ≤ 2 * binomSum (2 * r) r := by omega
      have hhalf_real : (1 : ℝ) / 2 ≤ (binomSum (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2pow_pos]
        have : ((2 : ℝ) ^ (2 * r)) ≤ 2 * (binomSum (2 * r) r : ℝ) := by exact_mod_cast hhalf_nat
        linarith
      calc ((1 : ℝ) / 15) * Real.exp (- (8 * ((0 : Nat) : ℝ) ^ 2 / (r : ℝ)))
          ≤ (1 / 15 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by norm_num)
        _ ≤ 1 / 2 := by norm_num
        _ ≤ (binomSum (2 * r) (r - 0) : ℝ) / (2 : ℝ) ^ (2 * r) := by simpa using hhalf_real
    · have hr4 : 4 ≤ r := by omega
      have hsym := binomSum_symm_add (n := 2 * r) (k := r) (by omega)
      have hidx : 2 * r - 1 - r = r - 1 := by omega
      rw [hidx] at hsym
      have hstep : binomSum (2 * r) r = binomSum (2 * r) (r - 1) + Nat.choose (2 * r) r := by
        dsimp only [binomSum]
        have hr_eq : r + 1 = (r - 1 + 1) + 1 := by omega
        rw [hr_eq, Finset.sum_range_succ, show r - 1 + 1 = r by omega]
      have h34 := central_binom_le_three_quarters_pow (show 2 ≤ r by omega)
      have h8_nat : 2 ^ (2 * r) ≤ 8 * binomSum (2 * r) (r - 1) := by omega
      have h8_real : (1 : ℝ) / 8 ≤ (binomSum (2 * r) (r - 1) : ℝ) / (2 : ℝ) ^ (2 * r) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) h2pow_pos]
        have : ((2 : ℝ) ^ (2 * r)) ≤ 8 * (binomSum (2 * r) (r - 1) : ℝ) := by
          exact_mod_cast h8_nat
        linarith
      calc ((1 : ℝ) / 15) * Real.exp (- (8 * ((1 : Nat) : ℝ) ^ 2 / (r : ℝ)))
          ≤ (1 / 15 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by norm_num)
        _ ≤ 1 / 8 := by norm_num
        _ ≤ (binomSum (2 * r) (r - 1) : ℝ) / (2 : ℝ) ^ (2 * r) := h8_real

/-- **Repaired `Appendix B Lemma 2.4` (Universal `1 / 25` Reverse Binomial Tail):**
For every `r ≥ 1` (`n = 2r`) and every `t : Nat` with `4 * t ≤ r` (`t ≤ n / 8`),
`(1 / 25) * exp(-8 * t^2 / r) ≤ binomSum (2r) (r - t) / 2^(2r)`
(equivalently `(1 / 25) * exp(-16 * t^2 / (2r))`). -/
theorem os15_appB_lemma_2_4_repaired {r t : Nat} (hr : 1 ≤ r) (h4tr : 4 * t ≤ r) :
    ((1 : ℝ) / 25) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤
      (binomSum (2 * r) (r - t) : ℝ) / (2 : ℝ) ^ (2 * r) := by
  by_cases hsmall : r ≤ 63
  · have h15 := os15_appB_lemma_2_4_small_r hr hsmall h4tr
    have hcoeff : (1 : ℝ) / 25 ≤ 1 / 15 := by norm_num
    exact (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans h15
  · have hr64 : 64 ≤ r := by omega
    by_cases hbig : r ≤ 16 * t ^ 2
    · have ht1 : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        subst ht0; simp at hbig; omega
      have hmain := binomSum_tail_ge_t_div_two_sqrt_exp hr ht1 h4tr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have h4t_ge : Real.sqrt (r : ℝ) ≤ 4 * (t : ℝ) := by
        have hcast : (r : ℝ) ≤ (4 * (t : ℝ)) ^ 2 := by
          have : (r : ℝ) ≤ 16 * (t : ℝ) ^ 2 := by exact_mod_cast hbig
          linarith
        calc Real.sqrt (r : ℝ) ≤ Real.sqrt ((4 * (t : ℝ)) ^ 2) := Real.sqrt_le_sqrt hcast
          _ = 4 * (t : ℝ) := Real.sqrt_sq (by positivity)
      have h18 : (1 : ℝ) / 8 ≤ (t : ℝ) / (2 * Real.sqrt (r : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)]
        linarith
      have hcoeff : (1 : ℝ) / 25 ≤ (t : ℝ) / (2 * Real.sqrt (r : ℝ)) := by linarith
      exact (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans hmain
    · let t₀ : Nat := Nat.ceil (Real.sqrt (r : ℝ) / 4)
      have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hr64)
      have ht0_ge_real : Real.sqrt (r : ℝ) / 4 ≤ (t₀ : ℝ) := Nat.le_ceil _
      have ht0_ge1 : 1 ≤ t₀ := by
        have : (2 : ℝ) ≤ (t₀ : ℝ) := by linarith
        exact_mod_cast (show (1 : ℝ) ≤ (t₀ : ℝ) by linarith)
      have ht0_lt : (t₀ : ℝ) ≤ (3 / 8 : ℝ) * Real.sqrt (r : ℝ) := by
        have hlt1 : (t₀ : ℝ) < Real.sqrt (r : ℝ) / 4 + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have h4t0_le_r : 4 * t₀ ≤ r := by
        have hr_eq : (r : ℝ) = Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) :=
          (Real.mul_self_sqrt hr_pos.le).symm
        have hreal : ((4 * t₀ : Nat) : ℝ) ≤ (r : ℝ) := by
          push_cast
          nlinarith
        exact_mod_cast hreal
      have ht_le_t0 : t ≤ t₀ := by
        have hcast : 16 * (t : ℝ) ^ 2 < (r : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hbig)
        have h4t_lt : 4 * (t : ℝ) < Real.sqrt (r : ℝ) := by
          by_contra hge
          push Not at hge
          have hsq := pow_le_pow_left₀ (by positivity) hge 2
          rw [Real.sq_sqrt hr_pos.le] at hsq
          linarith
        have : (t : ℝ) < (t₀ : ℝ) := by linarith
        exact_mod_cast this.le
      have hmain0 := binomSum_tail_ge_t_div_two_sqrt_exp hr ht0_ge1 h4t0_le_r
      have hcoeff0 : (1 : ℝ) / 8 ≤ (t₀ : ℝ) / (2 * Real.sqrt (r : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)]
        linarith
      have hexp_arg : 8 * (t₀ : ℝ) ^ 2 / (r : ℝ) ≤ 9 / 8 := by
        rw [div_le_iff₀ hr_pos]
        have hsq : (t₀ : ℝ) ^ 2 ≤ ((3 / 8 : ℝ) * Real.sqrt (r : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg t₀) ht0_lt 2
        have hsq_r : ((3 / 8 : ℝ) * Real.sqrt (r : ℝ)) ^ 2 = (9 / 64 : ℝ) * (r : ℝ) := by
          calc ((3 / 8 : ℝ) * Real.sqrt (r : ℝ)) ^ 2
              = (9 / 64 : ℝ) * (Real.sqrt (r : ℝ)) ^ 2 := by ring
            _ = (9 / 64 : ℝ) * (r : ℝ) := by rw [Real.sq_sqrt hr_pos.le]
        linarith
      have hexp0 : Real.exp (- (9 / 8 : ℝ)) ≤ Real.exp (- (8 * (t₀ : ℝ) ^ 2 / (r : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h25 := os15_exp_nine_eighths_gt_one_twentyfifth
      have hexp_le1 : Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have : (0 : ℝ) ≤ 8 * (t : ℝ) ^ 2 / (r : ℝ) := by positivity
        linarith
      have hmono_bs : (binomSum (2 * r) (r - t₀) : ℝ) / (2 : ℝ) ^ (2 * r) ≤
          (binomSum (2 * r) (r - t) : ℝ) / (2 : ℝ) ^ (2 * r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast binomSum_mono (show r - t₀ ≤ r - t by omega)
      calc ((1 : ℝ) / 25) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ)))
          ≤ (1 / 25 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by norm_num)
        _ ≤ (1 / 8 : ℝ) * Real.exp (- (9 / 8 : ℝ)) := by linarith
        _ ≤ ((t₀ : ℝ) / (2 * Real.sqrt (r : ℝ))) *
              Real.exp (- (8 * (t₀ : ℝ) ^ 2 / (r : ℝ))) :=
              mul_le_mul hcoeff0 hexp0 (Real.exp_pos _).le (by positivity)
        _ ≤ (binomSum (2 * r) (r - t₀) : ℝ) / (2 : ℝ) ^ (2 * r) := hmain0
        _ ≤ (binomSum (2 * r) (r - t) : ℝ) / (2 : ℝ) ^ (2 * r) := hmono_bs

/-! ## Section 3: Exponentially-Small-Error `MOD_q` Degree Lower Bound (`Prop 3.3` / `App B`) -/

/-- **General-Prime `2^(q-2)` Padding-Factor Witness:**
For `q ∈ {2, 3}`, `1 / (10q) ≤ 1 / (8 * 2^(q - 2))` holds cleanly (covering `Majority` for every
prime `p` by choosing `q = 2` when `p ≠ 2` and `q = 3` when `p = 2`), whereas at prime `q = 11 ≥ 10`,
`2^9 / 220 > 1` (`1 / 2^(11 - 1) < 1 / (20 * 11)`), motivating the explicit `2^(q - 2)` threshold
scaling for general primes `q ≠ p`. -/
theorem os15_general_prime_padding_factor_witness :
    ((1 : ℚ) / (10 * 2) ≤ 1 / (8 * 2 ^ (2 - 2))) ∧
    ((1 : ℚ) / (10 * 3) ≤ 1 / (8 * 2 ^ (3 - 2))) ∧
    ((1 : ℚ) < (2 : ℚ) ^ 9 / 220) ∧
    (∀ q : Nat, 11 ≤ q → (1 : ℚ) / (2 : ℚ) ^ (q - 1) < 1 / (20 * (q : ℚ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun q hq => ?_⟩
  have hpow : 20 * q < 2 ^ (q - 1) := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk1 : k - 1 + 1 = k := by omega
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← hk1, pow_succ']
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub, h2k]
      omega
  have hq_pos : (0 : ℚ) < 20 * (q : ℚ) := by positivity
  have hp_pos : (0 : ℚ) < (2 : ℚ) ^ (q - 1) := by positivity
  rw [one_div_lt_one_div hp_pos hq_pos]
  exact_mod_cast hpow

private theorem binomSum_mono_n (m k : Nat) : binomSum m k ≤ binomSum (m + 1) k := by
  apply Finset.sum_le_sum
  intro j _
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_left _ _

private theorem log_fifty_mul_pow_le_three_mul {q : Nat} (hq : 2 ≤ q) :
    Real.log (50 * (2 : ℝ) ^ (q - 2)) ≤ 3 * (q : ℝ) := by
  have hexp1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have h10 : (11 : ℝ) / 10 ≤ Real.exp (1 / 10 : ℝ) := by
      have h := Real.add_one_le_exp (1 / 10 : ℝ)
      linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 10) h10 10
    have hrew : (Real.exp (1 / 10 : ℝ)) ^ 10 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hrew] at hpow
    have hnum : (5 : ℝ) / 2 ≤ ((11 : ℝ) / 10) ^ 10 := by norm_num
    exact hnum.trans hpow
  have hexp5 : (50 : ℝ) < Real.exp 5 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) hexp1 5
    have hrew : (Real.exp 1) ^ 5 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hrew] at hpow
    have hnum : (50 : ℝ) < (5 / 2 : ℝ) ^ 5 := by norm_num
    exact hnum.trans_le hpow
  have hexp_2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have hpow2 : (2 : ℝ) ^ (q - 2) ≤ Real.exp ((q - 2 : Nat) : ℝ) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp_2 (q - 2)
    have hr : (Real.exp 1) ^ (q - 2) = Real.exp ((q - 2 : Nat) : ℝ) := by
      rw [← Real.exp_nat_mul]; simp
    rwa [hr] at hp
  have hprod_le : 50 * (2 : ℝ) ^ (q - 2) ≤ Real.exp (3 * (q : ℝ)) := by
    calc 50 * (2 : ℝ) ^ (q - 2)
        ≤ Real.exp 5 * Real.exp ((q - 2 : Nat) : ℝ) :=
          mul_le_mul hexp5.le hpow2 (by positivity) (Real.exp_pos 5).le
      _ = Real.exp (5 + ((q - 2 : Nat) : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (3 * (q : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [Nat.cast_sub hq]
          push_cast
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith
  rw [← Real.log_exp (3 * (q : ℝ))]
  exact Real.log_le_log (by positivity) hprod_le

/-- **Core Exponentially-Small-Error `MOD_q` Degree Lower Bound (`Prop 3.3` / `App B Prop 2.1`,
Nonzero-Residue Polarity `modQBool`):**
For any distinct primes `p ≠ q`, any `n ≥ 2 * q + 64`, any `ε ∈ [2^(-n), 1 / (8 * 2^(q - 2))]`,
and any `P ∈ PolyLe (ZMod p) n d` with uniform error fraction `|errSet P (modQFun)| / 2^n ≤ ε`,
`d ≥ (1 / (16 * q)) * √(n * log(1 / ε))`. -/
theorem os15_prop_3_3_modQ_low_error_deg_lb {p q n d : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (hn : 2 * q + 64 ≤ n)
    {ε : ℝ} (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε)
    (hε_hi : ε ≤ 1 / (8 * (2 : ℝ) ^ (q - 2)))
    (P : FuncSpace (ZMod p) n) (hP : P ∈ PolyLe (ZMod p) n d)
    (herr : ((errSet P (modQFun (ZMod p) q n)).card : ℝ) ≤ ε * (2 : ℝ) ^ n) :
    ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (d : ℝ) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hqn : q - 2 ≤ n := by omega
  have hndiv : ¬ p ∣ q := by
    intro hdvd
    rcases hq.eq_one_or_self_of_dvd p hdvd with hp1 | hpq
    · exact (Fact.out : p.Prime).ne_one hp1
    · exact hne hpq
  have hrF : (q : ZMod p) ≠ 0 := fun h0 => hndiv ((ZMod.natCast_eq_zero_iff q p).mp h0)
  let S : Finset (Cube n) := (errSet P (modQFun (ZMod p) q n))ᶜ
  have hagree : ∀ x ∈ S, P x = modQFun (ZMod p) q n x := by
    intro x hx
    simp only [S, Finset.mem_compl, errSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hx
    exact hx
  have hSc : Sᶜ = errSet P (modQFun (ZMod p) q n) := compl_compl _
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  -- Step 1: Rule out `4 * (d + 2)^2 ≤ n - (q - 2) + 1` via `smol93_modQ_error_fraction_ge` (`c = 2`).
  have hd_base : n - (q - 2) + 1 < 4 * (d + 2) ^ 2 := by
    by_contra hle
    push Not at hle
    have hfrac := smol93_modQ_error_fraction_ge (ZMod p) (c := 2) hq2 hqn hq2 (dvd_refl q) hrF
      (by simpa using hle) P hP S hagree
    rw [hSc] at hfrac
    have hfrac_r : ((2 : ℝ) ^ n) ≤ 4 * (2 : ℝ) ^ (q - 2) *
        ((errSet P (modQFun (ZMod p) q n)).card : ℝ) := by
      have h0 : (((2 - 1) * 2 ^ n : Nat) : ℝ) ≤
          ((2 * 2 * 2 ^ (q - 2) * (errSet P (modQFun (ZMod p) q n)).card : Nat) : ℝ) := by
        exact_mod_cast hfrac
      simpa [Nat.cast_mul, Nat.cast_pow] using h0
    have h1 : (2 : ℝ) ^ n ≤ 4 * (2 : ℝ) ^ (q - 2) * (ε * (2 : ℝ) ^ n) :=
      hfrac_r.trans (mul_le_mul_of_nonneg_left herr (by positivity))
    have h2 : (4 * (2 : ℝ) ^ (q - 2) * ε) * (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (q - 2) := by positivity
      have h8 := (le_div_iff₀ (show (0 : ℝ) < 8 * (2 : ℝ) ^ (q - 2) by positivity)).mp hε_hi
      linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  have hd_ge3 : 3 ≤ d := by
    have : 65 < 4 * (d + 2) ^ 2 := by omega
    by_contra hlt
    have hd2 : d ≤ 2 := by omega
    have : 4 * (d + 2) ^ 2 ≤ 64 := by nlinarith
    omega
  have hd_sq_n32 : (n : ℝ) ≤ 32 * (d : ℝ) ^ 2 := by
    have hn_half : n ≤ 2 * (n - (q - 2) + 1) := by omega
    have h2d : d + 2 ≤ 2 * d := by omega
    have hnat : n ≤ 32 * d ^ 2 := by
      calc n ≤ 2 * (n - (q - 2) + 1) := hn_half
        _ ≤ 2 * (4 * (d + 2) ^ 2) := Nat.mul_le_mul_left 2 (Nat.le_of_lt hd_base)
        _ ≤ 2 * (4 * (2 * d) ^ 2) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2d 2))
        _ = 32 * d ^ 2 := by ring
    exact_mod_cast hnat
  -- Step 2: Split on `ε ≥ C_q^2` vs `ε < C_q^2`, where `C_q = 1 / (50 * 2^(q - 2))`.
  let Cq : ℝ := 1 / (50 * (2 : ℝ) ^ (q - 2))
  have hCq_pos : 0 < Cq := by positivity
  by_cases hmod_eps : Cq ^ 2 ≤ ε
  · have hinv : 1 / ε ≤ (50 * (2 : ℝ) ^ (q - 2)) ^ 2 := by
      have h1 : 1 / ε ≤ 1 / (Cq ^ 2) :=
        one_div_le_one_div_of_le (sq_pos_of_pos hCq_pos) hmod_eps
      have h2 : 1 / (Cq ^ 2) = (50 * (2 : ℝ) ^ (q - 2)) ^ 2 := by
        dsimp only [Cq]
        field_simp
      rwa [h2] at h1
    have hlog_le : Real.log (1 / ε) ≤ 6 * (q : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hinv
      rw [Real.log_pow] at h1
      have h2 := log_fifty_mul_pow_le_three_mul hq2
      push_cast at h1
      linarith
    have hprod_le : (n : ℝ) * Real.log (1 / ε) ≤ (256 * (q : ℝ) ^ 2) * (d : ℝ) ^ 2 := by
      have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have h192 : (192 : ℝ) * (q : ℝ) ≤ 256 * (q : ℝ) ^ 2 := by nlinarith
      calc (n : ℝ) * Real.log (1 / ε)
          ≤ (32 * (d : ℝ) ^ 2) * (6 * (q : ℝ)) :=
            mul_le_mul hd_sq_n32 hlog_le
              (Real.log_nonneg (one_le_div hε_pos |>.mpr (hε_hi.trans (by
                have : (1 : ℝ) ≤ 8 * (2 : ℝ) ^ (q - 2) := by
                  have : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := one_le_pow₀ (by norm_num)
                  linarith
                exact div_le_one_of_le₀ this (by positivity)))))
              (by positivity)
        _ = (192 * (q : ℝ)) * (d : ℝ) ^ 2 := by ring
        _ ≤ (256 * (q : ℝ) ^ 2) * (d : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h192 (sq_nonneg _)
    have hq_pos : (0 : ℝ) < 16 * (q : ℝ) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hq_pos]
    have hsq : (Real.sqrt ((n : ℝ) * Real.log (1 / ε))) ^ 2 ≤ ((d : ℝ) * (16 * (q : ℝ))) ^ 2 := by
      have hnn : 0 ≤ (n : ℝ) * Real.log (1 / ε) := by
        apply mul_nonneg (Nat.cast_nonneg n)
        apply Real.log_nonneg
        rw [one_le_div hε_pos]
        exact hε_hi.trans (div_le_one_of_le₀
          (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := one_le_pow₀ (by norm_num); linarith)
          (by positivity))
      rw [Real.sq_sqrt hnn]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  · push Not at hmod_eps
    let m : Nat := n - (q - 2)
    let r : Nat := m / 2
    have hm64 : 64 ≤ m := by omega
    have hr32 : 32 ≤ r := by omega
    let t : Nat := d / 2 + 1
    by_cases ht_large : r < 4 * t
    · have hd_lin : n ≤ 32 * d := by omega
      have hinv : 1 / ε ≤ (2 : ℝ) ^ n :=
        (div_le_iff₀ hε_pos).mpr (by
          have := (div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)).mp hε_lo
          linarith)
      have hlog_n : Real.log (1 / ε) ≤ (n : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hinv
        rw [Real.log_pow] at h1
        have hln2 : Real.log 2 ≤ 1 := by
          rw [← Real.log_exp 1]
          apply Real.log_le_log (by norm_num)
          have h := Real.add_one_le_exp 1
          linarith
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hprod : (n : ℝ) * Real.log (1 / ε) ≤ (256 * (q : ℝ) ^ 2) * (d : ℝ) ^ 2 := by
        have hd_r : (n : ℝ) ≤ 32 * (d : ℝ) := by exact_mod_cast hd_lin
        have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        calc (n : ℝ) * Real.log (1 / ε)
            ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg n)
          _ ≤ (32 * (d : ℝ)) * (32 * (d : ℝ)) :=
              mul_le_mul hd_r hd_r (Nat.cast_nonneg n) (by positivity)
          _ = 1024 * (d : ℝ) ^ 2 := by ring
          _ ≤ (256 * (q : ℝ) ^ 2) * (d : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hq_pos : (0 : ℝ) < 16 * (q : ℝ) := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hq_pos]
      have hnn : 0 ≤ (n : ℝ) * Real.log (1 / ε) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg ((one_le_div hε_pos).mpr
          (hmod_eps.le.trans (by
            have : Cq ≤ 1 := div_le_one_of_le₀
              (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := one_le_pow₀ (by norm_num); linarith)
              (by positivity)
            nlinarith))))
      have hsq : (Real.sqrt ((n : ℝ) * Real.log (1 / ε))) ^ 2 ≤
          ((d : ℝ) * (16 * (q : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt hnn]; linarith
      exact le_of_sq_le_sq hsq (by positivity)
    · push Not at ht_large
      have hsmol := smol93_distinct_prime_modQ_approx_lb_zmod hq hne hqn P hP S hagree
      rw [hSc] at hsmol
      have hlt_m : (m + d) / 2 < m := by omega
      have hcompl := pow_two_sub_binomSum hlt_m
      change 2 ^ m - binomSum m ((m + d) / 2) ≤ (errSet P (modQFun (ZMod p) q n)).card at hsmol
      rw [hcompl] at hsmol
      have hbs_ge : binomSum (2 * r) (r - t) ≤ binomSum m (m - 1 - (m + d) / 2) := by
        have hidx : r - t ≤ m - 1 - (m + d) / 2 := by omega
        have h1 : binomSum (2 * r) (r - t) ≤ binomSum (2 * r) (m - 1 - (m + d) / 2) :=
          binomSum_mono hidx
        by_cases hev : m % 2 = 0
        · have hm_eq : 2 * r = m := by omega
          simpa only [hm_eq] using h1
        · have hm_eq : m = 2 * r + 1 := by omega
          exact h1.trans (hm_eq ▸ binomSum_mono_n (2 * r) _)
      have hcard_ge : (binomSum (2 * r) (r - t) : ℝ) ≤ ε * (2 : ℝ) ^ n := by
        have hnat : binomSum (2 * r) (r - t) ≤ (errSet P (modQFun (ZMod p) q n)).card :=
          hbs_ge.trans hsmol
        exact (show (binomSum (2 * r) (r - t) : ℝ) ≤ _ by exact_mod_cast hnat).trans herr
      have htail := os15_appB_lemma_2_4_repaired (show 1 ≤ r by omega) ht_large
      have h2n_le : (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ (q - 2) * (2 : ℝ) ^ (2 * r) := by
        have hn_le : n ≤ (q - 2) + 2 * r + 1 := by omega
        have hp_nat : 2 ^ n ≤ 2 * 2 ^ (q - 2) * 2 ^ (2 * r) := by
          calc 2 ^ n ≤ 2 ^ ((q - 2) + 2 * r + 1) := Nat.pow_le_pow_right (by decide) hn_le
            _ = 2 * 2 ^ (q - 2) * 2 ^ (2 * r) := by rw [pow_add, pow_add, pow_one]; ring
        exact_mod_cast hp_nat
      have hexp_le_eps : Cq * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤ ε := by
        have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := by positivity
        have h1 : ((1 : ℝ) / 25) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) * (2 : ℝ) ^ (2 * r) ≤
            ε * (2 * (2 : ℝ) ^ (q - 2) * (2 : ℝ) ^ (2 * r)) := by
          calc ((1 : ℝ) / 25) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) * (2 : ℝ) ^ (2 * r)
              ≤ (binomSum (2 * r) (r - t) : ℝ) := (le_div_iff₀ h2r_pos).mp htail
            _ ≤ ε * (2 : ℝ) ^ n := hcard_ge
            _ ≤ ε * (2 * (2 : ℝ) ^ (q - 2) * (2 : ℝ) ^ (2 * r)) :=
                mul_le_mul_of_nonneg_left h2n_le hε_pos.le
        have h2 : ((1 : ℝ) / 25) * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤
            ε * (2 * (2 : ℝ) ^ (q - 2)) :=
          le_of_mul_le_mul_right (by linarith) h2r_pos
        have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (q - 2) := by positivity
        have h3 : (((1 : ℝ) / 25) / (2 * (2 : ℝ) ^ (q - 2))) *
            Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
          exact h2
        have hCq_eq : ((1 : ℝ) / 25) / (2 * (2 : ℝ) ^ (q - 2)) = Cq := by
          dsimp only [Cq]; ring
        rwa [hCq_eq] at h3
      have hlog_half : (1 / 2 : ℝ) * Real.log (1 / ε) ≤ 8 * (t : ℝ) ^ 2 / (r : ℝ) := by
        have hratio : Cq / ε ≤ Real.exp (8 * (t : ℝ) ^ 2 / (r : ℝ)) := by
          have hexp_pos : 0 < Real.exp (8 * (t : ℝ) ^ 2 / (r : ℝ)) := Real.exp_pos _
          have hprod : Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) *
              Real.exp (8 * (t : ℝ) ^ 2 / (r : ℝ)) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          rw [div_le_iff₀ hε_pos]
          calc Cq = Cq * (Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ))) *
                Real.exp (8 * (t : ℝ) ^ 2 / (r : ℝ))) := by rw [hprod, mul_one]
            _ = (Cq * Real.exp (- (8 * (t : ℝ) ^ 2 / (r : ℝ)))) *
                Real.exp (8 * (t : ℝ) ^ 2 / (r : ℝ)) := by ring
            _ ≤ ε * Real.exp (8 * (t : ℝ) ^ 2 / (r : ℝ)) :=
                mul_le_mul_of_nonneg_right hexp_le_eps hexp_pos.le
            _ = Real.exp (8 * (t : ℝ) ^ 2 / (r : ℝ)) * ε := mul_comm _ _
        have hsq_ratio : 1 / ε ≤ (Cq / ε) ^ 2 := by
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos hε_pos)]
          have : 1 / ε * ε ^ 2 = ε := by field_simp [ne_of_gt hε_pos]
          rw [this]
          exact hmod_eps.le
        have hlog1 := Real.log_le_log (by positivity) hsq_ratio
        rw [Real.log_pow] at hlog1
        have hlog2 := Real.log_le_log (div_pos hCq_pos hε_pos) hratio
        rw [Real.log_exp] at hlog2
        push_cast at hlog1
        linarith
      have ht_le_d : t ≤ d := by omega
      have hn_le_4r : n ≤ 4 * r := by omega
      have hprod : (n : ℝ) * Real.log (1 / ε) ≤ (256 * (q : ℝ) ^ 2) * (d : ℝ) ^ 2 := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have h1 : (r : ℝ) * Real.log (1 / ε) ≤ 16 * (t : ℝ) ^ 2 := by
          have := (le_div_iff₀ hr_pos).mp hlog_half
          linarith
        have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr
          (hmod_eps.le.trans (by
            have : Cq ≤ 1 := div_le_one_of_le₀
              (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := one_le_pow₀ (by norm_num); linarith)
              (by positivity)
            nlinarith)))
        have htd_r : (t : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg t) (by exact_mod_cast ht_le_d) 2
        have hnr : (n : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hn_le_4r
        have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        calc (n : ℝ) * Real.log (1 / ε)
            ≤ (4 * (r : ℝ)) * Real.log (1 / ε) := mul_le_mul_of_nonneg_right hnr hlog_nn
          _ = 4 * ((r : ℝ) * Real.log (1 / ε)) := by ring
          _ ≤ 4 * (16 * (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ 64 * (d : ℝ) ^ 2 := by linarith
          _ ≤ (256 * (q : ℝ) ^ 2) * (d : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hq_pos : (0 : ℝ) < 16 * (q : ℝ) := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hq_pos]
      have hnn : 0 ≤ (n : ℝ) * Real.log (1 / ε) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg ((one_le_div hε_pos).mpr
          (hmod_eps.le.trans (by
            have : Cq ≤ 1 := div_le_one_of_le₀
              (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := one_le_pow₀ (by norm_num); linarith)
              (by positivity)
            nlinarith))))
      have hsq : (Real.sqrt ((n : ℝ) * Real.log (1 / ε))) ^ 2 ≤
          ((d : ℝ) * (16 * (q : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt hnn]; linarith
      exact le_of_sq_le_sq hsq (by positivity)

/-- **Dual-Polarity Exponentially-Small-Error `MOD_q` Degree Lower Bound (`Prop 3.3`, Zero-Residue
Polarity `modQZeroBool`, Matching `MOD_q^n(x) = [q ∣ |x|_1]`):**
Same degree lower bound `d ≥ (1 / (16 * q)) * √(n * log(1 / ε))` for `modQZeroFun`. -/
theorem os15_prop_3_3_modQZero_low_error_deg_lb {p q n d : Nat} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (hn : 2 * q + 64 ≤ n)
    {ε : ℝ} (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε)
    (hε_hi : ε ≤ 1 / (8 * (2 : ℝ) ^ (q - 2)))
    (P : FuncSpace (ZMod p) n) (hP : P ∈ PolyLe (ZMod p) n d)
    (herr : ((errSet P (modQZeroFun (ZMod p) q n)).card : ℝ) ≤ ε * (2 : ℝ) ^ n) :
    ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (d : ℝ) := by
  have h1mP : (1 - P) ∈ PolyLe (ZMod p) n d :=
    Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n d) hP
  have herr_eq : errSet (1 - P) (modQFun (ZMod p) q n) =
      errSet P (modQZeroFun (ZMod p) q n) := by
    ext x
    have hrel := congrFun (modQZeroFun_eq_one_sub_modQFun (ZMod p) q n) x
    simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, Pi.one_apply]
      at hrel ⊢
    rw [hrel]
    constructor <;> intro hne_x heq_x <;> apply hne_x
    · rw [heq_x]; ring
    · linear_combination -heq_x
  rw [← herr_eq] at herr
  exact os15_prop_3_3_modQ_low_error_deg_lb hq hne hn hε_lo hε_hi (1 - P) h1mP herr

/-- Verbatim `Proposition 3.3` for `q ∈ {2, 3}` (`p ≠ q`) under `ε ∈ [2^(-n), 1 / (10 * q)]`. -/
theorem os15_prop_3_3_q_two_or_three {p q n d : Nat} [Fact p.Prime]
    (hq : q = 2 ∨ q = 3) (hne : p ≠ q) (hn : 2 * q + 64 ≤ n)
    {ε : ℝ} (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε)
    (hε_hi : ε ≤ 1 / (10 * (q : ℝ)))
    (P : FuncSpace (ZMod p) n) (hP : P ∈ PolyLe (ZMod p) n d)
    (herr : ((errSet P (modQZeroFun (ZMod p) q n)).card : ℝ) ≤ ε * (2 : ℝ) ^ n) :
    ((1 : ℝ) / (16 * (q : ℝ))) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ (d : ℝ) := by
  rcases hq with rfl | rfl
  · exact os15_prop_3_3_modQZero_low_error_deg_lb Nat.prime_two hne hn hε_lo
      (hε_hi.trans (by norm_num)) P hP herr
  · exact os15_prop_3_3_modQZero_low_error_deg_lb Nat.prime_three hne hn hε_lo
      (hε_hi.trans (by norm_num)) P hP herr

/-! ## Section 4: Low-Error `AC⁰[p]` Probabilistic Polynomials (`Prop 3.4` / `App C`) -/

/-- **Fermat `{0, 1}` Boolean Normalization (`fermatNormalize`):**
Raises every sample polynomial `P.poly ω` over `ZMod p` to the `(p - 1)`-st power so that its
outputs lie strictly in `{0, 1} ⊆ ZMod p` on every seed and every input, multiplying degree by
`p - 1` while preserving (or improving) pointwise error. -/
def fermatNormalize {p n D : Nat} [Fact p.Prime]
    (P : ProbPoly (ZMod p) n D) : ProbPoly (ZMod p) n ((p - 1) * D) where
  Ω := P.Ω
  fintypeΩ := P.fintypeΩ
  nonemptyΩ := P.nonemptyΩ
  poly := fun ω => (P.poly ω) ^ (p - 1)
  deg_le := fun ω => polyLe_pow_mem (ZMod p) (P.deg_le ω) (p - 1)

/-- Every sample polynomial of `fermatNormalize P` is strictly `{0, 1}`-valued on `{0, 1}^n`. -/
theorem fermatNormalize_boolean {p n D : Nat} [Fact p.Prime]
    (P : ProbPoly (ZMod p) n D) (ω : P.Ω) (x : Cube n) :
    (fermatNormalize P).poly ω x = 0 ∨ (fermatNormalize P).poly ω x = 1 := by
  change (P.poly ω x) ^ (p - 1) = 0 ∨ (P.poly ω x) ^ (p - 1) = 1
  rw [zmod_pow_pred_eq_ite]
  by_cases h : P.poly ω x = 0 <;> simp [h]

/-- Fermat `{0, 1}` normalization never increases pointwise `HasProbPolyError`. -/
theorem fermatNormalize_error {p n D : Nat} [Fact p.Prime]
    {P : ProbPoly (ZMod p) n D} {f : Cube n → Bool} {eps : ℚ}
    (h : HasProbPolyError P f eps) :
    HasProbPolyError (fermatNormalize P) f eps := by
  intro x
  have hsub : Finset.univ.filter (fun ω : P.Ω =>
      (P.poly ω x) ^ (p - 1) ≠ boolToField (ZMod p) (f x)) ⊆
      Finset.univ.filter (fun ω : P.Ω =>
        P.poly ω x ≠ boolToField (ZMod p) (f x)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro heq
    apply hω
    rw [heq]
    have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    cases f x <;> simp [zero_pow hp1]
  have hcard : ((Finset.univ.filter (fun ω : P.Ω =>
      (P.poly ω x) ^ (p - 1) ≠ boolToField (ZMod p) (f x))).card : ℚ) ≤
      ((Finset.univ.filter (fun ω : P.Ω =>
        P.poly ω x ≠ boolToField (ZMod p) (f x))).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (h x)

/-- Top-layer split polynomial for wire `w` of `C : AC0pDagCircuit n p`: traverses outer `.not`
gates with zero degree/error blowup, then evaluates the top non-negation gate with an independent
4-trial coin `rTop` over the shared internal seed `ω₁ : SeedSpace p n C.numGates ℓ₁`. -/
def topSplitWire {n p ℓ₁ : Nat} (C : AC0pDagCircuit n p)
    (ω₁ : SeedSpace p n C.numGates ℓ₁)
    (rTop : Fin 4 → Fin (n + C.numGates) → ZMod p)
    (w : Fin (n + C.numGates)) : FuncSpace (ZMod p) n :=
  if h : w.val < n then
    fun x => boolToField (ZMod p) (x ⟨w.val, h⟩)
  else
    let i : Fin C.numGates := ⟨w.val - n, by omega⟩
    match C.gates i with
    | .const b => fun _ => boolToField (ZMod p) b
    | .not u => 1 - topSplitWire C ω₁ rTop ⟨u.val, by omega⟩
    | .modP ws => (∑ u ∈ ws, C.approxWire ω₁ ⟨u.val, by omega⟩) ^ (p - 1)
    | .bigOr ws =>
        1 - ∏ t : Fin 4,
          (1 - (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
            C.approxWire ω₁ ⟨u.val, by omega⟩) ^ (p - 1))
    | .bigAnd ws =>
        ∏ t : Fin 4,
          (1 - (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
            (1 - C.approxWire ω₁ ⟨u.val, by omega⟩)) ^ (p - 1))
termination_by w.val

private theorem topSplitWire_mem_polyLe {n p ℓ₁ d : Nat} [Fact p.Prime]
    (hℓ₁ : 1 ≤ ℓ₁) (hd : 1 ≤ d) (C : AC0pDagCircuit n p)
    (ω₁ : SeedSpace p n C.numGates ℓ₁)
    (rTop : Fin 4 → Fin (n + C.numGates) → ZMod p)
    (w : Fin (n + C.numGates)) (hw : C.wireDepth w ≤ d) :
    topSplitWire C ω₁ rTop w ∈
      PolyLe (ZMod p) n (4 * (p - 1) * (ℓ₁ * (p - 1)) ^ (d - 1)) := by
  let D_sub := (ℓ₁ * (p - 1)) ^ (d - 1)
  have hp1 : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hD1 : 1 ≤ 4 * (p - 1) * D_sub := by
    have : 1 ≤ D_sub := Nat.one_le_pow _ _ (Nat.mul_pos hℓ₁ hp1)
    nlinarith
  induction hval : w.val using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    unfold topSplitWire
    unfold AC0pDagCircuit.wireDepth at hw
    split_ifs with hlt
    · exact polyLe_mono (ZMod p) hD1 (coord_mem_polyLe (ZMod p) ⟨w.val, hlt⟩)
    · simp only [hlt, ↓reduceDIte] at hw
      have hi_lt : w.val - n < C.numGates := by omega
      dsimp only
      cases hg : C.gates ⟨w.val - n, hi_lt⟩ with
      | const b =>
        exact const_mem_polyLe (ZMod p) n _ (boolToField (ZMod p) b)
      | not u =>
        rw [hg] at hw
        have hu_lt : u.val < m := by have := u.isLt; dsimp only at this; omega
        have ihu := ih u.val hu_lt ⟨u.val, by omega⟩ hw rfl
        exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _) ihu
      | modP ws =>
        rw [hg] at hw
        dsimp only at hw
        have hchild : ∀ u ∈ ws, C.approxWire ω₁ ⟨u.val, by omega⟩ ∈ PolyLe (ZMod p) n D_sub := by
          intro u hu
          have hdu : C.wireDepth ⟨u.val, by omega⟩ ≤ d - 1 := by
            have hle := Finset.le_sup (f := fun v : Fin (n + (w.val - n)) =>
              C.wireDepth ⟨v.val, by omega⟩) hu
            omega
          exact polyLe_mono (ZMod p)
            (Nat.pow_le_pow_right (Nat.mul_pos hℓ₁ hp1) hdu)
            (C.approxWire_mem_polyLe hℓ₁ ω₁ _)
        have hsum : (∑ u ∈ ws, C.approxWire ω₁ ⟨u.val, by omega⟩) ∈ PolyLe (ZMod p) n D_sub :=
          Submodule.sum_mem _ hchild
        have hpow := polyLe_pow_mem (ZMod p) hsum (p - 1)
        have hdeg_le : (p - 1) * D_sub ≤ 4 * (p - 1) * D_sub := by nlinarith
        exact polyLe_mono (ZMod p) hdeg_le hpow
      | bigOr ws =>
        rw [hg] at hw
        dsimp only at hw
        have hchild : ∀ u ∈ ws, C.approxWire ω₁ ⟨u.val, by omega⟩ ∈ PolyLe (ZMod p) n D_sub := by
          intro u hu
          have hdu : C.wireDepth ⟨u.val, by omega⟩ ≤ d - 1 := by
            have hle := Finset.le_sup (f := fun v : Fin (n + (w.val - n)) =>
              C.wireDepth ⟨v.val, by omega⟩) hu
            omega
          exact polyLe_mono (ZMod p)
            (Nat.pow_le_pow_right (Nat.mul_pos hℓ₁ hp1) hdu)
            (C.approxWire_mem_polyLe hℓ₁ ω₁ _)
        have hfac : ∀ t ∈ (Finset.univ : Finset (Fin 4)),
            (1 - (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
              C.approxWire ω₁ ⟨u.val, by omega⟩) ^ (p - 1)) ∈
              PolyLe (ZMod p) n ((p - 1) * D_sub) := by
          intro t _
          have hlin : (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
              C.approxWire ω₁ ⟨u.val, by omega⟩) ∈ PolyLe (ZMod p) n D_sub :=
            Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (hchild u hu)
          exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _)
            (polyLe_pow_mem (ZMod p) hlin (p - 1))
        have hprod := polyLe_prod_mem (ZMod p) (Finset.univ : Finset (Fin 4))
          (fun t => 1 - (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
            C.approxWire ω₁ ⟨u.val, by omega⟩) ^ (p - 1))
          (fun _ => (p - 1) * D_sub) hfac
        have hdeg : (∑ _t ∈ (Finset.univ : Finset (Fin 4)), (p - 1) * D_sub) ≤
            4 * (p - 1) * D_sub := by
          simp [Finset.sum_const, Nat.mul_assoc]
        exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _)
          (polyLe_mono (ZMod p) hdeg hprod)
      | bigAnd ws =>
        rw [hg] at hw
        dsimp only at hw
        have hchild : ∀ u ∈ ws, C.approxWire ω₁ ⟨u.val, by omega⟩ ∈ PolyLe (ZMod p) n D_sub := by
          intro u hu
          have hdu : C.wireDepth ⟨u.val, by omega⟩ ≤ d - 1 := by
            have hle := Finset.le_sup (f := fun v : Fin (n + (w.val - n)) =>
              C.wireDepth ⟨v.val, by omega⟩) hu
            omega
          exact polyLe_mono (ZMod p)
            (Nat.pow_le_pow_right (Nat.mul_pos hℓ₁ hp1) hdu)
            (C.approxWire_mem_polyLe hℓ₁ ω₁ _)
        have hfac : ∀ t ∈ (Finset.univ : Finset (Fin 4)),
            (1 - (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
              (1 - C.approxWire ω₁ ⟨u.val, by omega⟩)) ^ (p - 1)) ∈
              PolyLe (ZMod p) n ((p - 1) * D_sub) := by
          intro t _
          have hlin : (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
              (1 - C.approxWire ω₁ ⟨u.val, by omega⟩)) ∈ PolyLe (ZMod p) n D_sub :=
            Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _
              (Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _) (hchild u hu))
          exact Submodule.sub_mem _ (one_mem_polyLe (ZMod p) n _)
            (polyLe_pow_mem (ZMod p) hlin (p - 1))
        have hprod := polyLe_prod_mem (ZMod p) (Finset.univ : Finset (Fin 4))
          (fun t => 1 - (∑ u ∈ ws, (rTop t ⟨u.val, by omega⟩) •
            (1 - C.approxWire ω₁ ⟨u.val, by omega⟩)) ^ (p - 1))
          (fun _ => (p - 1) * D_sub) hfac
        have hdeg : (∑ _t ∈ (Finset.univ : Finset (Fin 4)), (p - 1) * D_sub) ≤
            4 * (p - 1) * D_sub := by
          simp [Finset.sum_const, Nat.mul_assoc]
        exact polyLe_mono (ZMod p) hdeg hprod

private theorem topSplitWire_pointwise_bad_bound {n p ℓ₁ : Nat} [Fact p.Prime]
    (C : AC0pDagCircuit n p) (w : Fin (n + C.numGates)) (x : Cube n) :
    let Ω₁ := SeedSpace p n C.numGates ℓ₁
    let Ω₂ := Fin 4 → Fin (n + C.numGates) → ZMod p
    16 * p ^ ℓ₁ * (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
      topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w))).card ≤
      (16 * C.size + p ^ ℓ₁) * Fintype.card (Ω₁ × Ω₂) := by
  intro Ω₁ Ω₂
  induction hval : w.val using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    by_cases hlt : w.val < n
    · have hemp : Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
          topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w)) = ∅ := by
        ext ω
        unfold topSplitWire AC0pDagCircuit.evalWire
        simp [hlt]
      rw [hemp, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hi_lt : w.val - n < C.numGates := by omega
      let i₀ : Fin C.numGates := ⟨w.val - n, hi_lt⟩
      cases hg : C.gates i₀ with
      | const b =>
        have hemp : Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
            topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w)) = ∅ := by
          ext ω
          have hev := C.evalWire_gate x w hlt i₀ rfl
          unfold topSplitWire
          simp [hlt, hev, i₀, hg]
        rw [hemp, Finset.card_empty, Nat.mul_zero]
        exact Nat.zero_le _
      | not u =>
        have hu_lt : u.val < m := by have := u.isLt; dsimp only [i₀] at this; omega
        have heq_set : Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
            topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w)) =
            Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
              topSplitWire C ω.1 ω.2 ⟨u.val, by omega⟩ x ≠
                boolToField (ZMod p) (C.evalWire x ⟨u.val, by omega⟩)) := by
          ext ω
          have hev := C.evalWire_gate x w hlt i₀ rfl
          rw [hg] at hev
          dsimp only at hev
          have htop : topSplitWire C ω.1 ω.2 w x =
              1 - topSplitWire C ω.1 ω.2 ⟨u.val, by omega⟩ x := by
            conv_lhs => unfold topSplitWire
            dsimp only [i₀] at hg
            simp [hlt, hg]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, htop, hev, boolToField_not]
          constructor <;> intro hne heq <;> apply hne
          · rw [heq]
          · linear_combination -heq
        rw [heq_set]
        exact ih u.val hu_lt ⟨u.val, by omega⟩ rfl
      | _ =>
        -- Here `C.gates i₀` is `.modP ws`, `.bigOr ws`, or `.bigAnd ws`.
        have hw_eq : w = ⟨n + i₀.val, by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
        have hagree_top : ∀ (ω₁ : Ω₁) (rTop : Ω₂),
            (∀ j : Fin C.numGates, C.idealGateVal j (ω₁ j) x =
              boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩)) →
            topSplitWire C ω₁ rTop w x = C.idealGateVal i₀ rTop x := by
          intro ω₁ rTop hgood
          have hall := C.approxWire_eq_of_ideal_all ω₁ x hgood
          unfold topSplitWire AC0pDagCircuit.idealGateVal
          simp only [hlt, ↓reduceDIte]
          dsimp only [i₀] at hg ⊢
          cases hg' : C.gates ⟨w.val - n, hi_lt⟩ with
          | const b => simp [hg'] at hg
          | not u => simp [hg'] at hg
          | modP ws =>
            simp only [Pi.pow_apply, Finset.sum_apply]
            congr 1
            exact Finset.sum_congr rfl fun u _ => hall ⟨u.val, by omega⟩
          | bigOr ws =>
            simp only [Pi.sub_apply, Pi.one_apply, Finset.prod_apply, Pi.pow_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            congr 1
            apply Finset.prod_congr rfl
            intro t _
            congr 1; congr 1
            exact Finset.sum_congr rfl fun u _ => by rw [hall ⟨u.val, by omega⟩]
          | bigAnd ws =>
            simp only [Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            apply Finset.prod_congr rfl
            intro t _
            congr 1; congr 1
            exact Finset.sum_congr rfl fun u _ => by rw [hall ⟨u.val, by omega⟩]
        let Bad₁ : Finset Ω₁ := Finset.univ.biUnion (fun j : Fin C.numGates =>
          Finset.univ.filter (fun ω₁ : Ω₁ =>
            C.idealGateVal j (ω₁ j) x ≠
              boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩)))
        let Bad₂ : Finset Ω₂ := Finset.univ.filter (fun rTop : Ω₂ =>
          C.idealGateVal i₀ rTop x ≠
            boolToField (ZMod p) (C.evalWire x ⟨n + i₀.val, by omega⟩))
        have hsub : Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
            topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w)) ⊆
            (Bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪ ((Finset.univ : Finset Ω₁) ×ˢ Bad₂) := by
          intro ⟨ω₁, rTop⟩ hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
          simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and]
          by_contra hnor
          push Not at hnor
          obtain ⟨hn1, hn2⟩ := hnor
          have hgood1 : ∀ j : Fin C.numGates, C.idealGateVal j (ω₁ j) x =
              boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩) := by
            intro j
            by_contra hbadj
            apply hn1
            rw [Finset.mem_biUnion]
            exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadj⟩⟩
          have hgood2 : C.idealGateVal i₀ rTop x =
              boolToField (ZMod p) (C.evalWire x ⟨n + i₀.val, by omega⟩) := by
            by_contra hbad2
            exact hn2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad2⟩)
          apply hω
          rw [hagree_top ω₁ rTop hgood1, hgood2]
          exact congrArg (fun v => boolToField (ZMod p) (C.evalWire x v)) hw_eq.symm
        have hBad₁_bound : p ^ ℓ₁ * Bad₁.card ≤ C.size * Fintype.card Ω₁ := by
          let A := Fin ℓ₁ → Fin (n + C.numGates) → ZMod p
          have hA_pos : 0 < Fintype.card A := by
            rw [Fintype.card_fun, Fintype.card_fun, ZMod.card]
            have hp := (Fact.out : p.Prime).pos
            positivity
          have hgate : ∀ j : Fin C.numGates,
              p ^ ℓ₁ * (Finset.univ.filter (fun ω₁ : Ω₁ =>
                C.idealGateVal j (ω₁ j) x ≠
                  boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card ≤
                Fintype.card Ω₁ := by
            intro j
            have hproj := card_filter_proj_seedSpace (p := p) (n := n) (S := C.numGates)
              (ℓ := ℓ₁) j (fun r => C.idealGateVal j r x ≠
                boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))
            have hsingle := C.single_gate_bad_seed_card (ℓ := ℓ₁) j x
            have hmul : (p ^ ℓ₁ * (Finset.univ.filter (fun ω₁ : Ω₁ =>
                C.idealGateVal j (ω₁ j) x ≠
                  boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card) *
                Fintype.card A ≤ Fintype.card Ω₁ * Fintype.card A := by
              calc (p ^ ℓ₁ * (Finset.univ.filter (fun ω₁ : Ω₁ =>
                      C.idealGateVal j (ω₁ j) x ≠
                        boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card) *
                    Fintype.card A
                  = p ^ ℓ₁ * ((Finset.univ.filter (fun ω₁ : Ω₁ =>
                      C.idealGateVal j (ω₁ j) x ≠
                        boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card *
                    Fintype.card A) := by ring
                _ = p ^ ℓ₁ * ((Finset.univ.filter (fun r : A =>
                      C.idealGateVal j r x ≠
                        boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card *
                    Fintype.card Ω₁) := by rw [hproj]
                _ = (p ^ ℓ₁ * (Finset.univ.filter (fun r : A =>
                      C.idealGateVal j r x ≠
                        boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card) *
                    Fintype.card Ω₁ := by ring
                _ ≤ Fintype.card A * Fintype.card Ω₁ := Nat.mul_le_mul_right _ hsingle
                _ = Fintype.card Ω₁ * Fintype.card A := by ring
            exact Nat.le_of_mul_le_mul_right hmul hA_pos
          calc p ^ ℓ₁ * Bad₁.card
              ≤ p ^ ℓ₁ * ∑ j : Fin C.numGates, (Finset.univ.filter (fun ω₁ : Ω₁ =>
                  C.idealGateVal j (ω₁ j) x ≠
                    boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card :=
                Nat.mul_le_mul_left _ Finset.card_biUnion_le
            _ = ∑ j : Fin C.numGates, p ^ ℓ₁ * (Finset.univ.filter (fun ω₁ : Ω₁ =>
                  C.idealGateVal j (ω₁ j) x ≠
                    boolToField (ZMod p) (C.evalWire x ⟨n + j.val, by omega⟩))).card := by
                rw [Finset.mul_sum]
            _ ≤ ∑ _j : Fin C.numGates, Fintype.card Ω₁ := Finset.sum_le_sum fun j _ => hgate j
            _ = C.size * Fintype.card Ω₁ := by simp [AC0pDagCircuit.size]
        have hBad₂_bound : 16 * Bad₂.card ≤ Fintype.card Ω₂ := by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          have h16 : 16 ≤ p ^ 4 := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ p ^ 4 := Nat.pow_le_pow_left hp2 4
          exact (Nat.mul_le_mul_right _ h16).trans (C.single_gate_bad_seed_card (ℓ := 4) i₀ x)
        have hcard_u : (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
            topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w))).card ≤
            Bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * Bad₂.card := by
          calc (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
                topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w))).card
              ≤ ((Bad₁ ×ˢ (Finset.univ : Finset Ω₂)) ∪
                  ((Finset.univ : Finset Ω₁) ×ˢ Bad₂)).card := Finset.card_le_card hsub
            _ ≤ (Bad₁ ×ˢ (Finset.univ : Finset Ω₂)).card +
                  ((Finset.univ : Finset Ω₁) ×ˢ Bad₂).card := Finset.card_union_le _ _
            _ = Bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * Bad₂.card := by
                  simp [Finset.card_product]
        rw [Fintype.card_prod]
        calc 16 * p ^ ℓ₁ * (Finset.univ.filter (fun ω : Ω₁ × Ω₂ =>
                topSplitWire C ω.1 ω.2 w x ≠ boolToField (ZMod p) (C.evalWire x w))).card
            ≤ 16 * p ^ ℓ₁ * (Bad₁.card * Fintype.card Ω₂ + Fintype.card Ω₁ * Bad₂.card) :=
              Nat.mul_le_mul_left _ hcard_u
          _ = 16 * Fintype.card Ω₂ * (p ^ ℓ₁ * Bad₁.card) +
              p ^ ℓ₁ * Fintype.card Ω₁ * (16 * Bad₂.card) := by ring
          _ ≤ 16 * Fintype.card Ω₂ * (C.size * Fintype.card Ω₁) +
              p ^ ℓ₁ * Fintype.card Ω₁ * Fintype.card Ω₂ :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hBad₁_bound)
                (Nat.mul_le_mul_left _ hBad₂_bound)
          _ = (16 * C.size + p ^ ℓ₁) * (Fintype.card Ω₁ * Fintype.card Ω₂) := by ring

private def ac0pDagRawProbPoly {n p d s : Nat} [Fact p.Prime]
    (hd : 1 ≤ d) (hs : 2 ≤ s) (C : AC0pDagCircuit n p) (hdepth : C.depth ≤ d) :
    ProbPoly (ZMod p) n
      (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1)) :=
  let ℓ₁ := Nat.clog 2 (16 * s)
  have hℓ₁ : 1 ≤ ℓ₁ := by
    by_contra hlt
    have h0 : ℓ₁ = 0 := by omega
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (16 * s)
    change 16 * s ≤ 2 ^ ℓ₁ at hp
    rw [h0, pow_zero] at hp
    omega
  { Ω := SeedSpace p n C.numGates ℓ₁ × (Fin 4 → Fin (n + C.numGates) → ZMod p)
    fintypeΩ := inferInstance
    nonemptyΩ := ⟨(fun _ _ _ => 0, fun _ _ => 0)⟩
    poly := fun ω => topSplitWire C ω.1 ω.2 C.output
    deg_le := fun ω => topSplitWire_mem_polyLe hℓ₁ hd C ω.1 ω.2 C.output hdepth }

/-- Constant `(1 / 8)`-error `{0, 1}`-normalized probabilistic polynomial for any
`C : AC0pDagCircuit n p` of depth `≤ d` (`d ≥ 1`) and size `≤ s` (`s ≥ 2`), with degree
`≤ 4 * (p - 1)^2 * (Nat.clog 2 (16 * s) * (p - 1))^(d - 1)`. -/
def ac0pDagConstErrorProbPoly {n p d s : Nat} [Fact p.Prime]
    (hd : 1 ≤ d) (hs : 2 ≤ s) (C : AC0pDagCircuit n p) (hdepth : C.depth ≤ d) :
    ProbPoly (ZMod p) n
      ((p - 1) * (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1))) :=
  fermatNormalize (ac0pDagRawProbPoly hd hs C hdepth)

/-- `ac0pDagConstErrorProbPoly` computes `C.eval` with pointwise error `≤ 1 / 8` and `{0, 1}`
outputs everywhere. -/
theorem ac0pDagConstErrorProbPoly_spec {n p d s : Nat} [Fact p.Prime]
    (hd : 1 ≤ d) (hs : 2 ≤ s) (C : AC0pDagCircuit n p)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ s) :
    let P := ac0pDagConstErrorProbPoly hd hs C hdepth
    HasProbPolyError P C.eval (1 / 8) ∧
    (∀ ω x, P.poly ω x = 0 ∨ P.poly ω x = 1) := by
  intro P
  dsimp only [P, ac0pDagConstErrorProbPoly]
  refine ⟨fermatNormalize_error fun x => ?_,
    fermatNormalize_boolean (ac0pDagRawProbPoly hd hs C hdepth)⟩
  let ℓ₁ := Nat.clog 2 (16 * s)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow : 16 * C.size ≤ p ^ ℓ₁ := by
    calc 16 * C.size ≤ 16 * s := Nat.mul_le_mul_left 16 hsize
      _ ≤ 2 ^ ℓ₁ := Nat.le_pow_clog (by decide : 1 < 2) (16 * s)
      _ ≤ p ^ ℓ₁ := Nat.pow_le_pow_left hp2 ℓ₁
  have hbad := topSplitWire_pointwise_bad_bound (ℓ₁ := ℓ₁) C C.output x
  have h8_nat : 8 * (Finset.univ.filter (fun ω :
      SeedSpace p n C.numGates ℓ₁ × (Fin 4 → Fin (n + C.numGates) → ZMod p) =>
      topSplitWire C ω.1 ω.2 C.output x ≠ boolToField (ZMod p) (C.eval x))).card ≤
      Fintype.card (SeedSpace p n C.numGates ℓ₁ × (Fin 4 → Fin (n + C.numGates) → ZMod p)) := by
    let B := (Finset.univ.filter (fun ω :
      SeedSpace p n C.numGates ℓ₁ × (Fin 4 → Fin (n + C.numGates) → ZMod p) =>
      topSplitWire C ω.1 ω.2 C.output x ≠ boolToField (ZMod p) (C.eval x))).card
    let M := Fintype.card (SeedSpace p n C.numGates ℓ₁ × (Fin 4 → Fin (n + C.numGates) → ZMod p))
    change 16 * p ^ ℓ₁ * B ≤ (16 * C.size + p ^ ℓ₁) * M at hbad
    have h2 : (16 * C.size + p ^ ℓ₁) * M ≤ 2 * p ^ ℓ₁ * M :=
      Nat.mul_le_mul_right M (by omega)
    have h3 : 2 * p ^ ℓ₁ * (8 * B) ≤ 2 * p ^ ℓ₁ * M := by
      calc 2 * p ^ ℓ₁ * (8 * B) = 16 * p ^ ℓ₁ * B := by ring
        _ ≤ 2 * p ^ ℓ₁ * M := hbad.trans h2
    have hpos : 0 < 2 * p ^ ℓ₁ := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    exact Nat.le_of_mul_le_mul_left h3 hpos
  have h8_q : (8 : ℚ) * ((Finset.univ.filter (fun ω : (ac0pDagRawProbPoly hd hs C hdepth).Ω =>
      (ac0pDagRawProbPoly hd hs C hdepth).poly ω x ≠ boolToField (ZMod p) (C.eval x))).card : ℚ) ≤
      (Fintype.card (ac0pDagRawProbPoly hd hs C hdepth).Ω : ℚ) := by
    dsimp only [ac0pDagRawProbPoly]
    exact_mod_cast h8_nat
  linarith

/-- Explicit prime-dependent base constant `os15Alpha p = 60 * p^3` for `Proposition 3.4` /
`Appendix C Proposition 3.2`. -/
def os15Alpha (p : Nat) : Nat := 60 * p ^ 3

private theorem clog_sixteen_mul_le_five_mul {s : Nat} (hs : 2 ≤ s) :
    Nat.clog 2 (16 * s) ≤ 5 * Nat.clog 2 s := by
  let k := Nat.clog 2 s
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hkeq : k = 0 := by omega
    have hp := Nat.le_pow_clog (by decide : 1 < 2) s
    change s ≤ 2 ^ k at hp
    rw [hkeq, pow_zero] at hp
    omega
  have hs_le : s ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) s
  have h16 : 16 * s ≤ 2 ^ (5 * k) := by
    calc 16 * s ≤ 2 ^ 4 * 2 ^ k := Nat.mul_le_mul_left 16 hs_le
      _ = 2 ^ (4 + k) := (pow_add 2 4 k).symm
      _ ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h16

/-- **`Proposition 3.4` / `Appendix C Proposition 3.2` (Low-Error `AC⁰[p]` Probabilistic
Polynomials):**
For every prime `p`, every `C : AC0pDagCircuit n p` of depth `≤ d` (`d ≥ 1`) and size `≤ s`
(`s ≥ 2`), and every `δ : ℚ` with `0 < δ ≤ 1 / 2`, there exists a `δ`-error probabilistic
polynomial `Q` over `ZMod p` for `C.eval` of degree at most:
- `(os15Alpha p * Nat.clog 2 s)^(d - 1) * Nat.clog 2 (Nat.ceil (1 / δ))` when `d ≥ 2`, and
- `os15Alpha p * (os15Alpha p * Nat.clog 2 s)^(d - 1) * Nat.clog 2 (Nat.ceil (1 / δ))` for all
  `d ≥ 1` (so at `d = 1`, degree is `≤ os15Alpha p * Nat.clog 2 (Nat.ceil (1 / δ))`, completely
  independent of `s`). -/
theorem os15_prop_3_4_prob_poly {n p d s : Nat} [Fact p.Prime]
    (hd : 1 ≤ d) (hs : 2 ≤ s) (C : AC0pDagCircuit n p)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ s)
    {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let L := Nat.clog 2 (Nat.ceil (1 / δ))
    (∃ Q : ProbPoly (ZMod p) n (os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d - 1) * L),
      HasProbPolyError Q C.eval δ) ∧
    (2 ≤ d → ∃ Q : ProbPoly (ZMod p) n ((os15Alpha p * Nat.clog 2 s) ^ (d - 1) * L),
      HasProbPolyError Q C.eval δ) := by
  intro L
  let P₀ := ac0pDagConstErrorProbPoly hd hs C hdepth
  obtain ⟨hP0_err, _⟩ := ac0pDagConstErrorProbPoly_spec hd hs C hdepth hsize
  obtain ⟨hL1, hdeg_amp, hamp_err⟩ := rs17_prob_poly_error_amp P₀ C.eval hP0_err hδ0 hδ1
  have hclog5 := clog_sixteen_mul_le_five_mul hs
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsub_le : (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1) ≤
      (5 * p * Nat.clog 2 s) ^ (d - 1) := by
    apply Nat.pow_le_pow_left
    calc Nat.clog 2 (16 * s) * (p - 1)
        ≤ (5 * Nat.clog 2 s) * p := Nat.mul_le_mul hclog5 (Nat.sub_le p 1)
      _ = 5 * p * Nat.clog 2 s := by ring
  have hbase_le : 5 * p * Nat.clog 2 s ≤ os15Alpha p * Nat.clog 2 s := by
    apply Nat.mul_le_mul_right
    dsimp only [os15Alpha]
    have hp_pos : 1 ≤ p ^ 2 := by nlinarith
    nlinarith
  have h12 : 12 * (p - 1) ^ 2 ≤ os15Alpha p := by
    dsimp only [os15Alpha]
    have hsq : (p - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
    have hcube : p ^ 2 ≤ p ^ 3 := by
      calc p ^ 2 = p ^ 2 * 1 := by ring
        _ ≤ p ^ 2 * p := Nat.mul_le_mul_left _ (by omega)
        _ = p ^ 3 := by ring
    omega
  have hD_all : (2 * (L - 1) + 1) *
      ((p - 1) * (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1))) ≤
      os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d - 1) * L := by
    calc (2 * (L - 1) + 1) *
          ((p - 1) * (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1)))
        ≤ 3 * L * ((p - 1) * (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1))) :=
          hdeg_amp
      _ = (12 * (p - 1) ^ 2) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1) * L := by ring
      _ ≤ os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d - 1) * L :=
          Nat.mul_le_mul_right L
            (Nat.mul_le_mul h12 (hsub_le.trans (Nat.pow_le_pow_left hbase_le (d - 1))))
  refine ⟨⟨(P₀.ampMaj (L - 1)).mono hD_all, hamp_err⟩, fun hd2 => ?_⟩
  have hD_d2 : (2 * (L - 1) + 1) *
      ((p - 1) * (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1))) ≤
      (os15Alpha p * Nat.clog 2 s) ^ (d - 1) * L := by
    have hd_split : d - 1 = 1 + (d - 2) := by omega
    have hstep1 : (12 * (p - 1) ^ 2) * (5 * p * Nat.clog 2 s) ≤
        os15Alpha p * Nat.clog 2 s := by
      have hcoef : 60 * p * (p - 1) ^ 2 ≤ os15Alpha p := by
        dsimp only [os15Alpha]
        have hsq : (p - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
        calc 60 * p * (p - 1) ^ 2 ≤ 60 * p * p ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = 60 * p ^ 3 := by ring
      calc (12 * (p - 1) ^ 2) * (5 * p * Nat.clog 2 s)
          = (60 * p * (p - 1) ^ 2) * Nat.clog 2 s := by ring
        _ ≤ os15Alpha p * Nat.clog 2 s := Nat.mul_le_mul_right _ hcoef
    calc (2 * (L - 1) + 1) *
          ((p - 1) * (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1)))
        ≤ 3 * L * ((p - 1) * (4 * (p - 1) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1))) :=
          hdeg_amp
      _ = (12 * (p - 1) ^ 2) * (Nat.clog 2 (16 * s) * (p - 1)) ^ (d - 1) * L := by ring
      _ ≤ (12 * (p - 1) ^ 2) * (5 * p * Nat.clog 2 s) ^ (d - 1) * L :=
          Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ hsub_le)
      _ = ((12 * (p - 1) ^ 2) * (5 * p * Nat.clog 2 s)) *
            (5 * p * Nat.clog 2 s) ^ (d - 2) * L := by
          conv_lhs => lhs; rhs; rw [hd_split, pow_add, pow_one]
          ring
      _ ≤ (os15Alpha p * Nat.clog 2 s) *
            (os15Alpha p * Nat.clog 2 s) ^ (d - 2) * L :=
          Nat.mul_le_mul_right L
            (Nat.mul_le_mul hstep1 (Nat.pow_le_pow_left hbase_le (d - 2)))
      _ = (os15Alpha p * Nat.clog 2 s) ^ (d - 1) * L := by
          conv_rhs => lhs; rw [hd_split, pow_add, pow_one]
  exact ⟨(P₀.ampMaj (L - 1)).mono hD_d2, hamp_err⟩

/-- Direct depth-1 single-gate low-error probabilistic polynomial theorem bridging
`RS17ProbPolyFormulaCore.rs17_or_and_prob_poly` and `modPExactProbPoly`: `OR_n`, `AND_n`, and
`MOD_p^n` admit `δ`-error probabilistic polynomials over `ZMod p` of degree at most
`(p - 1) * Nat.clog 2 (Nat.ceil (1 / δ))`. -/
theorem os15_depth1_single_gate_prob_poly {p n : Nat} [Fact p.Prime] {δ : ℚ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let L := Nat.clog 2 (Nat.ceil (1 / δ))
    (∃ Q : ProbPoly (ZMod p) n ((p - 1) * L), HasProbPolyError Q (orCube n) δ) ∧
    (∃ Q : ProbPoly (ZMod p) n ((p - 1) * L), HasProbPolyError Q (andCube n) δ) ∧
    (∃ Q : ProbPoly (ZMod p) n ((p - 1) * L), HasProbPolyError Q (modPCube p n) δ) := by
  intro L
  obtain ⟨hor, hand, hL1⟩ := rs17_or_and_prob_poly (p := p) (m := n) hδ0 hδ1
  have hmod_deg : p - 1 ≤ (p - 1) * L := Nat.le_mul_of_pos_right (p - 1) hL1
  exact ⟨⟨(orProbPoly p n L).mono (by rw [Nat.mul_comm]), hor⟩,
         ⟨(andProbPoly p n L).mono (by rw [Nat.mul_comm]), hand⟩,
         ⟨(modPExactProbPoly p n).mono hmod_deg, modPExactProbPoly_error hδ0.le⟩⟩

/-- **Yao Averaging Lemma for `ProbPoly` Over Arbitrary Distributions:**
For any field `F`, any `δ`-error probabilistic polynomial `P : ProbPoly F n D` for `f : Cube n → Bool`,
and any probability distribution `μ : Cube n → ℝ` (`0 ≤ μ x`, `∑ x, μ x = 1`), there exists a
deterministic polynomial `Q ∈ PolyLe F n D` whose `μ`-weighted error is at most `δ`. -/
theorem probPoly_exists_dist_approx {F : Type*} [Field F] [DecidableEq F] {n D : Nat}
    (P : ProbPoly F n D) (f : Cube n → Bool) {δ : ℚ} (hP : HasProbPolyError P f δ)
    (μ : Cube n → ℝ) (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : (∑ x : Cube n, μ x) = 1) :
    ∃ Q ∈ PolyLe F n D,
      (∑ x ∈ errSet Q (fun y => boolToField F (f y)), μ x) ≤ (δ : ℝ) := by
  classical
  have hpoint : ∀ x : Cube n,
      ((Finset.univ.filter (fun ω : P.Ω =>
        P.poly ω x ≠ boolToField F (f x))).card : ℝ) ≤
        (δ : ℝ) * (Fintype.card P.Ω : ℝ) := by
    intro x
    exact_mod_cast hP x
  have hfubini :
      (∑ ω : P.Ω, ∑ x ∈ errSet (P.poly ω) (fun y => boolToField F (f y)), μ x) =
      ∑ x : Cube n, μ x * ((Finset.univ.filter (fun ω : P.Ω =>
        P.poly ω x ≠ boolToField F (f x))).card : ℝ) := by
    calc (∑ ω : P.Ω, ∑ x ∈ errSet (P.poly ω) (fun y => boolToField F (f y)), μ x)
        = ∑ ω : P.Ω, ∑ x : Cube n,
            (if P.poly ω x ≠ boolToField F (f x) then μ x else 0) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [← Finset.sum_filter]
            rfl
      _ = ∑ x : Cube n, ∑ ω : P.Ω,
            (if P.poly ω x ≠ boolToField F (f x) then μ x else 0) := Finset.sum_comm
      _ = ∑ x : Cube n, μ x * ((Finset.univ.filter (fun ω : P.Ω =>
            P.poly ω x ≠ boolToField F (f x))).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_le :
      (∑ ω : P.Ω, ∑ x ∈ errSet (P.poly ω) (fun y => boolToField F (f y)), μ x) ≤
      ∑ _ω : P.Ω, (δ : ℝ) := by
    rw [hfubini]
    calc (∑ x : Cube n, μ x * ((Finset.univ.filter (fun ω : P.Ω =>
            P.poly ω x ≠ boolToField F (f x))).card : ℝ))
        ≤ ∑ x : Cube n, μ x * ((δ : ℝ) * (Fintype.card P.Ω : ℝ)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hμ_nn x)
      _ = (∑ x : Cube n, μ x) * ((δ : ℝ) * (Fintype.card P.Ω : ℝ)) := by
          rw [← Finset.sum_mul]
      _ = (Fintype.card P.Ω : ℝ) * (δ : ℝ) := by rw [hμ_sum]; ring
      _ = ∑ _ω : P.Ω, (δ : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_contra hnone
  push Not at hnone
  have hstrict : (∑ _ω : P.Ω, (δ : ℝ)) <
      ∑ ω : P.Ω, ∑ x ∈ errSet (P.poly ω) (fun y => boolToField F (f y)), μ x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hnone (P.poly ω) (P.deg_le ω)
  linarith

/-- **`Proposition 3.4` (Arbitrary-Distribution Deterministic Approximation Corollary):**
For any probability distribution `μ` over `{0, 1}^n`, every `AC⁰_d[p](s)` circuit `C` is
`δ`-approximated under `μ` by a deterministic `𝔽_p`-polynomial of degree at most
`os15Alpha p * (os15Alpha p * Nat.clog 2 s)^(d - 1) * Nat.clog 2 (Nat.ceil (1 / δ))`. -/
theorem os15_prop_3_4_dist_approx {n p d s : Nat} [Fact p.Prime]
    (hd : 1 ≤ d) (hs : 2 ≤ s) (C : AC0pDagCircuit n p)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ s)
    {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (μ : Cube n → ℝ) (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : (∑ x : Cube n, μ x) = 1) :
    ∃ Q ∈ PolyLe (ZMod p) n
        (os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d - 1) * Nat.clog 2 (Nat.ceil (1 / δ))),
      (∑ x ∈ errSet Q (fun y => boolToField (ZMod p) (C.eval y)), μ x) ≤ (δ : ℝ) := by
  obtain ⟨⟨P, hP⟩, _⟩ := os15_prop_3_4_prob_poly hd hs C hdepth hsize hδ0 hδ1
  exact probPoly_exists_dist_approx P C.eval hP μ hμ_nn hμ_sum

/-- **`Proposition 3.4` (Uniform-Distribution Deterministic Approximation Corollary):**
Every `AC⁰_d[p](s)` circuit `C` (`d ≥ 1`, `s ≥ 2`) admits a deterministic polynomial
`Q ∈ PolyLe (ZMod p) n (os15Alpha p * (os15Alpha p * Nat.clog 2 s)^(d - 1) * L)` disagreeing
with `C.eval` on at most `δ * 2^n` inputs in `{0, 1}^n`. -/
theorem os15_prop_3_4_uniform_approx {n p d s : Nat} [Fact p.Prime]
    (hd : 1 ≤ d) (hs : 2 ≤ s) (C : AC0pDagCircuit n p)
    (hdepth : C.depth ≤ d) (hsize : C.size ≤ s)
    {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ Q ∈ PolyLe (ZMod p) n
        (os15Alpha p * (os15Alpha p * Nat.clog 2 s) ^ (d - 1) * Nat.clog 2 (Nat.ceil (1 / δ))),
      ((errSet Q (fun y => boolToField (ZMod p) (C.eval y))).card : ℝ) ≤
        (δ : ℝ) * (2 : ℝ) ^ n := by
  let μ : Cube n → ℝ := fun _ => 1 / (2 : ℝ) ^ n
  have hcard_cube : Fintype.card (Cube n) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hμ_sum : (∑ x : Cube n, μ x) = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, hcard_cube, nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨Q, hQ_deg, hQ_err⟩ :=
    os15_prop_3_4_dist_approx hd hs C hdepth hsize hδ0 hδ1 μ (fun _ => by positivity) hμ_sum
  refine ⟨Q, hQ_deg, ?_⟩
  simp only [μ, Finset.sum_const, nsmul_eq_mul] at hQ_err
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : ((errSet Q (fun y => boolToField (ZMod p) (C.eval y))).card : ℝ) / (2 : ℝ) ^ n ≤
      (δ : ℝ) := by
    simpa [div_eq_mul_inv] using hQ_err
  exact (div_le_iff₀ hpos).mp hdiv

end PNP.OS15ProbPolyLowErrorCore
