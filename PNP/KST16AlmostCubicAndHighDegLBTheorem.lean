/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KST16ComposedNWPolynomialCore
import PNP.ShpilkaWigdersonDepth3CircuitCore
import PNP.NisanWigdersonESymDepth3LB
import PNP.IteratedMatrixMultCore

/-!
# Almost-Cubic Depth-3, Symmetric Circuit, and High-Degree Homogeneous Depth-3 Lower Bounds

This module completes the main lower-bound theorems of Neeraj Kayal, Chandan Saha, and Sébastien
Tavenas (*An Almost Cubic Lower Bound for Depth Three Arithmetic Circuits*, *ICALP* 2016,
LIPIcs **55**:33:1–15, `doi:10.4230/LIPIcs.ICALP.2016.33`; full version ECCC TR16-006):

1. **Elementary Stirling-Free Binomial Bounds, `Lemma 12`, and `Theorem 1` (Section 1):**
   - Proves elementary exponential binomial bounds `choose_le_exp_mul_div_pow`
     (`C(r, k) ≤ (e * r / k)^k` for `k ≥ 1`) and `choose_add_le_exp_mul`
     (`C(n + ℓ + m, n) ≤ exp(m * n / ℓ) * C(n + ℓ, n)` for `ℓ ≥ 1`), requiring neither Stirling's
     approximation nor real powers.
   - Proves **Lemma 12 (`kst16_lemma12_case2_supercubic`)**: in Case 2 (at most `m₀` heavy gates
     of `x`-degree `≥ kstDThr m₀`), any unrestricted `SigmaPiSigma F (30 * m₀)` circuit computing
     `kstTargetPoly F m₀ hn` over **every field `[Field F]`** has more than `(9 * m₀) ^ 3`
     positive-fan-in product gates (hence super-cubic top fan-in, bottom product wires, and total
     size).
   - Combines Case 1 (`> m₀` heavy gates) and Case 2 to prove **Theorem 1
     (`kst16_theorem1_almost_cubic_depth3_lb`)**: over **every field `[Field F]`**, every
     unrestricted non-homogeneous `SigmaPiSigma` circuit computing `kstTargetPoly F m₀ hn` requires
     multiplicative complexity (and total size) `Ω(N³ / (ln N)²)` where `N = 30 * m₀`, witnessed
     by the explicit homogeneous multilinear `InVNP` family `kstPolyFamily`.
2. **Arbitrary-Field Ben-Or Reduction & Symmetric Circuit Lower Bound (`Theorem 2`, Section 2):**
   - Defines Shpilka's (2001) symmetric circuit model `SymmetricCircuit F N` computing
     `ESym_m^d(ℓ_1, …, ℓ_m)` on `m` bottom affine linear forms.
   - Proves the arbitrary-field Ben-Or Lagrange interpolation reduction
     `benOr_symmetric_to_sigmaPiSigma_anyField` for any field `F` with `|F| > m` (given any
     injection `pts : Fin (m + 1) ↪ F`), producing a `SigmaPiSigma` circuit of top fan-in `m + 1`
     and uniform product fan-in `m`.
   - Deduces **Theorem 2 (`kst16_theorem2_symmetric_circuit_lb_anyField` and
     `kst16_theorem2_symmetric_circuit_lb_infinite`)**: every symmetric circuit computing
     `kstTargetPoly F m₀ hn` over any field with `|F| > m` (in particular over every `[Infinite F]`)
     requires size `Ω(n² / (ln n)²)`.
3. **High-Degree (`d ≥ n`) Homogeneous `ΣΠΣ` Exponential Lower Bound & `LayeredABP` Witness
   (`Theorem 3`, `Lemma 23`, `Corollary 24`, `Claim 25`, Section 3):**
   - For every `n ≥ 1085440` and every `d ≥ n`, constructs the explicit `n`-variate homogeneous
     degree-`d` polynomial `hdTargetPoly F n d hn hd = X_0^(d - d̃) * F_{1024, k, r, 18}`
     (`k = n / 1085440 ≥ 1`, `r = d / (54 * k) ≥ 20100`).
   - Constructs a width-`1024`, `d`-layer `LayeredABP F n 1024 d` (`size = 1048576 * d`) computing
     `hdTargetPoly` identically over every commutative ring via rank-one matrix factorization.
   - Proves the repaired open-ball **Claim 25 (`kst16_claim25_open_ball_code`)** using open
     Hamming radius `R = (k + 4) / 5 - 1` (`5 * R < k ≤ 5 * (R + 1)`) via exact integer Markov
     bounding (`10^10 < 32 * 9^9`), together with an explicit closed-ball overshoot counterexample
     `claim25_closed_ball_overshoot_counterexample` at `k = 1` (`2^17 * 2049 > 1024^2`).
   - Combines `Lemma 21` (`sspDim_mul_xPoly_eq`), `Lemma 22` (`homogSigmaPiSigma_sspDim_grouped_le`),
     `Lemma 23`, and `Corollary 24` to prove **Theorem 3 (`kst16_theorem3_high_deg_homog_depth3_lb`)**:
     every `HomogSigmaPiSigma F n d` computing `hdTargetPoly` over **every field `[Field F]`**
     satisfies `2 ^ (4 * (n / 1085440)) ≤ C.size`.
-/

namespace PNP.KST16AlmostCubicAndHighDegLBTheorem

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.SWPartialDerivativeLinearRankCore
open PNP.ShiftedPartialDerivativesCore
open PNP.ProjectedShiftedPartialDerivsCore
open PNP.KSTMultiRicDepth4IMMLowerBound
open PNP.KST16ShiftedPartialsAndPruningCore
open PNP.KST16ComposedNWPolynomialCore
open PNP.IteratedMatrixMultCore
open PNP.IdealProofSystem

/-! ## Section 1: Elementary Binomial Bounds, `Lemma 12`, and `Theorem 1` -/

section Theorem1

/-- Elementary Stirling-free binomial upper bound: for every `r, k : ℕ` with `1 ≤ k`,
`(Nat.choose r k : ℝ) ≤ (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k`. -/
theorem choose_le_exp_mul_div_pow {r k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose r k : ℝ) ≤ (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : Nat.choose r k * k.factorial ≤ r ^ k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow r k
  have hdescR : (Nat.choose r k : ℝ) * (k.factorial : ℝ) ≤ (r : ℝ) ^ k := by
    exact_mod_cast hdesc
  have hchoose_le : (Nat.choose r k : ℝ) ≤ (r : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdescR
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    exact hsingle.trans hsum
  have hfac_eq : (r : ℝ) ^ k / (k.factorial : ℝ) =
      ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((r : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow]; field_simp [hkpos.ne', hfac_pos.ne']
  have hrhs_eq : Real.exp (k : ℝ) * ((r : ℝ) / (k : ℝ)) ^ k =
      (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k := by
    rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul, ← mul_pow, mul_div_assoc]
  calc (Nat.choose r k : ℝ)
      ≤ (r : ℝ) ^ k / (k.factorial : ℝ) := hchoose_le
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((r : ℝ) / (k : ℝ)) ^ k := hfac_eq
    _ ≤ Real.exp (k : ℝ) * ((r : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right hexp_term (by positivity)
    _ = (Real.exp 1 * (r : ℝ) / (k : ℝ)) ^ k := hrhs_eq

/-- Elementary upper shift ratio: for every `n, ℓ, m : ℕ` with `1 ≤ ℓ`,
`(Nat.choose (n + ℓ + m) n : ℝ) ≤ Real.exp ((m : ℝ) * (n : ℝ) / (ℓ : ℝ)) *
(Nat.choose (n + ℓ) n : ℝ)`. -/
theorem choose_add_le_exp_mul {n ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    (Nat.choose (n + ℓ + m) n : ℝ) ≤
      Real.exp ((m : ℝ) * (n : ℝ) / (ℓ : ℝ)) * (Nat.choose (n + ℓ) n : ℝ) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (Nat.choose (n + ℓ + m) n : ℝ) ≤
      (Real.exp ((n : ℝ) / (ℓ : ℝ))) ^ m * (Nat.choose (n + ℓ) n : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
        have hid : (ℓ + m + 1) * Nat.choose (n + ℓ + (m + 1)) n =
            (n + ℓ + m + 1) * Nat.choose (n + ℓ + m) n := by
          have h1 : Nat.choose (n + ℓ + (m + 1)) n = Nat.choose (n + (ℓ + m + 1)) (ℓ + m + 1) := by
            rw [show n + ℓ + (m + 1) = n + (ℓ + m + 1) by omega, Nat.choose_symm_add]
          have h2 : Nat.choose (n + ℓ + m) n = Nat.choose (n + (ℓ + m)) (ℓ + m) := by
            rw [show n + ℓ + m = n + (ℓ + m) by omega, Nat.choose_symm_add]
          rw [h1, h2]
          have hmul := Nat.add_one_mul_choose_eq (n + (ℓ + m)) (ℓ + m)
          have heq1 : n + (ℓ + m + 1) = n + (ℓ + m) + 1 := by omega
          have heq2 : n + ℓ + m + 1 = n + (ℓ + m) + 1 := by omega
          rw [heq1, heq2, Nat.mul_comm, ← hmul, Nat.mul_comm]
        have hidR : ((ℓ + m + 1 : ℕ) : ℝ) * (Nat.choose (n + ℓ + (m + 1)) n : ℝ) =
            ((n + ℓ + m + 1 : ℕ) : ℝ) * (Nat.choose (n + ℓ + m) n : ℝ) := by
          exact_mod_cast hid
        have hden_pos : (0 : ℝ) < ((ℓ + m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hfrac_le : ((n + ℓ + m + 1 : ℕ) : ℝ) / ((ℓ + m + 1 : ℕ) : ℝ) ≤
            1 + (n : ℝ) / (ℓ : ℝ) := by
          rw [div_le_iff₀ hden_pos]
          push_cast
          have hle_den : (ℓ : ℝ) ≤ (ℓ : ℝ) + (m : ℝ) + 1 := by
            linarith [Nat.cast_nonneg (α := ℝ) m]
          have hmul_le : (n : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) * ((ℓ : ℝ) + (m : ℝ) + 1) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hℓpos]
            exact mul_le_mul_of_nonneg_left hle_den (Nat.cast_nonneg n)
          linarith
        have hstep : (Nat.choose (n + ℓ + (m + 1)) n : ℝ) ≤
            Real.exp ((n : ℝ) / (ℓ : ℝ)) * (Nat.choose (n + ℓ + m) n : ℝ) := by
          have hexp : 1 + (n : ℝ) / (ℓ : ℝ) ≤ Real.exp ((n : ℝ) / (ℓ : ℝ)) := by
            linarith [Real.add_one_le_exp ((n : ℝ) / (ℓ : ℝ))]
          have hrat : (Nat.choose (n + ℓ + (m + 1)) n : ℝ) =
              (((n + ℓ + m + 1 : ℕ) : ℝ) / ((ℓ + m + 1 : ℕ) : ℝ)) *
                (Nat.choose (n + ℓ + m) n : ℝ) := by
            rw [div_mul_eq_mul_div, ← hidR, mul_div_cancel_left₀ _ hden_pos.ne']
          rw [hrat]
          exact mul_le_mul_of_nonneg_right (hfrac_le.trans hexp) (Nat.cast_nonneg _)
        calc (Nat.choose (n + ℓ + (m + 1)) n : ℝ)
            ≤ Real.exp ((n : ℝ) / (ℓ : ℝ)) * (Nat.choose (n + ℓ + m) n : ℝ) := hstep
          _ ≤ Real.exp ((n : ℝ) / (ℓ : ℝ)) *
              ((Real.exp ((n : ℝ) / (ℓ : ℝ))) ^ m * (Nat.choose (n + ℓ) n : ℝ)) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = (Real.exp ((n : ℝ) / (ℓ : ℝ))) ^ (m + 1) * (Nat.choose (n + ℓ) n : ℝ) := by
              rw [pow_succ']; ring
  simpa [← Real.exp_nat_mul, mul_div_assoc] using hpow

/-- Canonical heavy-gate `x`-degree threshold `D_thr = ⌊n * dx / (15000000 * (ln n)^2)⌋`
separating Case 1 and Case 2 in KST '16 Theorem 1 and Theorem 2. -/
noncomputable def kstDThr (m₀ : ℕ) : ℕ :=
  Nat.floor ((((9 * m₀ : ℕ) : ℝ) * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ)) /
    (15000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2))

/-- Canonical linear-form grouping block size `t = ⌊n / (20 * k^2)⌋` for Lemma 12. -/
noncomputable def kstGroupT (m₀ : ℕ) : ℕ :=
  (9 * m₀) / (20 * kstK m₀ * kstK m₀)

/-- Quantitative lower and upper bounds on `kstDThr m₀` for `kstN0 ≤ 9 * m₀`. -/
theorem kstDThr_bounds {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀) :
    1 ≤ kstDThr m₀ ∧
    (((9 * m₀ : ℕ) : ℝ) ^ 2) / (100000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2) ≤ (kstDThr m₀ : ℝ) ∧
    (kstDThr m₀ : ℝ) ≤ (((9 * m₀ : ℕ) : ℝ) ^ 2) / (45000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2) ∧
    kstDThr m₀ < (9 * m₀) ^ 2 := by
  set n := 9 * m₀
  let P := mkKST16ParamSpec hn
  have hlog : (100 : ℝ) < Real.log (n : ℝ) := hundred_lt_log_of_ge_kstN0 hn
  have hsmall : 1000000 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := log_sq_small_of_ge_kstN0 hn
  have hdx_lo : 2 * (n : ℝ) ≤ 13 * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ) := by
    exact_mod_cast P.hdx_lo
  have hdx_hi : 3 * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast P.hdx_hi
  have hden_pos : (0 : ℝ) < 15000000 * (Real.log (n : ℝ)) ^ 2 := by positivity
  have hlog_sq_pos : (0 : ℝ) < (Real.log (n : ℝ)) ^ 2 := by positivity
  have hn_ge_1e12 : (1000000000000 : ℝ) ≤ (n : ℝ) := by
    have h12 : 1000000000000 ≤ kstN0 := by norm_num [kstN0]
    exact_mod_cast h12.trans hn
  set val : ℝ := ((n : ℝ) * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ)) /
    (15000000 * (Real.log (n : ℝ)) ^ 2)
  have hval_lo : (n : ℝ) ^ 2 / (97500000 * (Real.log (n : ℝ)) ^ 2) ≤ val := by
    dsimp only [val]
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h1 : (n : ℝ) * (2 * (n : ℝ)) ≤ (n : ℝ) * (13 * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hdx_lo (Nat.cast_nonneg n)
    have h2 : (n : ℝ) ^ 2 * (15000000 * (Real.log (n : ℝ)) ^ 2) =
        (n : ℝ) * (2 * (n : ℝ)) * (7500000 * (Real.log (n : ℝ)) ^ 2) := by ring
    have h3 : (n : ℝ) * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ) *
        (97500000 * (Real.log (n : ℝ)) ^ 2) =
        (n : ℝ) * (13 * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ)) *
          (7500000 * (Real.log (n : ℝ)) ^ 2) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hval_hi : val ≤ (n : ℝ) ^ 2 / (45000000 * (Real.log (n : ℝ)) ^ 2) := by
    dsimp only [val]
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have h1 : (n : ℝ) * (3 * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ)) ≤ (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hdx_hi (Nat.cast_nonneg n)
    have h2 : (n : ℝ) * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ) *
        (45000000 * (Real.log (n : ℝ)) ^ 2) =
        (n : ℝ) * (3 * ((kstQ m₀ * (160 * kstK m₀) : ℕ) : ℝ)) *
          (15000000 * (Real.log (n : ℝ)) ^ 2) := by ring
    have h3 : (n : ℝ) ^ 2 * (15000000 * (Real.log (n : ℝ)) ^ 2) =
        (n : ℝ) * (n : ℝ) * (15000000 * (Real.log (n : ℝ)) ^ 2) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hgap : (1 : ℝ) ≤ (n : ℝ) ^ 2 / (3900000000 * (Real.log (n : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : (3900000000 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) * (n : ℝ) := by
      have h1 : (3900 : ℝ) * (1000000 * (Real.log (n : ℝ)) ^ 2) ≤ (3900 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsmall (by norm_num)
      have h2 : (3900 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      linarith
    nlinarith
  have hfl_ge : (n : ℝ) ^ 2 / (100000000 * (Real.log (n : ℝ)) ^ 2) ≤ (kstDThr m₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one val
    have hsub : (n : ℝ) ^ 2 / (97500000 * (Real.log (n : ℝ)) ^ 2) -
        (n : ℝ) ^ 2 / (100000000 * (Real.log (n : ℝ)) ^ 2) =
        (n : ℝ) ^ 2 / (3900000000 * (Real.log (n : ℝ)) ^ 2) := by
      field_simp; ring
    have : (kstDThr m₀ : ℝ) = (Nat.floor val : ℝ) := rfl
    linarith
  have hge1_R : (1 : ℝ) ≤ (kstDThr m₀ : ℝ) := by
    have h1 : (n : ℝ) ^ 2 / (3900000000 * (Real.log (n : ℝ)) ^ 2) ≤
        (n : ℝ) ^ 2 / (100000000 * (Real.log (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact (hgap.trans h1).trans hfl_ge
  have hge1 : 1 ≤ kstDThr m₀ := by exact_mod_cast hge1_R
  have hle_hi : (kstDThr m₀ : ℝ) ≤ (n : ℝ) ^ 2 / (45000000 * (Real.log (n : ℝ)) ^ 2) :=
    (Nat.floor_le (by positivity)).trans hval_hi
  have hlt_nsq_R : (kstDThr m₀ : ℝ) < (n : ℝ) ^ 2 := by
    have hden_gt : (1 : ℝ) < 45000000 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hdiv_lt : (n : ℝ) ^ 2 / (45000000 * (Real.log (n : ℝ)) ^ 2) < (n : ℝ) ^ 2 :=
      div_lt_self (by positivity) hden_gt
    exact hle_hi.trans_lt hdiv_lt
  have hlt_nsq : kstDThr m₀ < n ^ 2 := by exact_mod_cast hlt_nsq_R
  exact ⟨hge1, hfl_ge, hle_hi, hlt_nsq⟩

private theorem kstN0_gt_15M : 15000000 < kstN0 := by
  unfold kstN0; norm_num

private theorem kstGroupT_bounds {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀) :
    let n := 9 * m₀
    let k := kstK m₀
    let t := kstGroupT m₀
    1 ≤ t ∧ (t : ℝ) ≤ (n : ℝ) / (20 * (k : ℝ) ^ 2) ∧ (n : ℝ) / (21 * (k : ℝ) ^ 2) ≤ (t : ℝ) := by
  set n := 9 * m₀
  set k := kstK m₀
  set t := kstGroupT m₀
  let P := mkKST16ParamSpec hn
  have hlog : (100 : ℝ) < Real.log (n : ℝ) := hundred_lt_log_of_ge_kstN0 hn
  have hsmall : 1000000 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := log_sq_small_of_ge_kstN0 hn
  have hk_ge : 100 ≤ k := P.hk_ge
  have hk_le_log : (k : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
  have h20k2_le : 20 * (k * k) * 50000 ≤ n := by
    have hk2 : (k : ℝ) * (k : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      have h := mul_le_mul hk_le_log hk_le_log (Nat.cast_nonneg k) (by linarith)
      simpa [sq] using h
    have hR : (20 : ℝ) * ((k : ℝ) * (k : ℝ)) * 50000 ≤ (n : ℝ) := by linarith
    exact_mod_cast hR
  have h20k2_pos : 0 < 20 * k * k := by nlinarith
  have ht_ge : 50000 ≤ t := by
    dsimp only [t, kstGroupT]
    rw [Nat.le_div_iff_mul_le h20k2_pos]
    have : 50000 * (20 * k * k) = 20 * (k * k) * 50000 := by ring
    omega
  have ht_pos : 1 ≤ t := by omega
  have ht_le_R : (t : ℝ) ≤ (n : ℝ) / (20 * (k : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : t * (20 * k * k) ≤ n := Nat.div_mul_le_self n (20 * k * k)
    have hmulR : (t : ℝ) * (20 * (k : ℝ) * (k : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hmul
    linarith [show (t : ℝ) * (20 * (k : ℝ) ^ 2) = (t : ℝ) * (20 * (k : ℝ) * (k : ℝ)) by ring]
  have ht_ge_R : (n : ℝ) / (21 * (k : ℝ) ^ 2) ≤ (t : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hlt_div : n < (t + 1) * (20 * k * k) := by
      have hdm := Nat.div_add_mod n (20 * k * k)
      have hmod := Nat.mod_lt n h20k2_pos
      have ht_eq : t = n / (20 * k * k) := rfl
      rw [ht_eq]
      have hcomm : 20 * k * k * (n / (20 * k * k)) = (n / (20 * k * k)) * (20 * k * k) :=
        Nat.mul_comm _ _
      have hexp : (n / (20 * k * k) + 1) * (20 * k * k) =
          (n / (20 * k * k)) * (20 * k * k) + 20 * k * k := by ring
      omega
    have hltR : (n : ℝ) < ((t : ℝ) + 1) * (20 * (k : ℝ) ^ 2) := by
      have h1 : (n : ℝ) < ((t + 1 : ℕ) : ℝ) * ((20 * k * k : ℕ) : ℝ) := by exact_mod_cast hlt_div
      have h2 : ((t + 1 : ℕ) : ℝ) * ((20 * k * k : ℕ) : ℝ) = ((t : ℝ) + 1) * (20 * (k : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have ht1 : (20 : ℝ) * (k : ℝ) ^ 2 ≤ (t : ℝ) * (k : ℝ) ^ 2 := by
      have h20t : (20 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 20 ≤ t)
      exact mul_le_mul_of_nonneg_right h20t (by positivity)
    linarith
  exact ⟨ht_pos, ht_le_R, ht_ge_R⟩

private theorem kst16_lemma12_shift_bd {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀) :
    let n := 9 * m₀
    let k := kstK m₀
    let ℓ := kstEll m₀
    let t := kstGroupT m₀
    (Nat.choose (n + ℓ + k * t) n : ℝ) ≤ (n : ℝ) ^ 2 * (Nat.choose (n + ℓ) n : ℝ) := by
  set n := 9 * m₀
  set k := kstK m₀
  set q := kstQ m₀
  set ℓ := kstEll m₀
  set t := kstGroupT m₀
  let P := mkKST16ParamSpec hn
  have htbd := kstGroupT_bounds hn
  have hlog : (100 : ℝ) < Real.log (n : ℝ) := hundred_lt_log_of_ge_kstN0 hn
  have hsmall : 1000000 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := log_sq_small_of_ge_kstN0 hn
  have hk_ge : 100 ≤ k := P.hk_ge
  have hk_le_log : (k : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := kstN0_gt_15M; omega) hn
    exact_mod_cast this
  have hℓ_pos : 1 ≤ ℓ := (by have := kstN0_gt_15M; omega : 1 ≤ n).trans P.hn_le_ell
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr P.hq_prime.pos
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast P.hq_prime.one_lt)
  have hlogq_le : Real.log (q : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hq_pos (by exact_mod_cast P.hq_lt_n.le)
  have hℓ_ge_R : (n : ℝ) ^ 2 / (33 * (k : ℝ) * Real.log (q : ℝ)) ≤ (ℓ : ℝ) := by
    set u := (n : ℝ) ^ 2 / (32 * (k : ℝ) * Real.log (q : ℝ))
    have hlt := Nat.lt_floor_add_one u
    have hu_ge : (1056 : ℝ) ≤ u := by
      dsimp only [u]
      rw [le_div_iff₀ (by positivity)]
      have hkl : (k : ℝ) * Real.log (q : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have := mul_le_mul hk_le_log hlogq_le hlogq_pos.le (by linarith)
        simpa [sq] using this
      have hn_ge : (34000 : ℝ) ≤ (n : ℝ) := by
        have : 34000 ≤ n := by have := kstN0_gt_15M; omega
        exact_mod_cast this
      have h1 : 1056 * (32 * (k : ℝ) * Real.log (q : ℝ)) ≤ 33792 * (Real.log (n : ℝ)) ^ 2 := by
        linarith
      have h2 : 33792 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by linarith
      have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      linarith
    have h33 : (32 / 33 : ℝ) * u ≤ u - 1 := by linarith
    have heq : (32 / 33 : ℝ) * u = (n : ℝ) ^ 2 / (33 * (k : ℝ) * Real.log (q : ℝ)) := by
      dsimp only [u]; ring
    have hfl : (ℓ : ℝ) = (Nat.floor u : ℝ) := rfl
    linarith
  have hshift_exp : ((k * t : ℕ) : ℝ) * (n : ℝ) / (ℓ : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    push_cast
    rw [div_le_iff₀ (Nat.cast_pos.mpr hℓ_pos)]
    have hkt_le : (k : ℝ) * (t : ℝ) ≤ (n : ℝ) / (20 * (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left htbd.2.1 (Nat.cast_nonneg k)
      have h2 : (k : ℝ) * ((n : ℝ) / (20 * (k : ℝ) ^ 2)) = (n : ℝ) / (20 * (k : ℝ)) := by
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    have hlhs : (k : ℝ) * (t : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 / (20 * (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hkt_le (Nat.cast_nonneg n)
      linarith [show (n : ℝ) / (20 * (k : ℝ)) * (n : ℝ) = (n : ℝ) ^ 2 / (20 * (k : ℝ)) by ring]
    have hrhs : (n : ℝ) ^ 2 / (20 * (k : ℝ)) ≤ 2 * Real.log (n : ℝ) * (ℓ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hℓ_ge_R (show (0 : ℝ) ≤ 2 * Real.log (n : ℝ) by linarith)
      have h2 : (n : ℝ) ^ 2 / (20 * (k : ℝ)) ≤
          2 * Real.log (n : ℝ) * ((n : ℝ) ^ 2 / (33 * (k : ℝ) * Real.log (q : ℝ))) := by
        have hnum : (n : ℝ) ^ 2 / (20 * (k : ℝ)) =
            ((n : ℝ) ^ 2 / (33 * (k : ℝ) * Real.log (q : ℝ))) * ((33 / 20 : ℝ) * Real.log (q : ℝ)) := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          have hlq0 : Real.log (q : ℝ) ≠ 0 := hlogq_pos.ne'
          field_simp
        rw [hnum, mul_comm (2 * Real.log (n : ℝ))]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h2.trans h1
    exact hlhs.trans hrhs
  have h1 := choose_add_le_exp_mul (n := n) (ℓ := ℓ) (m := k * t) hℓ_pos
  have h2 : Real.exp (((k * t : ℕ) : ℝ) * (n : ℝ) / (ℓ : ℝ)) ≤ (n : ℝ) ^ 2 := by
    calc Real.exp (((k * t : ℕ) : ℝ) * (n : ℝ) / (ℓ : ℝ))
        ≤ Real.exp (2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hshift_exp
      _ = (Real.exp (Real.log (n : ℝ))) ^ 2 := by
          rw [show (2 : ℝ) * Real.log (n : ℝ) = (2 : ℕ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul]
      _ = (n : ℝ) ^ 2 := by rw [Real.exp_log hn_pos]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

private theorem kst16_lemma12_choose_bd {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀) :
    let n := 9 * m₀
    let k := kstK m₀
    let q := kstQ m₀
    let D_thr := kstDThr m₀
    let t := kstGroupT m₀
    let r := (D_thr + t - 1) / t
    (Nat.choose (max r k) k : ℝ) ≤ (q : ℝ) ^ k * Real.exp 6 / (n : ℝ) ^ 6 := by
  set n := 9 * m₀
  set k := kstK m₀
  set q := kstQ m₀
  set D_thr := kstDThr m₀
  set t := kstGroupT m₀
  set r := (D_thr + t - 1) / t
  let P := mkKST16ParamSpec hn
  have hDbd := kstDThr_bounds hn
  have htbd := kstGroupT_bounds hn
  have hlog : (100 : ℝ) < Real.log (n : ℝ) := hundred_lt_log_of_ge_kstN0 hn
  have hsmall : 1000000 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := log_sq_small_of_ge_kstN0 hn
  have hk_ge : 100 ≤ k := P.hk_ge
  have hk_le_log : (k : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
  have hlog_lt_k1 : Real.log (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_ratio : (99 / 100 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := kstN0_gt_15M; omega) hn
    exact_mod_cast this
  have he7_lt : Real.exp 1 * Real.exp 6 < (1200 : ℝ) := by
    rw [← Real.exp_add, show (1 : ℝ) + 6 = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 7 < (272 / 100 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (272 / 100 : ℝ) ^ 7 < 1200 := by norm_num
    exact hpow.trans hnum
  have hbase_le : Real.exp 1 * ((max r k : ℕ) : ℝ) / (k : ℝ) ≤ (q : ℝ) / Real.exp 6 := by
    rw [div_le_div_iff₀ (by positivity) (Real.exp_pos 6)]
    have hq_mul_k : (99 / 100000 : ℝ) * (n : ℝ) ≤ (q : ℝ) * (k : ℝ) := by
      have h1 : (n : ℝ) / 1000 < (q : ℝ) * Real.log (n : ℝ) := by
        have hpos : (0 : ℝ) < 1000 * Real.log (n : ℝ) := by positivity
        have h := (div_lt_iff₀ hpos).mp P.hq_gt
        linarith
      have h2 := mul_le_mul_of_nonneg_left hk_ratio (Nat.cast_nonneg q)
      linarith
    have hmax_le : ((max r k : ℕ) : ℝ) ≤ (8 / 15000000 : ℝ) * (n : ℝ) := by
      have hk_small : (k : ℝ) ≤ (8 / 15000000 : ℝ) * (n : ℝ) := by
        have h1 : 100 * (k : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        linarith
      have hr_small : (r : ℝ) ≤ (8 / 15000000 : ℝ) * (n : ℝ) := by
        have hr_div : (r : ℝ) ≤ (D_thr : ℝ) / (t : ℝ) + 1 := by
          dsimp only [r]
          have h1 : ((D_thr + t - 1) / t : ℕ) * t ≤ D_thr + t - 1 := Nat.div_mul_le_self _ _
          have h2 : (((D_thr + t - 1) / t : ℕ) : ℝ) * (t : ℝ) ≤ (D_thr : ℝ) + (t : ℝ) := by
            have hnat : ((D_thr + t - 1) / t) * t ≤ D_thr + t := h1.trans (by omega)
            exact_mod_cast hnat
          have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr htbd.1
          have h3 : ((D_thr : ℝ) / (t : ℝ) + 1) * (t : ℝ) = (D_thr : ℝ) + (t : ℝ) := by
            field_simp
          exact le_of_mul_le_mul_right (by linarith) ht0
        have hDt : (D_thr : ℝ) / (t : ℝ) ≤ (7 / 15000000 : ℝ) * (n : ℝ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr htbd.1)]
          have h1 : (n : ℝ) ^ 2 / (45000000 * (Real.log (n : ℝ)) ^ 2) ≤
              (7 / 15000000 : ℝ) * (n : ℝ) * ((n : ℝ) / (21 * (k : ℝ) ^ 2)) := by
            have heq : (7 / 15000000 : ℝ) * (n : ℝ) * ((n : ℝ) / (21 * (k : ℝ) ^ 2)) =
                (n : ℝ) ^ 2 / (45000000 * (k : ℝ) ^ 2) := by ring
            rw [heq]
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have hk2 : (k : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
              have h := mul_le_mul hk_le_log hk_le_log (Nat.cast_nonneg k) (by linarith)
              simpa [sq] using h
            linarith
          have h2 := mul_le_mul_of_nonneg_left htbd.2.2
            (show (0 : ℝ) ≤ (7 / 15000000 : ℝ) * (n : ℝ) by positivity)
          exact hDbd.2.2.1.trans (h1.trans h2)
        have h1_le : (1 : ℝ) ≤ (1 / 15000000 : ℝ) * (n : ℝ) := by
          have hR : (15000000 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by have := kstN0_gt_15M; omega : 15000000 ≤ n)
          linarith
        linarith
      rcases le_total r k with h | h
      · rw [max_eq_right h]; exact hk_small
      · rw [max_eq_left h]; exact hr_small
    calc Real.exp 1 * ((max r k : ℕ) : ℝ) * Real.exp 6
        = (Real.exp 1 * Real.exp 6) * ((max r k : ℕ) : ℝ) := by ring
      _ ≤ 1200 * ((8 / 15000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul he7_lt.le hmax_le (Nat.cast_nonneg _) (by norm_num)
      _ ≤ (99 / 100000 : ℝ) * (n : ℝ) := by linarith [hn_pos]
      _ ≤ (q : ℝ) * (k : ℝ) := hq_mul_k
  have h1 := choose_le_exp_mul_div_pow (r := max r k) (k := k) (by omega)
  have h2 : (Real.exp 1 * ((max r k : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ ((q : ℝ) / Real.exp 6) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase_le k
  have h3 : ((q : ℝ) / Real.exp 6) ^ k = (q : ℝ) ^ k / Real.exp (6 * (k : ℝ)) := by
    rw [div_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hexp_ge : (n : ℝ) ^ 6 / Real.exp 6 ≤ Real.exp (6 * (k : ℝ)) := by
    have hn6 : (n : ℝ) ^ 6 = Real.exp (6 * Real.log (n : ℝ)) := by
      rw [show (6 : ℝ) * Real.log (n : ℝ) = (6 : ℕ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    rw [hn6, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [hlog_lt_k1])
  have h4 : (q : ℝ) ^ k / Real.exp (6 * (k : ℝ)) ≤ (q : ℝ) ^ k * Real.exp 6 / (n : ℝ) ^ 6 := by
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (show (0 : ℝ) ≤ (q : ℝ) ^ k * Real.exp 6 by positivity)
    have heq : (q : ℝ) ^ k * Real.exp 6 * ((n : ℝ) ^ 6 / Real.exp 6) = (q : ℝ) ^ k * (n : ℝ) ^ 6 := by
      field_simp
    linarith
  exact h1.trans (h2.trans (h3 ▸ h4))

/-- **KST '16 Lemma 12 (`kst16_lemma12_case2_supercubic`):**
Over **every field `[Field F]`**, if an unrestricted `SigmaPiSigma F (30 * m₀)` circuit `C`
computes `kstTargetPoly F m₀ hn` (`kstN0 ≤ 9 * m₀`) and has at most `m₀` heavy product gates of
`x`-degree `≥ kstDThr m₀`, then `C` has strictly more than `(9 * m₀) ^ 3` positive-fan-in product
gates — and hence strictly more than `(9 * m₀) ^ 3` total product gates, bottom product wires, and
total size. -/
theorem kst16_lemma12_case2_supercubic {F : Type} [Field F] [DecidableEq F] {m₀ : ℕ}
    (hn : kstN0 ≤ 9 * m₀)
    (C : SigmaPiSigma F (30 * m₀)) (hC : C.toMvPoly = kstTargetPoly F m₀ hn)
    (hheavy : (C.gates.filter fun G => kstDThr m₀ ≤ gateXDeg m₀ G).length ≤ m₀) :
    (9 * m₀) ^ 3 < (C.gates.filter fun G => 1 ≤ G.factors.length).length ∧
    (9 * m₀) ^ 3 < C.size ∧
    (9 * m₀) ^ 3 < sigmaPiSigmaBottomProdWires C ∧
    (9 * m₀) ^ 3 < sigmaPiSigmaTotalSize C := by
  set n := 9 * m₀
  set k := kstK m₀
  set q := kstQ m₀
  set ℓ := kstEll m₀
  set D_thr := kstDThr m₀
  set t := kstGroupT m₀
  let P := mkKST16ParamSpec hn
  have hDbd := kstDThr_bounds hn
  have htbd := kstGroupT_bounds hn
  have hk_ge : 100 ≤ k := P.hk_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := kstN0_gt_15M; omega) hn
    exact_mod_cast this
  -- Apply Lemma 6 & Cor. 7 affine pruning
  obtain ⟨S, hS, σ, D, hDeval, hDsize, hDnz, hDdeg⟩ :=
    kst16_lemma6_and_cor7_affine_pruning hDbd.1 C hheavy
  -- Upper bound on `sspDim` of `D` via Lemma 8 (`sigmaPiSigma_sspDim_grouped_le_nz`)
  set r := (D_thr + t - 1) / t
  have hDdeg' : ∀ G ∈ D.gates, depth3ProdGateZDeg F (isRedY m₀) G ≤ D_thr :=
    fun G hG => (hDdeg G hG).le
  have hub := sigmaPiSigma_sspDim_grouped_le_nz F (k := k) (ℓ := ℓ) (w := D_thr) (isRedY m₀)
    (by omega : 1 ≤ k) htbd.1 D hDdeg'
  rw [card_ZVars_isRedY m₀, ← Nat.add_assoc] at hub
  -- Lower bound on `sspDim` of `D` via Theorem 5
  have hlb := kst16_theorem5_sspDim_lb (F := F) hn S hS σ
  rw [← hC, ← hDeval] at hlb
  set s_nz := (D.gates.filter fun G => 1 ≤ G.factors.length).length
  have hcomb_nat : q ^ k * Nat.choose (n + ℓ) n ≤
      2 * (s_nz * (Nat.choose (max r k) k * Nat.choose (n + ℓ + k * t) n)) :=
    hlb.trans (Nat.mul_le_mul_left 2 hub)
  have hcomb : (q : ℝ) ^ k * (Nat.choose (n + ℓ) n : ℝ) ≤
      2 * (s_nz : ℝ) * (Nat.choose (max r k) k : ℝ) * (Nat.choose (n + ℓ + k * t) n : ℝ) := by
    have hcast : ((q ^ k * Nat.choose (n + ℓ) n : ℕ) : ℝ) ≤
        ((2 * (s_nz * (Nat.choose (max r k) k * Nat.choose (n + ℓ + k * t) n)) : ℕ) : ℝ) := by
      exact_mod_cast hcomb_nat
    push_cast at hcast
    linarith
  have hshift_bd : (Nat.choose (n + ℓ + k * t) n : ℝ) ≤ (n : ℝ) ^ 2 * (Nat.choose (n + ℓ) n : ℝ) :=
    kst16_lemma12_shift_bd hn
  have hchoose_bd : (Nat.choose (max r k) k : ℝ) ≤ (q : ℝ) ^ k * Real.exp 6 / (n : ℝ) ^ 6 :=
    kst16_lemma12_choose_bd hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr P.hq_prime.pos
  -- Combine bounds and cancel `q^k * C(n + ℓ, n) > 0`
  have hch_pos : (0 : ℝ) < (Nat.choose (n + ℓ) n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  have hprod_le : (q : ℝ) ^ k * (Nat.choose (n + ℓ) n : ℝ) ≤
      (2 * (s_nz : ℝ) * Real.exp 6 / (n : ℝ) ^ 4) * ((q : ℝ) ^ k * (Nat.choose (n + ℓ) n : ℝ)) := by
    calc (q : ℝ) ^ k * (Nat.choose (n + ℓ) n : ℝ)
        ≤ 2 * (s_nz : ℝ) * (Nat.choose (max r k) k : ℝ) * (Nat.choose (n + ℓ + k * t) n : ℝ) := hcomb
      _ ≤ 2 * (s_nz : ℝ) * ((q : ℝ) ^ k * Real.exp 6 / (n : ℝ) ^ 6) *
            ((n : ℝ) ^ 2 * (Nat.choose (n + ℓ) n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hchoose_bd (show (0 : ℝ) ≤ 2 * (s_nz : ℝ) by positivity)
          exact mul_le_mul h1 hshift_bd (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (s_nz : ℝ) * Real.exp 6 / (n : ℝ) ^ 4) * ((q : ℝ) ^ k * (Nat.choose (n + ℓ) n : ℝ)) := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
  have h1_le : (1 : ℝ) ≤ 2 * (s_nz : ℝ) * Real.exp 6 / (n : ℝ) ^ 4 := by
    have hpos : (0 : ℝ) < (q : ℝ) ^ k * (Nat.choose (n + ℓ) n : ℝ) := mul_pos hqk_pos hch_pos
    exact le_of_mul_le_mul_right (by simpa using hprod_le) hpos
  have hn4_le : (n : ℝ) ^ 4 ≤ 2 * (s_nz : ℝ) * Real.exp 6 := by
    have h := (le_div_iff₀ (show (0 : ℝ) < (n : ℝ) ^ 4 by positivity)).mp h1_le
    linarith
  have he6_lt : 2 * Real.exp 6 < (1000 : ℝ) := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 6 < (272 / 100 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2 : ℝ) * (272 / 100 : ℝ) ^ 6 < 1000 := by norm_num
    linarith
  have hn_gt_1000 : (1000 : ℝ) < (n : ℝ) := by
    have : 1000 < n := by have := kstN0_gt_15M; omega
    exact_mod_cast this
  have hsnz_gt_R : (n : ℝ) ^ 3 < (s_nz : ℝ) := by
    have h1 : 1000 * (n : ℝ) ^ 3 < (n : ℝ) ^ 4 := by
      have : (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 := by ring
      rw [this]; exact mul_lt_mul_of_pos_right hn_gt_1000 (by positivity)
    have h2 : 2 * (s_nz : ℝ) * Real.exp 6 ≤ 1000 * (s_nz : ℝ) := by
      have : 2 * (s_nz : ℝ) * Real.exp 6 = (2 * Real.exp 6) * (s_nz : ℝ) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right he6_lt.le (Nat.cast_nonneg _)
    linarith
  have hsnz_gt : n ^ 3 < s_nz := by exact_mod_cast hsnz_gt_R
  have hCnz_gt : n ^ 3 < (C.gates.filter fun G => 1 ≤ G.factors.length).length :=
    lt_of_lt_of_le hsnz_gt hDnz
  have hCsize_gt : n ^ 3 < C.size :=
    lt_of_lt_of_le hCnz_gt (List.length_filter_le _ C.gates)
  have hCwires_le : (C.gates.filter fun G => 1 ≤ G.factors.length).length ≤
      sigmaPiSigmaBottomProdWires C := by
    unfold sigmaPiSigmaBottomProdWires
    induction C.gates with
    | nil => simp
    | cons G tl ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs with hG
        · simp only [List.length_cons]
          have h1 : 1 ≤ G.factors.length := of_decide_eq_true hG
          omega
        · omega
  have hCwires_gt : n ^ 3 < sigmaPiSigmaBottomProdWires C := lt_of_lt_of_le hCnz_gt hCwires_le
  have hCtot_gt : n ^ 3 < sigmaPiSigmaTotalSize C := by
    unfold sigmaPiSigmaTotalSize; omega
  exact ⟨hCnz_gt, hCsize_gt, hCwires_gt, hCtot_gt⟩

/-- **KST '16 Theorem 1 (`kst16_theorem1_almost_cubic_depth3_lb`):**
Over **every field `[Field F]`**, for every `m₀` with `kstN0 ≤ 9 * m₀`, every unrestricted
non-homogeneous `SigmaPiSigma F (30 * m₀)` circuit `C` computing the explicit homogeneous
multilinear `InVNP` polynomial `kstTargetPoly F m₀ hn` satisfies:
`n ^ 3 ≤ 900000000 * (Real.log n) ^ 2 * sigmaPiSigmaBottomProdWires C` (and identically for
`sigmaPiSigmaTotalSize C`), where `n = 9 * m₀`, and in terms of the total variable count
`N = 30 * m₀`: `N ^ 3 ≤ 40000000000 * (Real.log N) ^ 2 * sigmaPiSigmaBottomProdWires C`. -/
theorem kst16_theorem1_almost_cubic_depth3_lb {F : Type} [Field F] {m₀ : ℕ} (hn : kstN0 ≤ 9 * m₀)
    (C : SigmaPiSigma F (30 * m₀)) (hC : C.toMvPoly = kstTargetPoly F m₀ hn) :
    ((9 * m₀ : ℕ) : ℝ) ^ 3 ≤
      900000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) ∧
    ((9 * m₀ : ℕ) : ℝ) ^ 3 ≤
      900000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaTotalSize C : ℝ) ∧
    ((30 * m₀ : ℕ) : ℝ) ^ 3 ≤
      40000000000 * (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) := by
  classical
  set n := 9 * m₀
  have hlog : (100 : ℝ) < Real.log (n : ℝ) := hundred_lt_log_of_ge_kstN0 hn
  have htot_ge : sigmaPiSigmaBottomProdWires C ≤ sigmaPiSigmaTotalSize C := by
    unfold sigmaPiSigmaTotalSize; omega
  have hmain : (n : ℝ) ^ 3 ≤
      900000000 * (Real.log (n : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) := by
    by_cases hheavy : (C.gates.filter fun G => kstDThr m₀ ≤ gateXDeg m₀ G).length ≤ m₀
    · -- Case 2: super-cubic lower bound via Lemma 12
      have h12 := (kst16_lemma12_case2_supercubic hn C hC hheavy).2.2.1
      have h12R : (n : ℝ) ^ 3 < (sigmaPiSigmaBottomProdWires C : ℝ) := by exact_mod_cast h12
      have hfac : (1 : ℝ) ≤ 900000000 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
      calc (n : ℝ) ^ 3
          = 1 * (n : ℝ) ^ 3 := (one_mul _).symm
        _ ≤ (900000000 * (Real.log (n : ℝ)) ^ 2) * (sigmaPiSigmaBottomProdWires C : ℝ) :=
            mul_le_mul hfac h12R.le (by positivity) (by positivity)
    · -- Case 1: more than `m₀` heavy gates each contributing `≥ kstDThr m₀` bottom product wires
      push Not at hheavy
      have hsum_ge : ∀ gs : List (Depth3ProdGate F (30 * m₀)),
          (gs.filter fun G => kstDThr m₀ ≤ gateXDeg m₀ G).length * kstDThr m₀ ≤
            (gs.map fun G => G.factors.length).sum := by
        intro gs
        induction gs with
        | nil => simp
        | cons G tl ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            split_ifs with hG
            · simp only [List.length_cons, Nat.succ_mul]
              have hlen : kstDThr m₀ ≤ G.factors.length := by
                have h1 : kstDThr m₀ ≤ gateXDeg m₀ G := of_decide_eq_true hG
                have h2 : gateXDeg m₀ G ≤ G.factors.length := List.length_filter_le _ _
                omega
              omega
            · omega
      have hW_ge : m₀ * kstDThr m₀ ≤ sigmaPiSigmaBottomProdWires C := by
        unfold sigmaPiSigmaBottomProdWires
        exact (Nat.mul_le_mul_right _ hheavy.le).trans (hsum_ge C.gates)
      have hWR : (m₀ : ℝ) * (kstDThr m₀ : ℝ) ≤ (sigmaPiSigmaBottomProdWires C : ℝ) := by
        exact_mod_cast hW_ge
      have hDlo := (kstDThr_bounds hn).2.1
      have hm0_eq : (9 : ℝ) * (m₀ : ℝ) = (n : ℝ) := by exact_mod_cast (rfl : 9 * m₀ = n)
      have h1 : (n : ℝ) ^ 3 / (900000000 * (Real.log (n : ℝ)) ^ 2) ≤
          (m₀ : ℝ) * (kstDThr m₀ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hDlo (Nat.cast_nonneg m₀)
        have heq : (m₀ : ℝ) * ((n : ℝ) ^ 2 / (100000000 * (Real.log (n : ℝ)) ^ 2)) =
            (n : ℝ) ^ 3 / (900000000 * (Real.log (n : ℝ)) ^ 2) := by
          have : (m₀ : ℝ) = (n : ℝ) / 9 := by linarith
          rw [this]; ring
        linarith
      have hmul_out := (div_le_iff₀ (show (0 : ℝ) < 900000000 * (Real.log (n : ℝ)) ^ 2 by
        positivity)).mp (h1.trans hWR)
      linarith
  have htot : (n : ℝ) ^ 3 ≤
      900000000 * (Real.log (n : ℝ)) ^ 2 * (sigmaPiSigmaTotalSize C : ℝ) :=
    hmain.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htot_ge) (by positivity))
  have hN : ((30 * m₀ : ℕ) : ℝ) ^ 3 ≤
      40000000000 * (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) := by
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((30 * m₀ : ℕ) : ℝ) := by
      refine Real.log_le_log ?_ ?_
      · have : 0 < n := lt_of_lt_of_le (by norm_num [kstN0] : 0 < kstN0) hn
        exact_mod_cast this
      · exact_mod_cast (by omega : 9 * m₀ ≤ 30 * m₀)
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 := by
      have := mul_le_mul hlog_le hlog_le (by linarith) (by linarith)
      simpa [sq] using this
    have h30 : ((30 * m₀ : ℕ) : ℝ) ^ 3 = (1000 / 27 : ℝ) * (n : ℝ) ^ 3 := by
      have hn_eq : (n : ℝ) = 9 * (m₀ : ℝ) := by dsimp only [n]; push_cast; rfl
      have : ((30 * m₀ : ℕ) : ℝ) = (10 / 3 : ℝ) * (n : ℝ) := by push_cast; linarith
      rw [this]; ring
    rw [h30]
    calc (1000 / 27 : ℝ) * (n : ℝ) ^ 3
        ≤ (1000 / 27 : ℝ) * (900000000 * (Real.log (n : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ)) :=
          mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ ≤ 40000000000 * (Real.log (n : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) := by
          have hcoeff : (1000 / 27 : ℝ) * 900000000 ≤ 40000000000 := by norm_num
          have h1 := mul_le_mul_of_nonneg_right hcoeff
            (show (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) by positivity)
          linarith
      _ ≤ 40000000000 * (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) := by
          gcongr
  exact ⟨hmain, htot, hN⟩

/-- Complete **Theorem 1 `InVNP` Package (`kst16_theorem1_vnp_almost_cubic_package`):**
Over **every field `[Field F]`**, `kstPolyFamily F` belongs to `InVNP F`, is homogeneous and
multilinear at every index `n = 9 * m₀ ≥ kstN0`, and every unrestricted non-homogeneous
`SigmaPiSigma` circuit computing it has `Ω(N³ / (ln N)²)` multiplicative complexity and size. -/
theorem kst16_theorem1_vnp_almost_cubic_package (F : Type) [Field F] :
    InVNP F (kstPolyFamily F) ∧
    (∀ (m₀ : ℕ) (hn : kstN0 ≤ 9 * m₀),
      (kstTargetPoly F m₀ hn).IsHomogeneous (9 * m₀ + kstK m₀ + kstQ m₀ * (160 * kstK m₀)) ∧
      (∀ μ ∈ (kstTargetPoly F m₀ hn).support, ∀ v : Fin (30 * m₀), μ v ≤ 1) ∧
      (∀ C : SigmaPiSigma F (30 * m₀), C.toMvPoly = kstTargetPoly F m₀ hn →
        ((30 * m₀ : ℕ) : ℝ) ^ 3 ≤
          40000000000 * (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaBottomProdWires C : ℝ) ∧
        ((30 * m₀ : ℕ) : ℝ) ^ 3 ≤
          40000000000 * (Real.log ((30 * m₀ : ℕ) : ℝ)) ^ 2 * (sigmaPiSigmaTotalSize C : ℝ))) := by
  refine ⟨kstPolyFamily_inVNP F, fun m₀ hn => ?_⟩
  have hhm := kstTargetPoly_isHomogeneous_and_multilinear F m₀ hn
  refine ⟨hhm.1, hhm.2, fun C hC => ?_⟩
  have h1 := kst16_theorem1_almost_cubic_depth3_lb hn C hC
  have htot_ge : sigmaPiSigmaBottomProdWires C ≤ sigmaPiSigmaTotalSize C := by
    unfold sigmaPiSigmaTotalSize; omega
  exact ⟨h1.2.2, h1.2.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htot_ge) (by positivity))⟩

end Theorem1

/-! ## Section 2: Arbitrary-Field Ben-Or Reduction & Symmetric Circuit Lower Bound (`Theorem 2`) -/

section Theorem2

/-- Shpilka's (2001) **Symmetric Arithmetic Circuit** model (`SymmetricCircuit F N`):
a bottom layer of `size = m` affine linear forms `ℓ_0, …, ℓ_{m-1}` in `N` variables feeding a
single top gate computing the degree-`deg` elementary symmetric polynomial
`ESym_m^{deg}(ℓ_0, …, ℓ_{m-1})`. -/
structure SymmetricCircuit (F : Type) (N : ℕ) where
  -- Number `m` of bottom affine linear-form gates (defined as the circuit size).
  size : ℕ
  -- Degree `d` of the top elementary symmetric gate `ESym_m^d`.
  deg : ℕ
  -- The `m` bottom affine linear forms.
  forms : Fin size → LinearForm F N

/-- Formal polynomial `ESym_m^d(ℓ_0, …, ℓ_{m-1}) ∈ F[X_0, …, X_{N-1}]` computed by a
`SymmetricCircuit`. -/
noncomputable def SymmetricCircuit.toMvPoly {F : Type} [CommSemiring F] {N : ℕ}
    (S : SymmetricCircuit F N) : MvPolynomial (Fin N) F :=
  substLinearForm S.forms (esym F S.size S.deg)

/-- **Arbitrary-Field Ben-Or Interpolation Reduction (`benOr_symmetric_to_sigmaPiSigma_anyField`):**
Over **every field `[Field F]`** possessing at least `S.size + 1` distinct elements (witnessed by
an embedding `pts : Fin (S.size + 1) ↪ F`), any `SymmetricCircuit F N` of size `m = S.size` is
equivalent to an explicit `SigmaPiSigma F N` circuit `D` of top fan-in `m + 1`, uniform product
fan-in `m`, and bottom multiplication wire count `m * (m + 1)`. -/
theorem benOr_symmetric_to_sigmaPiSigma_anyField {F : Type} [Field F] {N : ℕ}
    (S : SymmetricCircuit F N) (pts : Fin (S.size + 1) ↪ F) :
    ∃ D : SigmaPiSigma F N,
      D.toMvPoly = S.toMvPoly ∧
      D.size = S.size + 1 ∧
      (∀ G ∈ D.gates, G.factors.length = S.size) ∧
      sigmaPiSigmaBottomProdWires D = S.size * (S.size + 1) := by
  classical
  let B : SigmaPiSigma F S.size := benOrESymCircuit pts S.deg
  let D : SigmaPiSigma F N := substInDepth3SPS S.forms B
  have hB := benOr_esym_nonhomog_depth3_ub pts pts.injective S.deg
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · rw [substInDepth3SPS_toMvPoly, hB.1]; rfl
  · rw [substInDepth3SPS_size, benOrESymCircuit_size]
  · intro G hG
    unfold D substInDepth3SPS at hG
    obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
    rw [substInProdGate_factors_length]
    unfold B benOrESymCircuit at hG₀
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hG₀
    simp
  · unfold sigmaPiSigmaBottomProdWires D substInDepth3SPS
    rw [List.map_map]
    have hcomp : ((fun G : Depth3ProdGate F N => G.factors.length) ∘ substInProdGate S.forms) =
        fun G : Depth3ProdGate F S.size => G.factors.length := by
      funext G; exact substInProdGate_factors_length S.forms G
    rw [hcomp]
    unfold B benOrESymCircuit
    rw [List.map_map]
    have hrep : ((List.finRange (S.size + 1)).map
        ((fun G : Depth3ProdGate F S.size => G.factors.length) ∘
          fun j : Fin (S.size + 1) =>
            ⟨(Lagrange.basis Finset.univ (pts : Fin (S.size + 1) → F) j).coeff S.deg,
              (List.finRange S.size).map fun i : Fin S.size =>
                ⟨1, fun r => if r = i then pts j else 0⟩⟩)) =
        List.replicate (S.size + 1) S.size :=
      List.ext_getElem (by simp) fun j _ _ => by simp
    rw [hrep, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- **KST '16 Theorem 2 over Arbitrary Fields of Size `> m`
(`kst16_theorem2_symmetric_circuit_lb_anyField`):**
Over **every field `[Field F]`**, for any `m₀` with `kstN0 ≤ 9 * m₀` and any symmetric circuit
`S : SymmetricCircuit F (30 * m₀)` computing `kstTargetPoly F m₀ hn` such that `|F| > S.size`
(witnessed by `pts : Fin (S.size + 1) ↪ F`), we have `kstDThr m₀ ≤ S.size`, and hence
`n ^ 2 ≤ 100000000 * (Real.log n) ^ 2 * S.size` (`Ω(n² / (ln n)²)`). -/
theorem kst16_theorem2_symmetric_circuit_lb_anyField {F : Type} [Field F] {m₀ : ℕ}
    (hn : kstN0 ≤ 9 * m₀) (S : SymmetricCircuit F (30 * m₀))
    (hS : S.toMvPoly = kstTargetPoly F m₀ hn) (pts : Fin (S.size + 1) ↪ F) :
    kstDThr m₀ ≤ S.size ∧
    ((9 * m₀ : ℕ) : ℝ) ^ 2 ≤ 100000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 * (S.size : ℝ) := by
  classical
  have hge : kstDThr m₀ ≤ S.size := by
    by_contra hlt
    push Not at hlt
    obtain ⟨D, hDeval, hDsize, hDfan, _⟩ := benOr_symmetric_to_sigmaPiSigma_anyField S pts
    have hDheavy : (D.gates.filter fun G => kstDThr m₀ ≤ gateXDeg m₀ G).length ≤ m₀ := by
      have hnil : D.gates.filter (fun G => kstDThr m₀ ≤ gateXDeg m₀ G) = [] := by
        rw [List.filter_eq_nil_iff]
        intro G hG
        have hxle : gateXDeg m₀ G ≤ G.factors.length := List.length_filter_le _ _
        have hlen := hDfan G hG
        simp only [decide_eq_true_eq]
        omega
      rw [hnil]; simp
    have h12 := (kst16_lemma12_case2_supercubic hn D (hDeval.trans hS) hDheavy).2.1
    have hDlt : kstDThr m₀ < (9 * m₀) ^ 2 := (kstDThr_bounds hn).2.2.2
    have hn1 : 1 ≤ 9 * m₀ := le_trans (by norm_num [kstN0] : 1 ≤ kstN0) hn
    have hsq_le_cube : (9 * m₀) ^ 2 ≤ (9 * m₀) ^ 3 := by
      have : (9 * m₀) ^ 3 = (9 * m₀) * (9 * m₀) ^ 2 := by ring
      nlinarith
    omega
  have hDlo := (kstDThr_bounds hn).2.1
  have hlog : (100 : ℝ) < Real.log ((9 * m₀ : ℕ) : ℝ) := hundred_lt_log_of_ge_kstN0 hn
  have hS_R : (kstDThr m₀ : ℝ) ≤ (S.size : ℝ) := Nat.cast_le.mpr hge
  have hmul_out := (div_le_iff₀ (show (0 : ℝ) < 100000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 by
    positivity)).mp (hDlo.trans hS_R)
  exact ⟨hge, by linarith⟩

/-- **KST '16 Theorem 2 over Every Infinite Field (`kst16_theorem2_symmetric_circuit_lb_infinite`):**
Over **every infinite field `[Field F] [Infinite F]`**, every symmetric circuit
`S : SymmetricCircuit F (30 * m₀)` computing `kstTargetPoly F m₀ hn` (`kstN0 ≤ 9 * m₀`) requires
size `Ω(n² / (ln n)²)` (`n ^ 2 ≤ 100000000 * (Real.log n) ^ 2 * S.size`). -/
theorem kst16_theorem2_symmetric_circuit_lb_infinite {F : Type} [Field F] [Infinite F] {m₀ : ℕ}
    (hn : kstN0 ≤ 9 * m₀) (S : SymmetricCircuit F (30 * m₀))
    (hS : S.toMvPoly = kstTargetPoly F m₀ hn) :
    kstDThr m₀ ≤ S.size ∧
    ((9 * m₀ : ℕ) : ℝ) ^ 2 ≤ 100000000 * (Real.log ((9 * m₀ : ℕ) : ℝ)) ^ 2 * (S.size : ℝ) := by
  let emb : Fin (S.size + 1) ↪ F :=
    ⟨fun i => Infinite.natEmbedding F i.val,
      fun i j h => Fin.ext ((Infinite.natEmbedding F).injective h)⟩
  exact kst16_theorem2_symmetric_circuit_lb_anyField hn S hS emb

end Theorem2

/-! ## Section 3: High-Degree (`d ≥ n`) Homogeneous `ΣΠΣ` Exponential Lower Bound (`Theorem 3`) -/

section Theorem3

/-- Width constant `w = 1024 = 2^10` for the high-degree ABP polynomial family `f_{n,d}`. -/
def hdW : ℕ := 1024

/-- Exponent-block multiplicity `α = 18` for `F_{w,k,r,α}`. -/
def hdAlpha : ℕ := 18

/-- Exact number of variables per block: `2 * α * w + w^2 = 36864 + 1048576 = 1085440`. -/
def hdBlockSize : ℕ := 2 * hdAlpha * hdW + hdW * hdW

private theorem hd_left_lt {j : Fin hdAlpha} {a : Fin hdW} :
    j.val * hdW + a.val < hdAlpha * hdW := by
  have hj : j.val < 18 := j.isLt
  have ha : a.val < 1024 := a.isLt
  change j.val * 1024 + a.val < 18 * 1024
  omega

private theorem hd_right_lt {j : Fin hdAlpha} {b : Fin hdW} :
    hdAlpha * hdW + j.val * hdW + b.val < 2 * hdAlpha * hdW := by
  have hj : j.val < 18 := j.isLt
  have hb : b.val < 1024 := b.isLt
  change 18 * 1024 + j.val * 1024 + b.val < 2 * 18 * 1024
  omega

private theorem hd_alpha_lt_2alpha : hdAlpha * hdW < 2 * hdAlpha * hdW := by decide

private theorem hd_2alpha_lt_blk : 2 * hdAlpha * hdW < hdBlockSize := by decide

/-- Number of active blocks `k = n / hdBlockSize` for an `n`-variate polynomial. -/
def hdK (n : ℕ) : ℕ := n / hdBlockSize

/-- Per-variable exponent `r = d / (54 * hdK n)` (`= d / (3 * α * k)`). -/
def hdR (n d : ℕ) : ℕ := d / (3 * hdAlpha * hdK n)

/-- Core polynomial degree `d̃ = hdK n * (2 * hdAlpha * hdR n d + 1)`. -/
def hdDTilde (n d : ℕ) : ℕ := hdK n * (2 * hdAlpha * hdR n d + 1)

/-- Elementary parameter inequalities for every `n ≥ hdBlockSize` and `d ≥ n`. -/
theorem hdParams_bounds {n d : ℕ} (hn : hdBlockSize ≤ n) (hd : n ≤ d) :
    1 ≤ hdK n ∧ 20100 ≤ hdR n d ∧ hdDTilde n d ≤ d ∧
    hdK n * hdBlockSize ≤ n := by
  have hk : 1 ≤ hdK n := by
    unfold hdK hdBlockSize hdAlpha hdW at *; omega
  have hkn : hdK n * hdBlockSize ≤ n := Nat.div_mul_le_self n hdBlockSize
  have hr_ge : 20100 ≤ hdR n d := by
    unfold hdR
    have hpos : 0 < 3 * hdAlpha * hdK n := by unfold hdAlpha; omega
    rw [Nat.le_div_iff_mul_le hpos]
    have h1 : 20100 * (3 * hdAlpha * hdK n) = hdK n * 1085400 := by unfold hdAlpha; ring
    have h2 : hdK n * 1085400 ≤ hdK n * hdBlockSize :=
      Nat.mul_le_mul_left _ (by unfold hdBlockSize hdAlpha hdW; omega)
    omega
  have hdtilde_le : hdDTilde n d ≤ d := by
    unfold hdDTilde
    have hr_mul : hdR n d * (3 * hdAlpha * hdK n) ≤ d := Nat.div_mul_le_self d _
    have hstep : hdK n * (2 * hdAlpha * hdR n d + 1) ≤ hdR n d * (3 * hdAlpha * hdK n) := by
      have h1 : hdK n * (2 * hdAlpha * hdR n d + 1) =
          hdK n * (2 * hdAlpha * hdR n d) + hdK n := by ring
      have h2 : hdR n d * (3 * hdAlpha * hdK n) =
          hdK n * (2 * hdAlpha * hdR n d) + hdK n * (hdAlpha * hdR n d) := by ring
      have h3 : hdK n ≤ hdK n * (hdAlpha * hdR n d) :=
        Nat.le_mul_of_pos_right _ (by unfold hdAlpha; omega)
      omega
    exact hstep.trans hr_mul
  exact ⟨hk, hr_ge, hdtilde_le, hkn⟩

/-- Left `x`-variable index `x^{(i)}_{L, j, a}` in `Fin n` (placed in the first `18 * 1024`
coordinates of block `i`, so index `0` is `hdXLVar 0 0 0` and always an `x`-variable). -/
def hdXLVar {n : ℕ} (_hn : hdBlockSize ≤ n) (i : Fin (hdK n)) (j : Fin hdAlpha) (a : Fin hdW) :
    Fin n :=
  ⟨i.val * hdBlockSize + j.val * hdW + a.val, by
    have hkn : hdK n * hdBlockSize ≤ n := Nat.div_mul_le_self n hdBlockSize
    have hi := i.isLt
    have hblk : j.val * hdW + a.val < hdBlockSize :=
      lt_trans hd_left_lt (lt_trans hd_alpha_lt_2alpha hd_2alpha_lt_blk)
    calc i.val * hdBlockSize + j.val * hdW + a.val
        < i.val * hdBlockSize + hdBlockSize := by omega
      _ = (i.val + 1) * hdBlockSize := by ring
      _ ≤ hdK n * hdBlockSize := Nat.mul_le_mul_right _ hi
      _ ≤ n := hkn⟩

/-- Right `x`-variable index `x^{(i)}_{R, j, b}` in `Fin n`. -/
def hdXRVar {n : ℕ} (_hn : hdBlockSize ≤ n) (i : Fin (hdK n)) (j : Fin hdAlpha) (b : Fin hdW) :
    Fin n :=
  ⟨i.val * hdBlockSize + hdAlpha * hdW + j.val * hdW + b.val, by
    have hkn : hdK n * hdBlockSize ≤ n := Nat.div_mul_le_self n hdBlockSize
    have hi := i.isLt
    have hblk : hdAlpha * hdW + j.val * hdW + b.val < hdBlockSize :=
      lt_trans hd_right_lt hd_2alpha_lt_blk
    calc i.val * hdBlockSize + hdAlpha * hdW + j.val * hdW + b.val
        < i.val * hdBlockSize + hdBlockSize := by omega
      _ = (i.val + 1) * hdBlockSize := by ring
      _ ≤ hdK n * hdBlockSize := Nat.mul_le_mul_right _ hi
      _ ≤ n := hkn⟩

/-- `y`-variable index `y^{(i)}_{a, b}` in `Fin n` (placed in the trailing `w^2` coordinates of
block `i`). -/
def hdYVar {n : ℕ} (_hn : hdBlockSize ≤ n) (i : Fin (hdK n)) (a b : Fin hdW) : Fin n :=
  ⟨i.val * hdBlockSize + 2 * hdAlpha * hdW + a.val * hdW + b.val, by
    have hkn : hdK n * hdBlockSize ≤ n := Nat.div_mul_le_self n hdBlockSize
    have hi := i.isLt; have ha := a.isLt; have hb := b.isLt
    have hblk : 2 * hdAlpha * hdW + a.val * hdW + b.val < hdBlockSize := by
      have hα : hdAlpha = 18 := rfl
      have hW : hdW = 1024 := rfl
      have hB : hdBlockSize = 1085440 := by decide
      nlinarith
    calc i.val * hdBlockSize + 2 * hdAlpha * hdW + a.val * hdW + b.val
        < i.val * hdBlockSize + hdBlockSize := by omega
      _ = (i.val + 1) * hdBlockSize := by ring
      _ ≤ hdK n * hdBlockSize := Nat.mul_le_mul_right _ hi
      _ ≤ n := hkn⟩

/-- Variable partition `hdIsY n`: places the `2 * α * w * k = 36864 * k` active `x`-variables in
`Z` (`¬ hdIsY`) and places all active `y`-variables (plus any unused remainder variables beyond
`k * hdBlockSize`) in `Y` (`hdIsY`), ensuring `#Z = 36864 * hdK n` identically and `¬ hdIsY 0`. -/
def hdIsY (n : ℕ) (v : Fin n) : Prop :=
  ¬ (v.val < hdK n * hdBlockSize ∧ v.val % hdBlockSize < 2 * hdAlpha * hdW)

instance hdIsY_decidable (n : ℕ) : DecidablePred (hdIsY n) := fun v => by
  unfold hdIsY; infer_instance

private theorem hdXLVar_isY_false {n : ℕ} (hn : hdBlockSize ≤ n) (i : Fin (hdK n))
    (j : Fin hdAlpha) (a : Fin hdW) : ¬ hdIsY n (hdXLVar hn i j a) := by
  unfold hdIsY hdXLVar
  rw [not_not]
  have h1 : j.val * hdW + a.val < 2 * hdAlpha * hdW := lt_trans hd_left_lt hd_alpha_lt_2alpha
  have h2 : j.val * hdW + a.val < hdBlockSize := lt_trans h1 hd_2alpha_lt_blk
  have hmod : (i.val * hdBlockSize + j.val * hdW + a.val) % hdBlockSize = j.val * hdW + a.val := by
    rw [show i.val * hdBlockSize + j.val * hdW + a.val =
      (j.val * hdW + a.val) + hdBlockSize * i.val by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h2]
  have hlt : i.val * hdBlockSize + j.val * hdW + a.val < hdK n * hdBlockSize := by
    have hi := i.isLt
    calc i.val * hdBlockSize + j.val * hdW + a.val
        < i.val * hdBlockSize + hdBlockSize := by omega
      _ = (i.val + 1) * hdBlockSize := by ring
      _ ≤ hdK n * hdBlockSize := Nat.mul_le_mul_right _ hi
  exact ⟨hlt, by dsimp only; rw [hmod]; exact h1⟩

private theorem hdXRVar_isY_false {n : ℕ} (hn : hdBlockSize ≤ n) (i : Fin (hdK n))
    (j : Fin hdAlpha) (b : Fin hdW) : ¬ hdIsY n (hdXRVar hn i j b) := by
  unfold hdIsY hdXRVar
  rw [not_not]
  have h1 : hdAlpha * hdW + j.val * hdW + b.val < 2 * hdAlpha * hdW := hd_right_lt
  have h2 : hdAlpha * hdW + j.val * hdW + b.val < hdBlockSize := lt_trans h1 hd_2alpha_lt_blk
  have hmod : (i.val * hdBlockSize + hdAlpha * hdW + j.val * hdW + b.val) % hdBlockSize =
      hdAlpha * hdW + j.val * hdW + b.val := by
    rw [show i.val * hdBlockSize + hdAlpha * hdW + j.val * hdW + b.val =
      (hdAlpha * hdW + j.val * hdW + b.val) + hdBlockSize * i.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have hlt : i.val * hdBlockSize + hdAlpha * hdW + j.val * hdW + b.val < hdK n * hdBlockSize := by
    have hi := i.isLt
    calc i.val * hdBlockSize + hdAlpha * hdW + j.val * hdW + b.val
        < i.val * hdBlockSize + hdBlockSize := by omega
      _ = (i.val + 1) * hdBlockSize := by ring
      _ ≤ hdK n * hdBlockSize := Nat.mul_le_mul_right _ hi
  exact ⟨hlt, by dsimp only; rw [hmod]; exact h1⟩

private theorem hdYVar_isY_true {n : ℕ} (hn : hdBlockSize ≤ n) (i : Fin (hdK n))
    (a b : Fin hdW) : hdIsY n (hdYVar hn i a b) := by
  unfold hdIsY hdYVar
  rintro ⟨_, hmod_lt⟩
  dsimp only at hmod_lt
  have hα : hdAlpha = 18 := rfl
  have hW : hdW = 1024 := rfl
  have hB : hdBlockSize = 1085440 := by decide
  have h2 : 2 * hdAlpha * hdW + a.val * hdW + b.val < hdBlockSize := by
    have := a.isLt; have := b.isLt; nlinarith
  have hmod : (i.val * hdBlockSize + 2 * hdAlpha * hdW + a.val * hdW + b.val) % hdBlockSize =
      2 * hdAlpha * hdW + a.val * hdW + b.val := by
    rw [show i.val * hdBlockSize + 2 * hdAlpha * hdW + a.val * hdW + b.val =
      (2 * hdAlpha * hdW + a.val * hdW + b.val) + hdBlockSize * i.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  rw [hmod] at hmod_lt
  omega

private theorem hdZero_isY_false {n : ℕ} (hn : hdBlockSize ≤ n) :
    ¬ hdIsY n ⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩ := by
  have hk1 : 1 ≤ hdK n := (hdParams_bounds hn le_rfl).1
  have h0 : (⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩ : Fin n) =
      hdXLVar hn ⟨0, hk1⟩ ⟨0, by unfold hdAlpha; omega⟩ ⟨0, by unfold hdW; omega⟩ := by
    ext; change 0 = 0 * hdBlockSize + 0 * hdW + 0; ring
  rw [h0]; exact hdXLVar_isY_false hn _ _ _

/-- Exact cardinality of `ZVars (hdIsY n)` is `36864 * hdK n` (`= 2 * α * w * k`) for every
`n ≥ hdBlockSize`. -/
theorem card_ZVars_hdIsY {n : ℕ} (_hn : hdBlockSize ≤ n) :
    (ZVars (hdIsY n)).card = 2 * hdAlpha * hdW * hdK n := by
  let f : Fin (hdK n) × Fin (2 * hdAlpha * hdW) → Fin n := fun p =>
    ⟨p.1.val * hdBlockSize + p.2.val, by
      have hkn : hdK n * hdBlockSize ≤ n := Nat.div_mul_le_self n hdBlockSize
      have h1 := p.1.isLt
      have h2 : p.2.val < hdBlockSize :=
        lt_of_lt_of_le p.2.isLt (by unfold hdBlockSize hdAlpha hdW; omega)
      calc p.1.val * hdBlockSize + p.2.val < p.1.val * hdBlockSize + hdBlockSize := by omega
        _ = (p.1.val + 1) * hdBlockSize := by ring
        _ ≤ hdK n * hdBlockSize := Nat.mul_le_mul_right _ h1
        _ ≤ n := hkn⟩
  have hBpos : 0 < hdBlockSize := by unfold hdBlockSize hdAlpha hdW; omega
  have hfinj : Function.Injective f := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
    have hv := congrArg Fin.val h
    dsimp only [f] at hv
    have hr1 : r₁.val < hdBlockSize :=
      lt_of_lt_of_le r₁.isLt (by unfold hdBlockSize hdAlpha hdW; omega)
    have hr2 : r₂.val < hdBlockSize :=
      lt_of_lt_of_le r₂.isLt (by unfold hdBlockSize hdAlpha hdW; omega)
    have hdiv := congrArg (· / hdBlockSize) hv
    rw [Nat.mul_comm i₁.val, Nat.mul_comm i₂.val, Nat.mul_add_div hBpos, Nat.mul_add_div hBpos,
      Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero, add_zero] at hdiv
    have hi : i₁ = i₂ := Fin.ext hdiv
    subst hi
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel hv))
  have himg : Finset.univ.image f = ZVars (hdIsY n) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ZVars, Finset.mem_filter, hdIsY,
      not_not, Prod.exists]
    constructor
    · rintro ⟨i, r, rfl⟩
      have hr : r.val < hdBlockSize :=
        lt_of_lt_of_le r.isLt (by unfold hdBlockSize hdAlpha hdW; omega)
      have hmod : (i.val * hdBlockSize + r.val) % hdBlockSize = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hlt : i.val * hdBlockSize + r.val < hdK n * hdBlockSize := by
        have hi := i.isLt
        calc i.val * hdBlockSize + r.val < i.val * hdBlockSize + hdBlockSize := by omega
          _ = (i.val + 1) * hdBlockSize := by ring
          _ ≤ hdK n * hdBlockSize := Nat.mul_le_mul_right _ hi
      exact ⟨hlt, by dsimp only [f]; rw [hmod]; exact r.isLt⟩
    · rintro ⟨hlt, hmod⟩
      refine ⟨⟨v.val / hdBlockSize, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩,
        ⟨v.val % hdBlockSize, hmod⟩, ?_⟩
      ext; dsimp only [f]
      have hdm := Nat.div_add_mod v.val hdBlockSize
      rw [Nat.mul_comm]; omega
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

private theorem hdXLVar_inj {n : ℕ} (hn : hdBlockSize ≤ n) {i₁ i₂ : Fin (hdK n)}
    {j₁ j₂ : Fin hdAlpha} {a₁ a₂ : Fin hdW}
    (h : hdXLVar hn i₁ j₁ a₁ = hdXLVar hn i₂ j₂ a₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ a₁ = a₂ := by
  have hv := congrArg Fin.val h; simp only [hdXLVar] at hv
  have h1 : j₁.val * hdW + a₁.val < hdBlockSize :=
    lt_trans hd_left_lt (lt_trans hd_alpha_lt_2alpha hd_2alpha_lt_blk)
  have h2 : j₂.val * hdW + a₂.val < hdBlockSize :=
    lt_trans hd_left_lt (lt_trans hd_alpha_lt_2alpha hd_2alpha_lt_blk)
  have hBpos : 0 < hdBlockSize := by decide
  have hdiv := congrArg (· / hdBlockSize) hv
  rw [show i₁.val * hdBlockSize + j₁.val * hdW + a₁.val = hdBlockSize * i₁.val + (j₁.val * hdW + a₁.val) by ring,
    show i₂.val * hdBlockSize + j₂.val * hdW + a₂.val = hdBlockSize * i₂.val + (j₂.val * hdW + a₂.val) by ring,
    Nat.mul_add_div hBpos, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    add_zero, add_zero] at hdiv
  have hi : i₁ = i₂ := Fin.ext hdiv; subst hi
  have hrem : j₁.val * hdW + a₁.val = j₂.val * hdW + a₂.val := by omega
  have hWpos : 0 < hdW := by decide
  have hdiv2 := congrArg (· / hdW) hrem
  rw [Nat.mul_comm j₁.val, Nat.mul_comm j₂.val, Nat.mul_add_div hWpos, Nat.mul_add_div hWpos,
    Nat.div_eq_of_lt a₁.isLt, Nat.div_eq_of_lt a₂.isLt, add_zero, add_zero] at hdiv2
  have hj : j₁ = j₂ := Fin.ext hdiv2; subst hj
  exact ⟨rfl, rfl, Fin.ext (by omega)⟩

private theorem hdXRVar_inj {n : ℕ} (hn : hdBlockSize ≤ n) {i₁ i₂ : Fin (hdK n)}
    {j₁ j₂ : Fin hdAlpha} {b₁ b₂ : Fin hdW}
    (h : hdXRVar hn i₁ j₁ b₁ = hdXRVar hn i₂ j₂ b₂) : i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h; simp only [hdXRVar] at hv
  have h1 : hdAlpha * hdW + j₁.val * hdW + b₁.val < hdBlockSize :=
    lt_trans hd_right_lt hd_2alpha_lt_blk
  have h2 : hdAlpha * hdW + j₂.val * hdW + b₂.val < hdBlockSize :=
    lt_trans hd_right_lt hd_2alpha_lt_blk
  have hBpos : 0 < hdBlockSize := by decide
  have hdiv := congrArg (· / hdBlockSize) hv
  rw [show i₁.val * hdBlockSize + hdAlpha * hdW + j₁.val * hdW + b₁.val =
      hdBlockSize * i₁.val + (hdAlpha * hdW + j₁.val * hdW + b₁.val) by ring,
    show i₂.val * hdBlockSize + hdAlpha * hdW + j₂.val * hdW + b₂.val =
      hdBlockSize * i₂.val + (hdAlpha * hdW + j₂.val * hdW + b₂.val) by ring,
    Nat.mul_add_div hBpos, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    add_zero, add_zero] at hdiv
  have hi : i₁ = i₂ := Fin.ext hdiv; subst hi
  have hrem : j₁.val * hdW + b₁.val = j₂.val * hdW + b₂.val := by omega
  have hWpos : 0 < hdW := by decide
  have hdiv2 := congrArg (· / hdW) hrem
  rw [Nat.mul_comm j₁.val, Nat.mul_comm j₂.val, Nat.mul_add_div hWpos, Nat.mul_add_div hWpos,
    Nat.div_eq_of_lt b₁.isLt, Nat.div_eq_of_lt b₂.isLt, add_zero, add_zero] at hdiv2
  have hj : j₁ = j₂ := Fin.ext hdiv2; subst hj
  exact ⟨rfl, rfl, Fin.ext (by omega)⟩

private theorem hdXLVar_ne_hdXRVar {n : ℕ} (hn : hdBlockSize ≤ n) (i₁ i₂ : Fin (hdK n))
    (j₁ j₂ : Fin hdAlpha) (a b : Fin hdW) : hdXLVar hn i₁ j₁ a ≠ hdXRVar hn i₂ j₂ b := by
  intro h
  have hv := congrArg Fin.val h; simp only [hdXLVar, hdXRVar] at hv
  have h1 : j₁.val * hdW + a.val < hdAlpha * hdW := hd_left_lt
  have h2 : hdAlpha * hdW + j₂.val * hdW + b.val < hdBlockSize :=
    lt_trans hd_right_lt hd_2alpha_lt_blk
  have hmod := congrArg (· % hdBlockSize) hv
  rw [show i₁.val * hdBlockSize + j₁.val * hdW + a.val =
      (j₁.val * hdW + a.val) + hdBlockSize * i₁.val by ring,
    show i₂.val * hdBlockSize + hdAlpha * hdW + j₂.val * hdW + b.val =
      (hdAlpha * hdW + j₂.val * hdW + b.val) + hdBlockSize * i₂.val by ring,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_trans h1 (lt_trans hd_alpha_lt_2alpha hd_2alpha_lt_blk)),
    Nat.mod_eq_of_lt h2] at hmod
  omega

private theorem hdYVar_inj {n : ℕ} (hn : hdBlockSize ≤ n) {i₁ i₂ : Fin (hdK n)}
    {a₁ a₂ b₁ b₂ : Fin hdW}
    (h : hdYVar hn i₁ a₁ b₁ = hdYVar hn i₂ a₂ b₂) : i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h; simp only [hdYVar] at hv
  have h1 : 2 * hdAlpha * hdW + a₁.val * hdW + b₁.val < hdBlockSize := by
    have := a₁.isLt; have := b₁.isLt; unfold hdBlockSize hdAlpha hdW at *; nlinarith
  have h2 : 2 * hdAlpha * hdW + a₂.val * hdW + b₂.val < hdBlockSize := by
    have := a₂.isLt; have := b₂.isLt; unfold hdBlockSize hdAlpha hdW at *; nlinarith
  have hBpos : 0 < hdBlockSize := by unfold hdBlockSize hdAlpha hdW; omega
  have hdiv := congrArg (· / hdBlockSize) hv
  rw [show i₁.val * hdBlockSize + 2 * hdAlpha * hdW + a₁.val * hdW + b₁.val =
      hdBlockSize * i₁.val + (2 * hdAlpha * hdW + a₁.val * hdW + b₁.val) by ring,
    show i₂.val * hdBlockSize + 2 * hdAlpha * hdW + a₂.val * hdW + b₂.val =
      hdBlockSize * i₂.val + (2 * hdAlpha * hdW + a₂.val * hdW + b₂.val) by ring,
    Nat.mul_add_div hBpos, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    add_zero, add_zero] at hdiv
  have hi : i₁ = i₂ := Fin.ext hdiv; subst hi
  have hrem : a₁.val * hdW + b₁.val = a₂.val * hdW + b₂.val := by omega
  have hWpos : 0 < hdW := by unfold hdW; omega
  have hdiv2 := congrArg (· / hdW) hrem
  rw [Nat.mul_comm a₁.val, Nat.mul_comm a₂.val, Nat.mul_add_div hWpos, Nat.mul_add_div hWpos,
    Nat.div_eq_of_lt b₁.isLt, Nat.div_eq_of_lt b₂.isLt, add_zero, add_zero] at hdiv2
  have ha : a₁ = a₂ := Fin.ext hdiv2; subst ha
  exact ⟨rfl, rfl, Fin.ext (by omega)⟩

/-- Block factor `g_i(y^{(i)}, x^{(i)}) = ∑_{a,b ∈ Fin w} y^{(i)}_{a,b} * (∏_j x_{L,j,a}^r) *
(∏_j x_{R,j,b}^r)` of exact homogeneous degree `2 * α * r + 1`. -/
noncomputable def hdBlockPoly (F : Type) [CommSemiring F] {n : ℕ} (hn : hdBlockSize ≤ n)
    (r : ℕ) (i : Fin (hdK n)) : MvPolynomial (Fin n) F :=
  ∑ a : Fin hdW, ∑ b : Fin hdW,
    MvPolynomial.X (hdYVar hn i a b) *
      ((∏ j : Fin hdAlpha, (MvPolynomial.X (hdXLVar hn i j a)) ^ r) *
        (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXRVar hn i j b)) ^ r))

/-- Core polynomial `F_{1024, k, r, 18} = ∏_{i : Fin k} g_i` of exact degree `hdDTilde n d`. -/
noncomputable def hdCorePoly (F : Type) [CommSemiring F] {n : ℕ} (hn : hdBlockSize ≤ n)
    (d : ℕ) : MvPolynomial (Fin n) F :=
  ∏ i : Fin (hdK n), hdBlockPoly F hn (hdR n d) i

/-- **KST '16 Theorem 3 Target Polynomial (`hdTargetPoly F n d hn`):**
`f_{n, d} = X_0 ^ (d - hdDTilde n d) * F_{1024, k, r, 18}`, homogeneous of exact degree `d` in `n`
variables for every `n ≥ 1085440` and every `d ≥ n`. -/
noncomputable def hdTargetPoly (F : Type) [CommSemiring F] {n : ℕ} (hn : hdBlockSize ≤ n)
    (d : ℕ) : MvPolynomial (Fin n) F :=
  (MvPolynomial.X ⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩) ^ (d - hdDTilde n d) *
    hdCorePoly F hn d

/-- `hdTargetPoly F n d hn` is homogeneous of exact degree `d` for every `n ≥ hdBlockSize` and
`d ≥ n`. -/
theorem hdTargetPoly_isHomogeneous (F : Type) [CommSemiring F] {n d : ℕ}
    (hn : hdBlockSize ≤ n) (hd : n ≤ d) :
    (hdTargetPoly F hn d).IsHomogeneous d := by
  have hdt := (hdParams_bounds hn hd).2.2.1
  have hblk : ∀ i : Fin (hdK n), (hdBlockPoly F hn (hdR n d) i).IsHomogeneous
      (2 * hdAlpha * hdR n d + 1) := fun i => by
    unfold hdBlockPoly
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_
    have hL : (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXLVar hn i j a) : MvPolynomial (Fin n) F) ^
        hdR n d).IsHomogeneous (hdAlpha * hdR n d) := by
      have h := MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun j : Fin hdAlpha => (MvPolynomial.X (hdXLVar hn i j a) : MvPolynomial (Fin n) F) ^ hdR n d)
        (fun _ => hdR n d) (fun j _ => by simpa using (MvPolynomial.isHomogeneous_X F _).pow (hdR n d))
      simpa using h
    have hR : (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXRVar hn i j b) : MvPolynomial (Fin n) F) ^
        hdR n d).IsHomogeneous (hdAlpha * hdR n d) := by
      have h := MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun j : Fin hdAlpha => (MvPolynomial.X (hdXRVar hn i j b) : MvPolynomial (Fin n) F) ^ hdR n d)
        (fun _ => hdR n d) (fun j _ => by simpa using (MvPolynomial.isHomogeneous_X F _).pow (hdR n d))
      simpa using h
    have hmul := (MvPolynomial.isHomogeneous_X F (hdYVar hn i a b)).mul (hL.mul hR)
    have hdeg : 1 + (hdAlpha * hdR n d + hdAlpha * hdR n d) = 2 * hdAlpha * hdR n d + 1 := by ring
    rwa [hdeg] at hmul
  have hcore : (hdCorePoly F hn d).IsHomogeneous (hdDTilde n d) := by
    unfold hdCorePoly hdDTilde
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin (hdK n) => hdBlockPoly F hn (hdR n d) i)
      (fun _ => 2 * hdAlpha * hdR n d + 1) (fun i _ => hblk i)
    simpa using h
  have hpad : ((MvPolynomial.X ⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩ :
      MvPolynomial (Fin n) F) ^ (d - hdDTilde n d)).IsHomogeneous (d - hdDTilde n d) := by
    simpa using (MvPolynomial.isHomogeneous_X F _).pow (d - hdDTilde n d)
  have htot := hpad.mul hcore
  rwa [Nat.sub_add_cancel hdt] at htot

/-! ### Part 3A: Width-`1024`, `d`-Layer `LayeredABP` Construction for `hdTargetPoly` -/

private def rankOne00 {R : Type} [CommSemiring R] {w : ℕ} [NeZero w] (p : R) :
    Matrix (Fin w) (Fin w) R :=
  fun u v => if u = 0 ∧ v = 0 then p else 0

private def row0Mat {R : Type} [CommSemiring R] {w : ℕ} [NeZero w] (f : Fin w → R) :
    Matrix (Fin w) (Fin w) R :=
  fun u a => if u = 0 then f a else 0

private def col0Mat {R : Type} [CommSemiring R] {w : ℕ} [NeZero w] (g : Fin w → R) :
    Matrix (Fin w) (Fin w) R :=
  fun b v => if v = 0 then g b else 0

private theorem rankOne00_mul {R : Type} [CommSemiring R] {w : ℕ} [NeZero w] (p q : R) :
    rankOne00 (w := w) p * rankOne00 (w := w) q = rankOne00 (w := w) (p * q) := by
  ext u v
  simp only [Matrix.mul_apply, rankOne00]
  rw [Finset.sum_eq_single (0 : Fin w)]
  · by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv]
  · intro x _ hx; simp [hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem row0Mat_mul_diagonal {R : Type} [CommSemiring R] {w : ℕ} [NeZero w]
    (f h : Fin w → R) :
    row0Mat f * Matrix.diagonal h = row0Mat (fun a => f a * h a) := by
  ext u a
  simp only [Matrix.mul_apply, row0Mat, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hu : u = 0 <;> simp [hu]
  · intro x _ hx; simp [hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem diagonal_mul_col0Mat {R : Type} [CommSemiring R] {w : ℕ} [NeZero w]
    (h g : Fin w → R) :
    Matrix.diagonal h * col0Mat g = col0Mat (fun b => h b * g b) := by
  ext b v
  simp only [Matrix.mul_apply, col0Mat, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hv : v = 0 <;> simp [hv]
  · intro x _ hx; simp [Ne.symm hx]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem row0Mat_mul_mul_col0Mat {R : Type} [CommSemiring R] {w : ℕ} [NeZero w]
    (f g : Fin w → R) (Y : Matrix (Fin w) (Fin w) R) :
    row0Mat f * Y * col0Mat g = rankOne00 (∑ a : Fin w, ∑ b : Fin w, f a * Y a b * g b) := by
  ext u v
  simp only [Matrix.mul_apply, row0Mat, col0Mat, rankOne00]
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · simp only [hu, hv, ↓reduceIte, and_self]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

private theorem list_prod_replicate_diag {R : Type} [CommSemiring R] {w : ℕ}
    (h : Fin w → R) (m : ℕ) :
    (List.replicate m (Matrix.diagonal h)).prod = Matrix.diagonal (fun a => (h a) ^ m) := by
  induction m with
  | zero =>
      ext u v
      by_cases huv : u = v <;> simp [huv]
  | succ m ih =>
      rw [List.replicate_succ, List.prod_cons, ih]
      ext u v
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single u]
      · by_cases huv : u = v <;> simp [huv, pow_succ']
      · intro x _ hx; simp [Ne.symm hx]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem list_prod_block_left {R : Type} [CommSemiring R] {w α : ℕ} [NeZero w]
    (hα : 1 ≤ α) {r : ℕ} (hr : 1 ≤ r) (f : Fin α → Fin w → R) :
    ((row0Mat (f ⟨0, hα⟩) :: List.replicate (r - 1) (Matrix.diagonal (f ⟨0, hα⟩))) ++
      ((List.finRange (α - 1)).flatMap fun j =>
        List.replicate r (Matrix.diagonal (f ⟨j.val + 1, by omega⟩)))).prod =
      row0Mat (fun a => ∏ j : Fin α, (f j a) ^ r) := by
  rw [List.prod_append, List.prod_cons, list_prod_replicate_diag, row0Mat_mul_diagonal]
  have htail : (((List.finRange (α - 1)).flatMap fun j =>
      List.replicate r (Matrix.diagonal (f ⟨j.val + 1, by omega⟩)))).prod =
      Matrix.diagonal (fun a => ∏ j : Fin (α - 1), (f ⟨j.val + 1, by omega⟩ a) ^ r) := by
    have hgen : ∀ ls : List (Fin (α - 1)),
        (ls.flatMap fun j => List.replicate r (Matrix.diagonal (f ⟨j.val + 1, by omega⟩))).prod =
          Matrix.diagonal (fun a => (ls.map fun j => (f ⟨j.val + 1, by omega⟩ a) ^ r).prod) := by
      intro ls
      induction ls with
      | nil =>
          ext u v; by_cases huv : u = v <;> simp [huv]
      | cons j tl ih =>
          rw [List.flatMap_cons, List.prod_append, list_prod_replicate_diag, ih]
          ext u v
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, List.map_cons, List.prod_cons]
          rw [Finset.sum_eq_single u]
          · by_cases huv : u = v <;> simp [huv]
          · intro x _ hx; simp [Ne.symm hx]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact hgen (List.finRange (α - 1))
  rw [htail, row0Mat_mul_diagonal]
  congr 1; funext a
  have h0 : f ⟨0, hα⟩ a * (f ⟨0, hα⟩ a) ^ (r - 1) = (f ⟨0, hα⟩ a) ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [h0]
  have hsplit : (∏ j : Fin α, (f j a) ^ r) =
      (f ⟨0, hα⟩ a) ^ r * ∏ j : Fin (α - 1), (f ⟨j.val + 1, by omega⟩ a) ^ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
    rw [Fin.prod_univ_succ]
    rfl
  exact hsplit.symm

private theorem list_prod_block_right {R : Type} [CommSemiring R] {w α : ℕ} [NeZero w]
    (hα : 1 ≤ α) {r : ℕ} (hr : 1 ≤ r) (g : Fin α → Fin w → R) :
    (((List.finRange (α - 1)).flatMap fun j =>
        List.replicate r (Matrix.diagonal (g ⟨j.val, by omega⟩))) ++
      (List.replicate (r - 1) (Matrix.diagonal (g ⟨α - 1, by omega⟩)) ++
        [col0Mat (g ⟨α - 1, by omega⟩)])).prod =
      col0Mat (fun b => ∏ j : Fin α, (g j b) ^ r) := by
  rw [List.prod_append, List.prod_append, list_prod_replicate_diag, List.prod_singleton,
    diagonal_mul_col0Mat]
  have hhead : (((List.finRange (α - 1)).flatMap fun j =>
      List.replicate r (Matrix.diagonal (g ⟨j.val, by omega⟩)))).prod =
      Matrix.diagonal (fun b => ∏ j : Fin (α - 1), (g ⟨j.val, by omega⟩ b) ^ r) := by
    have hgen : ∀ ls : List (Fin (α - 1)),
        (ls.flatMap fun j => List.replicate r (Matrix.diagonal (g ⟨j.val, by omega⟩))).prod =
          Matrix.diagonal (fun b => (ls.map fun j => (g ⟨j.val, by omega⟩ b) ^ r).prod) := by
      intro ls
      induction ls with
      | nil =>
          ext u v; by_cases huv : u = v <;> simp [huv]
      | cons j tl ih =>
          rw [List.flatMap_cons, List.prod_append, list_prod_replicate_diag, ih]
          ext u v
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, List.map_cons, List.prod_cons]
          rw [Finset.sum_eq_single u]
          · by_cases huv : u = v <;> simp [huv]
          · intro x _ hx; simp [Ne.symm hx]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
    exact hgen (List.finRange (α - 1))
  rw [hhead, diagonal_mul_col0Mat]
  congr 1; funext b
  have hlast : (g ⟨α - 1, by omega⟩ b) ^ (r - 1) * g ⟨α - 1, by omega⟩ b =
      (g ⟨α - 1, by omega⟩ b) ^ r := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [hlast]
  have hsplit : (∏ j : Fin α, (g j b) ^ r) =
      (∏ j : Fin (α - 1), (g ⟨j.val, by omega⟩ b) ^ r) * (g ⟨α - 1, by omega⟩ b) ^ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
    rw [Fin.prod_univ_castSucc]
    rfl
  exact hsplit.symm

/-- **Polynomial-Size `LayeredABP` Witness for `hdTargetPoly` (`hdTargetPoly_layeredABP`):**
Over **every commutative ring `F`**, for every `n ≥ 1085440` and every `d ≥ n`, `hdTargetPoly F hn d`
is computed by an explicit width-`1024`, `d`-layer `LayeredABP F n 1024 d` of exact edge size
`1048576 * d`. -/
theorem hdTargetPoly_layeredABP (F : Type) [CommSemiring F] {n d : ℕ}
    (hn : hdBlockSize ≤ n) (hd : n ≤ d) :
    ∃ A : LayeredABP F n hdW d,
      A.eval ⟨0, by unfold hdW; omega⟩ ⟨0, by unfold hdW; omega⟩ = hdTargetPoly F hn d ∧
      A.size = d * (hdW * hdW) := by
  have : NeZero hdW := ⟨by unfold hdW; omega⟩
  have hpb := hdParams_bounds hn hd
  set k := hdK n
  set r := hdR n d
  have hk1 : 1 ≤ k := hpb.1
  have hr1 : 1 ≤ r := by omega
  have hα1 : 1 ≤ hdAlpha := by unfold hdAlpha; omega
  have hdt : hdDTilde n d ≤ d := hpb.2.2.1
  -- Construct the exact list of `d` width-`hdW` linear-entry matrices
  let blockMats : Fin k → List (Matrix (Fin hdW) (Fin hdW) (MvPolynomial (Fin n) F)) := fun i =>
    let fL : Fin hdAlpha → Fin hdW → MvPolynomial (Fin n) F := fun j a =>
      MvPolynomial.X (hdXLVar hn i j a)
    let fR : Fin hdAlpha → Fin hdW → MvPolynomial (Fin n) F := fun j b =>
      MvPolynomial.X (hdXRVar hn i j b)
    let Ymat : Matrix (Fin hdW) (Fin hdW) (MvPolynomial (Fin n) F) :=
      Matrix.of fun a b => MvPolynomial.X (hdYVar hn i a b)
    ((row0Mat (fL ⟨0, hα1⟩) :: List.replicate (r - 1) (Matrix.diagonal (fL ⟨0, hα1⟩))) ++
      ((List.finRange (hdAlpha - 1)).flatMap fun j =>
        List.replicate r (Matrix.diagonal (fL ⟨j.val + 1, by omega⟩)))) ++
    [Ymat] ++
    (((List.finRange (hdAlpha - 1)).flatMap fun j =>
        List.replicate r (Matrix.diagonal (fR ⟨j.val, by omega⟩))) ++
      (List.replicate (r - 1) (Matrix.diagonal (fR ⟨hdAlpha - 1, by omega⟩)) ++
        [col0Mat (fR ⟨hdAlpha - 1, by omega⟩)]))
  let x0 : MvPolynomial (Fin n) F :=
    MvPolynomial.X ⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩
  let allMats : List (Matrix (Fin hdW) (Fin hdW) (MvPolynomial (Fin n) F)) :=
    List.replicate (d - hdDTilde n d) (rankOne00 x0) ++ (List.finRange k).flatMap blockMats
  have hblk_len : ∀ i : Fin k, (blockMats i).length = 2 * hdAlpha * r + 1 := fun i => by
    dsimp only [blockMats]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_flatMap,
      List.length_nil]
    have hmap : ∀ m : ℕ, ((List.finRange m).map fun _ => r).sum = m * r := fun m => by
      have hrep : ((List.finRange m).map fun _ => r) = List.replicate m r :=
        List.ext_getElem (by simp) fun j _ _ => by simp
      rw [hrep, List.sum_replicate, smul_eq_mul]
    rw [hmap (hdAlpha - 1)]
    have h1 : (hdAlpha - 1) * r + r = hdAlpha * r := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hα1]
    have h2 : 2 * hdAlpha * r = hdAlpha * r + hdAlpha * r := by ring
    omega
  have hall_len : allMats.length = d := by
    dsimp only [allMats]
    rw [List.length_append, List.length_replicate, List.length_flatMap]
    have hmap : ((List.finRange k).map fun i => (blockMats i).length) =
        List.replicate k (2 * hdAlpha * r + 1) :=
      List.ext_getElem (by simp) fun j hj₁ _ => by simp [hblk_len]
    rw [hmap, List.sum_replicate, smul_eq_mul]
    change d - hdDTilde n d + hdDTilde n d = d
    exact Nat.sub_add_cancel hdt
  have hX_deg : ∀ v : Fin n, (MvPolynomial.X v : MvPolynomial (Fin n) F).totalDegree ≤ 1 := fun v => by
    rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hall_lin : ∀ M ∈ allMats, ∀ u v : Fin hdW, (M u v).totalDegree ≤ 1 := by
    intro M hM u v
    dsimp only [allMats] at hM
    rcases List.mem_append.mp hM with hpad | hblk
    · rw [List.mem_replicate.mp hpad |>.2]
      dsimp only [rankOne00]
      split_ifs
      · exact hX_deg _
      · simp
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hblk
      dsimp only [blockMats] at hi
      rcases List.mem_append.mp hi with hLY | hR
      · rcases List.mem_append.mp hLY with hL | hY
        · rcases List.mem_append.mp hL with hL0 | hL1
          · rcases List.mem_cons.mp hL0 with rfl | hrep
            · dsimp only [row0Mat]; split_ifs; exact hX_deg _; simp
            · rw [(List.mem_replicate.mp hrep).2]
              dsimp only [Matrix.diagonal_apply]; split_ifs; exact hX_deg _; simp
          · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hL1
            rw [(List.mem_replicate.mp hj).2]
            dsimp only [Matrix.diagonal_apply]; split_ifs; exact hX_deg _; simp
        · rw [List.mem_singleton.mp hY]; exact hX_deg _
      · rcases List.mem_append.mp hR with hR0 | hR1
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hR0
          rw [(List.mem_replicate.mp hj).2]
          dsimp only [Matrix.diagonal_apply]; split_ifs; exact hX_deg _; simp
        · rcases List.mem_append.mp hR1 with hrep | hcol
          · rw [(List.mem_replicate.mp hrep).2]
            dsimp only [Matrix.diagonal_apply]; split_ifs; exact hX_deg _; simp
          · rw [List.mem_singleton.mp hcol]
            dsimp only [col0Mat]; split_ifs; exact hX_deg _; simp
  let A : LayeredABP F n hdW d :=
    { edge := fun p => allMats[p.val]'(hall_len.symm ▸ p.isLt)
      linear := fun p u v => hall_lin _ (List.getElem_mem _) u v }
  refine ⟨A, ?_, rfl⟩
  have hofFn : List.ofFn A.edge = allMats :=
    List.ext_getElem (by simp [hall_len]) fun j hj₁ _ => by simp [A]
  have hblk_prod : ∀ i : Fin k, (blockMats i).prod = rankOne00 (hdBlockPoly F hn r i) := fun i => by
    dsimp only [blockMats]
    rw [List.prod_append, List.prod_append, List.prod_singleton,
      list_prod_block_left (f := fun j a => MvPolynomial.X (hdXLVar hn i j a)) hα1 hr1,
      list_prod_block_right (g := fun j b => MvPolynomial.X (hdXRVar hn i j b)) hα1 hr1,
      row0Mat_mul_mul_col0Mat]
    refine congrArg rankOne00 ?_
    unfold hdBlockPoly
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXLVar hn i j a) : MvPolynomial (Fin n) F) ^ r) *
        MvPolynomial.X (hdYVar hn i a b) *
        (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXRVar hn i j b) : MvPolynomial (Fin n) F) ^ r) = _
    ring
  have hcore_prod : ((List.finRange k).flatMap blockMats).prod = rankOne00 (hdCorePoly F hn d) := by
    have hgen : ∀ (i : Fin k) (tl : List (Fin k)),
        ((i :: tl).flatMap blockMats).prod =
          rankOne00 (((i :: tl).map fun j => hdBlockPoly F hn r j).prod) := by
      intro i tl
      induction tl generalizing i with
      | nil =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hblk_prod,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      | cons j tl' ih =>
          rw [List.flatMap_cons, List.prod_append, hblk_prod i, ih j, rankOne00_mul]
          simp only [List.map_cons, List.prod_cons]
    have hne : List.finRange k ≠ [] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_finRange, List.length_nil] at hlen
      omega
    obtain ⟨i₀, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    rw [hcons, hgen i₀ tl, ← hcons, ← Fin.prod_univ_def]
    rfl
  have hpad_mul : ∀ (m : ℕ) (P : MvPolynomial (Fin n) F),
      (List.replicate m (rankOne00 (w := hdW) x0)).prod * rankOne00 P =
        rankOne00 (x0 ^ m * P) := by
    intro m P
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.replicate_succ, List.prod_cons, mul_assoc, ih, rankOne00_mul, pow_succ', mul_assoc]
  unfold LayeredABP.eval
  rw [hofFn]
  dsimp only [allMats]
  rw [List.prod_append, hcore_prod, hpad_mul]
  simp [rankOne00, hdTargetPoly, x0]

/-! ### Part 3B: Open-Ball `Claim 25` Greedy Code and Closed-Ball Overshoot Counterexample -/

/-- Repaired open Hamming ball radius `R = ⌈k / 5⌉ - 1 = (k + 4) / 5 - 1`, guaranteeing
`5 * R < k ≤ 5 * (R + 1)` for every `k ≥ 1`. -/
def openBallRadius (k : ℕ) : ℕ := (k + 4) / 5 - 1

/-- Explicit counterexample showing the closed Hamming ball of radius `⌈(1 / 5) * k⌉` overshoots
the total space `w^(2k)` by `> 255×` at `k = 1` (`w = 1024`), whereas the repaired open-ball
radius `openBallRadius 1 = 0` keeps `M * |B| = 2^17 < 1024^2`. -/
theorem claim25_closed_ball_overshoot_counterexample :
    Nat.ceil ((1 / 5 : ℚ) * 1) = 1 ∧
    2 ^ 17 * (1 + 2 * (hdW - 1)) > hdW ^ 2 ∧
    openBallRadius 1 = 0 ∧
    2 ^ 17 * 1 < hdW ^ 2 := by
  have hceil : Nat.ceil ((1 / 5 : ℚ) * 1) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  refine ⟨hceil, by unfold hdW; norm_num, by unfold openBallRadius; norm_num, by unfold hdW; norm_num⟩

/-- Hamming distance between two tuples `u, v : Fin m → Fin w`. -/
def hammingDist {m w : ℕ} (u v : Fin m → Fin w) : ℕ :=
  (Finset.univ.filter fun p : Fin m => u p ≠ v p).card

private theorem hammingDist_symm {m w : ℕ} (u v : Fin m → Fin w) :
    hammingDist u v = hammingDist v u := by
  unfold hammingDist; congr 1; ext p; simp [ne_comm]

/-- Cardinality of the closed Hamming ball of radius `R` around `u : Fin m → Fin w` is bounded by
`w ^ R * (univ.powerset.filter (card ≤ R)).card`. -/
private theorem card_hammingBall_le {m w : ℕ} (hw : 1 ≤ w) (u : Fin m → Fin w) (R : ℕ) :
    (Finset.univ.filter fun v : Fin m → Fin w => hammingDist u v ≤ R).card ≤
      w ^ R * ((Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card ≤ R).card := by
  classical
  let patch : Finset (Fin m) → Finset (Fin m → Fin w) := fun S =>
    Finset.univ.filter fun v : Fin m → Fin w => ∀ p : Fin m, p ∉ S → v p = u p
  have hsub : (Finset.univ.filter fun v : Fin m → Fin w => hammingDist u v ≤ R) ⊆
      ((Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card ≤ R).biUnion patch := by
    intro v hv
    have hd : hammingDist u v ≤ R := (Finset.mem_filter.mp hv).2
    let S := Finset.univ.filter fun p : Fin m => u p ≠ v p
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hd⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun p hp => ?_⟩
    by_contra hne
    exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Ne.symm hne⟩)
  have hpatch_card : ∀ S : Finset (Fin m), (patch S).card ≤ w ^ S.card := fun S => by
    let restrict : (Fin m → Fin w) → (S → Fin w) := fun v p => v p.1
    have hinj : Set.InjOn restrict (patch S : Set (Fin m → Fin w)) := by
      intro v₁ h1 v₂ h2 heq
      have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      funext p
      by_cases hpS : p ∈ S
      · exact congrFun heq ⟨p, hpS⟩
      · exact (hp1 p hpS).trans (hp2 p hpS).symm
    calc (patch S).card
        = ((patch S).image restrict).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (S → Fin w)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = w ^ S.card := by simp [Fintype.card_pi]
  calc (Finset.univ.filter fun v : Fin m → Fin w => hammingDist u v ≤ R).card
      ≤ (((Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card ≤ R).biUnion patch).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card ≤ R, (patch S).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card ≤ R, w ^ S.card :=
        Finset.sum_le_sum fun S _ => hpatch_card S
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card ≤ R, w ^ R :=
        Finset.sum_le_sum fun S hS => Nat.pow_le_pow_right hw (Finset.mem_filter.mp hS).2
    _ = w ^ R * ((Finset.univ : Finset (Fin m)).powerset.filter fun S => S.card ≤ R).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Repaired **KST '16 Claim 25 (`kst16_claim25_open_ball_code`):**
For every `k ≥ 1`, there exists a family `C : Fin (2 ^ (17 * k)) → (Fin (2 * k) → Fin 1024)` of
`2 ^ (17 * k)` tuples whose pairwise Hamming distance is strictly greater than `openBallRadius k`
(hence `≥ openBallRadius k + 1`, so `5 * hammingDist (C a) (C b) ≥ k` for all `a ≠ b`). -/
theorem kst16_claim25_open_ball_code {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : Fin (2 ^ (17 * k)) → (Fin (2 * k) → Fin hdW),
      ∀ a b : Fin (2 ^ (17 * k)), a ≠ b → openBallRadius k + 1 ≤ hammingDist (C a) (C b) := by
  classical
  set R := openBallRadius k
  have h5R : 5 * R < k := by dsimp only [R, openBallRadius]; omega
  -- Prove each open-radius ball has cardinality `< 2 ^ (3 * k)` via `a = 1 / 9` Markov
  have hball_lt : ∀ u : Fin (2 * k) → Fin hdW,
      (Finset.univ.filter fun v : Fin (2 * k) → Fin hdW => hammingDist u v ≤ R).card < 2 ^ (3 * k) := by
    intro u
    have hpow_mk := card_powerset_le_le (U := (Finset.univ : Finset (Fin (2 * k)))) R
      (a := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
    rw [Finset.card_univ, Fintype.card_fin] at hpow_mk
    have hcnt_lt : (((Finset.univ : Finset (Fin (2 * k))).powerset.filter fun S => S.card ≤ R).card : ℝ) <
        (2 : ℝ) ^ k := by
      have hcnt_le : (((Finset.univ : Finset (Fin (2 * k))).powerset.filter fun S => S.card ≤ R).card : ℝ) ≤
          (9 : ℝ) ^ R * (10 / 9 : ℝ) ^ (2 * k) := by
        have h9pos : (0 : ℝ) < (1 / 9 : ℝ) ^ R := by positivity
        have h1 : (1 + (1 / 9 : ℝ)) ^ (2 * k) = (10 / 9 : ℝ) ^ (2 * k) := by norm_num
        rw [h1] at hpow_mk
        have hmul := mul_le_mul_of_nonneg_left hpow_mk (show (0 : ℝ) ≤ (9 : ℝ) ^ R by positivity)
        have hlhs : (9 : ℝ) ^ R *
            ((((Finset.univ : Finset (Fin (2 * k))).powerset.filter fun S => S.card ≤ R).card : ℝ) *
              (1 / 9 : ℝ) ^ R) =
            (((Finset.univ : Finset (Fin (2 * k))).powerset.filter fun S => S.card ≤ R).card : ℝ) := by
          rw [mul_left_comm, ← mul_pow]; norm_num
        linarith
      have hpow5_lt : ((9 : ℝ) ^ R * (10 / 9 : ℝ) ^ (2 * k)) ^ 5 < ((2 : ℝ) ^ k) ^ 5 := by
        have h1 : ((9 : ℝ) ^ R * (10 / 9 : ℝ) ^ (2 * k)) ^ 5 =
            (9 : ℝ) ^ (5 * R) * (10 / 9 : ℝ) ^ (10 * k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show R * 5 = 5 * R by ring, show 2 * k * 5 = 10 * k by ring]
        have h2 : (9 : ℝ) ^ (5 * R) ≤ (9 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) h5R.le
        have h3 : (9 : ℝ) ^ k * (10 / 9 : ℝ) ^ (10 * k) = ((10 : ℝ) ^ 10 / 9 ^ 9) ^ k := by
          rw [show 10 * k = 10 * k from rfl, pow_mul, ← mul_pow]
          congr 1; norm_num
        have h4 : ((10 : ℝ) ^ 10 / 9 ^ 9) ^ k < (32 : ℝ) ^ k :=
          pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
        have h5 : (32 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 5 := by
          rw [← pow_mul, show k * 5 = 5 * k by ring, pow_mul]; norm_num
        calc ((9 : ℝ) ^ R * (10 / 9 : ℝ) ^ (2 * k)) ^ 5
            = (9 : ℝ) ^ (5 * R) * (10 / 9 : ℝ) ^ (10 * k) := h1
          _ ≤ (9 : ℝ) ^ k * (10 / 9 : ℝ) ^ (10 * k) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ((10 : ℝ) ^ 10 / 9 ^ 9) ^ k := h3
          _ < (32 : ℝ) ^ k := h4
          _ = ((2 : ℝ) ^ k) ^ 5 := h5
      have hlt_base : (9 : ℝ) ^ R * (10 / 9 : ℝ) ^ (2 * k) < (2 : ℝ) ^ k := by
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ (by positivity) hge 5
        linarith
      exact hcnt_le.trans_lt hlt_base
    have hcnt_nat : ((Finset.univ : Finset (Fin (2 * k))).powerset.filter fun S => S.card ≤ R).card < 2 ^ k := by
      exact_mod_cast hcnt_lt
    have hball := card_hammingBall_le (by unfold hdW; omega) u R
    have hwR : hdW ^ R ≤ 2 ^ (2 * k) := by
      have h1 : hdW ^ R = 2 ^ (10 * R) := by
        rw [show hdW = 2 ^ 10 by unfold hdW; norm_num, ← pow_mul]
      rw [h1]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (Finset.univ.filter fun v : Fin (2 * k) → Fin hdW => hammingDist u v ≤ R).card
        ≤ hdW ^ R * ((Finset.univ : Finset (Fin (2 * k))).powerset.filter fun S => S.card ≤ R).card := hball
      _ < hdW ^ R * 2 ^ k := Nat.mul_lt_mul_of_pos_left hcnt_nat (Nat.pos_of_ne_zero (by unfold hdW; positivity))
      _ ≤ 2 ^ (2 * k) * 2 ^ k := Nat.mul_le_mul_right _ hwR
      _ = 2 ^ (3 * k) := by rw [← pow_add, show 2 * k + k = 3 * k by ring]
  -- Greedy induction up to `M = 2 ^ (17 * k)`
  have hgreedy : ∀ m : ℕ, m ≤ 2 ^ (17 * k) →
      ∃ L : List (Fin (2 * k) → Fin hdW),
        L.length = m ∧
        ∀ i j : Fin L.length, i ≠ j → R + 1 ≤ hammingDist L[i.val] L[j.val] := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl, fun i => Fin.elim0 i⟩
    | succ m ih =>
        intro hm
        obtain ⟨L, hlen, hdist⟩ := ih (by omega)
        let covered := L.toFinset.biUnion fun u =>
          Finset.univ.filter fun v : Fin (2 * k) → Fin hdW => hammingDist u v ≤ R
        have hcov_lt : covered.card < (Finset.univ : Finset (Fin (2 * k) → Fin hdW)).card := by
          have h1 : covered.card ≤ ∑ u ∈ L.toFinset,
              (Finset.univ.filter fun v : Fin (2 * k) → Fin hdW => hammingDist u v ≤ R).card :=
            Finset.card_biUnion_le
          have h2 : ∑ u ∈ L.toFinset,
              (Finset.univ.filter fun v : Fin (2 * k) → Fin hdW => hammingDist u v ≤ R).card ≤
              L.toFinset.card * 2 ^ (3 * k) := by
            calc _ ≤ ∑ _u ∈ L.toFinset, 2 ^ (3 * k) := Finset.sum_le_sum fun u _ => (hball_lt u).le
              _ = L.toFinset.card * 2 ^ (3 * k) := by rw [Finset.sum_const, smul_eq_mul]
          have hLcard : L.toFinset.card < 2 ^ (17 * k) := by
            have := List.toFinset_card_le L; omega
          have huniv : (Finset.univ : Finset (Fin (2 * k) → Fin hdW)).card = 2 ^ (20 * k) := by
            rw [Finset.card_univ, Fintype.card_pi]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [show hdW = 2 ^ 10 by unfold hdW; norm_num, ← pow_mul, show 10 * (2 * k) = 20 * k by ring]
          calc covered.card
              ≤ L.toFinset.card * 2 ^ (3 * k) := h1.trans h2
            _ < 2 ^ (17 * k) * 2 ^ (3 * k) := Nat.mul_lt_mul_of_pos_right hLcard (by positivity)
            _ = 2 ^ (20 * k) := by rw [← pow_add, show 17 * k + 3 * k = 20 * k by ring]
            _ = (Finset.univ : Finset (Fin (2 * k) → Fin hdW)).card := huniv.symm
        obtain ⟨v, _, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_lt
        refine ⟨v :: L, by simp [hlen], fun i j hij => ?_⟩
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j' =>
                by_contra hlt
                push Not at hlt
                apply hv_not
                refine Finset.mem_biUnion.mpr ⟨L[j'.val], List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
                rw [hammingDist_symm]
                simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
                  List.getElem_cons_succ] at hlt
                omega
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                by_contra hlt
                push Not at hlt
                apply hv_not
                refine Finset.mem_biUnion.mpr ⟨L[i'.val], List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
                simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
                  List.getElem_cons_succ] at hlt
                omega
            | succ j' =>
                exact hdist i' j' (fun h => hij (congrArg Fin.succ h))
  obtain ⟨L, hlen, hdist⟩ := hgreedy (2 ^ (17 * k)) (le_refl _)
  refine ⟨fun i => L[i.val]'(hlen.symm ▸ i.isLt), fun a b hab => ?_⟩
  let i : Fin L.length := ⟨a.val, hlen.symm ▸ a.isLt⟩
  let j : Fin L.length := ⟨b.val, hlen.symm ▸ b.isLt⟩
  have hij : i ≠ j := fun h => hab (Fin.ext (congrArg (Fin.val (n := L.length)) h))
  exact hdist i j hij

/-! ### Part 3C: General-Exponent Cone Intersection, `Lemma 23`, `Cor. 24`, and `Theorem 3` -/

/-- General-exponent shifted-cone intersection bound (extending `Proposition 19` from multilinear
`subsetMono` to arbitrary monomials `m₁, m₂ : Fin N →₀ ℕ`): if `d ≤ (m₂ - m₁).degree` and `d ≤ ℓ`,
then `((monosLE S ℓ).image (· + m₁) ∩ (monosLE S ℓ).image (· + m₂)).card ≤ C(S.card + ℓ - d, S.card)`. -/
theorem kst16_prop19_general_cone_intersection {N : ℕ} (S : Finset (Fin N)) (m₁ m₂ : Fin N →₀ ℕ)
    (ℓ d : ℕ) (hd : d ≤ (m₂ - m₁).degree) (hdℓ : d ≤ ℓ) :
    (((monosLE S ℓ).image (fun μ => μ + m₁)) ∩
      ((monosLE S ℓ).image (fun μ => μ + m₂))).card ≤
      Nat.choose (S.card + (ℓ - d)) S.card := by
  classical
  let A₁ := (monosLE S ℓ).image (fun μ => μ + m₁)
  let A₂ := (monosLE S ℓ).image (fun μ => μ + m₂)
  have hsub : A₁ ∩ A₂ ⊆
      (monosLE S (ℓ - d)).image (fun μ₀ => μ₀ + (m₂ - m₁) + m₁) := by
    intro ν hν
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hν
    obtain ⟨⟨μ₁, hμ₁, rfl⟩, ⟨μ₂, _, heq⟩⟩ := hν
    have hle : m₂ - m₁ ≤ μ₁ := fun v => by
      have hfv := DFunLike.congr_fun heq v
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hfv ⊢
      omega
    have hsplit : μ₁ = (μ₁ - (m₂ - m₁)) + (m₂ - m₁) := (tsub_add_cancel_of_le hle).symm
    have hdeg1 : μ₁.degree ≤ ℓ := (mem_monosLE.mp hμ₁).2
    have hdeg0 : (μ₁ - (m₂ - m₁)).degree ≤ ℓ - d := by
      have hadd : μ₁.degree = (μ₁ - (m₂ - m₁)).degree + (m₂ - m₁).degree := by
        conv_lhs => rw [hsplit, map_add]
      omega
    have hsupp0 : (μ₁ - (m₂ - m₁)).support ⊆ S := fun v hv => by
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hv
      exact (mem_monosLE.mp hμ₁).1 (Finsupp.mem_support_iff.mpr (by omega))
    exact Finset.mem_image.mpr ⟨μ₁ - (m₂ - m₁), mem_monosLE.mpr ⟨hsupp0, hdeg0⟩, by rw [← hsplit]⟩
  calc (A₁ ∩ A₂).card
      ≤ ((monosLE S (ℓ - d)).image (fun μ₀ => μ₀ + (m₂ - m₁) + m₁)).card := Finset.card_le_card hsub
    _ ≤ (monosLE S (ℓ - d)).card := Finset.card_image_le
    _ = Nat.choose (S.card + (ℓ - d)) S.card := by rw [card_monosLE, Nat.choose_symm_add]

/-- Pure-`x` exponent vector `hdCodeMono hn r c : Fin n →₀ ℕ` associated with codeword
`c : Fin (2 * hdK n) → Fin hdW`. -/
noncomputable def hdCodeMono {n : ℕ} (hn : hdBlockSize ≤ n) (r : ℕ)
    (c : Fin (2 * hdK n) → Fin hdW) : Fin n →₀ ℕ :=
  ∑ i : Fin (hdK n),
    ((∑ j : Fin hdAlpha, Finsupp.single (hdXLVar hn i j (c ⟨2 * i.val, by omega⟩)) r) +
      (∑ j : Fin hdAlpha, Finsupp.single (hdXRVar hn i j (c ⟨2 * i.val + 1, by omega⟩)) r))

/-- Exact `y`-derivative identity for `hdCorePoly`: differentiating along the `k` variables
`y^{(i)}_{a_i, b_i}` yields the exact pure-`x` monomial `MvPolynomial.monomial (hdCodeMono hn r c) 1`. -/
private theorem hdCorePoly_ldv_y {F : Type} [Field F] {n d : ℕ} (hn : hdBlockSize ≤ n)
    (c : Fin (2 * hdK n) → Fin hdW) :
    let k := hdK n
    let r := hdR n d
    let wY : Fin k → {v : Fin n // hdIsY n v} := fun i =>
      ⟨hdYVar hn i (c ⟨2 * i.val, by omega⟩) (c ⟨2 * i.val + 1, by omega⟩),
        hdYVar_isY_true hn i _ _⟩
    sigmaY F (hdIsY n) (ldv F (List.ofFn fun i => (wY i).1) (hdCorePoly F hn d)) =
      MvPolynomial.monomial (hdCodeMono hn r c) (1 : F) := by
  classical
  let k := hdK n
  let r := hdR n d
  let a : Fin k → Fin hdW := fun i => c ⟨2 * i.val, by omega⟩
  let b : Fin k → Fin hdW := fun i => c ⟨2 * i.val + 1, by omega⟩
  let wY : Fin k → {v : Fin n // hdIsY n v} := fun i =>
    ⟨hdYVar hn i (a i) (b i), hdYVar_isY_true hn i (a i) (b i)⟩
  let blockX : Fin k → MvPolynomial (Fin n) F := fun i =>
    (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXLVar hn i j (a i)) : MvPolynomial (Fin n) F) ^ r) *
      (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXRVar hn i j (b i)) : MvPolynomial (Fin n) F) ^ r)
  have hsum0 : ∀ {ι : Type} (v : Fin n) (s : Finset ι) (f : ι → MvPolynomial (Fin n) F),
      (∀ j ∈ s, (f j).degreeOf v = 0) → (∑ j ∈ s, f j).degreeOf v = 0 := by
    intro ι v s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
        rw [Finset.sum_insert hx]
        have hle := MvPolynomial.degreeOf_add_le v (f x) (∑ j ∈ t, f j)
        have h1 := hf x (Finset.mem_insert_self x t)
        have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
        omega
  have hprod0 : ∀ {ι : Type} (v : Fin n) (s : Finset ι) (f : ι → MvPolynomial (Fin n) F),
      (∀ j ∈ s, (f j).degreeOf v = 0) → (∏ j ∈ s, f j).degreeOf v = 0 := by
    intro ι v s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
        rw [Finset.prod_insert hx]
        have hle := MvPolynomial.degreeOf_mul_le v (f x) (∏ j ∈ t, f j)
        have h1 := hf x (Finset.mem_insert_self x t)
        have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
        omega
  have hpow0 : ∀ (v : Fin n) (p : MvPolynomial (Fin n) F), p.degreeOf v = 0 →
      (p ^ r).degreeOf v = 0 := by
    intro v p hp
    induction r with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]; have hle := MvPolynomial.degreeOf_mul_le v (p ^ m) p; omega
  have hX0 : ∀ (v w : Fin n), w ≠ v →
      (MvPolynomial.X w : MvPolynomial (Fin n) F).degreeOf v = 0 := fun v w hw => by
    rw [MvPolynomial.degreeOf_X]; simp [hw.symm]
  have hxProd0 : ∀ (i₁ i₂ : Fin k) (u v : Fin hdW),
      ((∏ j : Fin hdAlpha, (MvPolynomial.X (hdXLVar hn i₂ j u) : MvPolynomial (Fin n) F) ^ r) *
        (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXRVar hn i₂ j v) : MvPolynomial (Fin n) F) ^ r)).degreeOf
        (wY i₁).1 = 0 := by
    intro i₁ i₂ u v
    have hL0 := hprod0 (wY i₁).1 (Finset.univ : Finset (Fin hdAlpha))
      (fun j => (MvPolynomial.X (hdXLVar hn i₂ j u) : MvPolynomial (Fin n) F) ^ r)
      fun j _ => hpow0 _ _ (hX0 _ _ fun h => hdXLVar_isY_false hn i₂ j u (h ▸ (wY i₁).2))
    have hR0 := hprod0 (wY i₁).1 (Finset.univ : Finset (Fin hdAlpha))
      (fun j => (MvPolynomial.X (hdXRVar hn i₂ j v) : MvPolynomial (Fin n) F) ^ r)
      fun j _ => hpow0 _ _ (hX0 _ _ fun h => hdXRVar_isY_false hn i₂ j v (h ▸ (wY i₁).2))
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le (wY i₁).1 _ _).trans (by omega))
  have hdeg_other : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
      (hdBlockPoly F hn r i₂).degreeOf (wY i₁).1 = 0 := by
    intro i₁ i₂ hne
    unfold hdBlockPoly
    refine hsum0 _ _ _ fun u _ => hsum0 _ _ _ fun v _ => ?_
    have hy_ne : hdYVar hn i₂ u v ≠ (wY i₁).1 := fun h => hne (hdYVar_inj hn h).1.symm
    have h1 := MvPolynomial.degreeOf_mul_le (wY i₁).1
      (MvPolynomial.X (hdYVar hn i₂ u v) : MvPolynomial (Fin n) F)
      ((∏ j : Fin hdAlpha, (MvPolynomial.X (hdXLVar hn i₂ j u) : MvPolynomial (Fin n) F) ^ r) *
        (∏ j : Fin hdAlpha, (MvPolynomial.X (hdXRVar hn i₂ j v) : MvPolynomial (Fin n) F) ^ r))
    have h2 := hxProd0 i₁ i₂ u v
    have h3 := hX0 _ _ hy_ne
    omega
  have hdeg_blockX : ∀ i₁ i₂ : Fin k, (blockX i₂).degreeOf (wY i₁).1 = 0 :=
    fun i₁ i₂ => hxProd0 i₁ i₂ (a i₂) (b i₂)
  have hpderiv_self : ∀ i : Fin k, MvPolynomial.pderiv (wY i).1 (hdBlockPoly F hn r i) = blockX i := by
    intro i
    unfold hdBlockPoly
    rw [map_sum]
    rw [Finset.sum_eq_single (a i)]
    · rw [map_sum, Finset.sum_eq_single (b i)]
      · rw [Derivation.leibniz, MvPolynomial.pderiv_X_self,
          pderiv_eq_zero_of_degreeOf_eq_zero F (wY i).1 (hdeg_blockX i i),
          smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
      · intro v _ hv
        have hne : hdYVar hn i (a i) v ≠ (wY i).1 := fun h => hv (hdYVar_inj hn h).2.2
        rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne,
          pderiv_eq_zero_of_degreeOf_eq_zero F (wY i).1 (hxProd0 i i (a i) v),
          smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro u _ hu
      rw [map_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : hdYVar hn i u v ≠ (wY i).1 := fun h => hu (hdYVar_inj hn h).2.1
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne,
        pderiv_eq_zero_of_degreeOf_eq_zero F (wY i).1 (hxProd0 i i u v),
        smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Factor-by-factor `ldv` over `List.finRange k`
  have hldv_list : ∀ ls : List (Fin k), ls.Nodup →
      ldv F (ls.map fun i => (wY i).1) (ls.map fun i => hdBlockPoly F hn r i).prod =
        (ls.map blockX).prod := by
    intro ls
    induction ls with
    | nil => intro _; simp [ldv]
    | cons i tl ih =>
        intro hnd
        obtain ⟨hi_not, htl_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.prod_cons, ldv_cons]
        have htl_free : ∀ v ∈ tl.map fun j => (wY j).1, (hdBlockPoly F hn r i).degreeOf v = 0 := by
          intro v hv
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
          have hne : j ≠ i := fun h => hi_not (h ▸ hj)
          exact hdeg_other j i hne
        rw [ldv_mul_of_forall_degreeOf_eq_zero F _ htl_free, ih htl_nd]
        have hprod_free : ((tl.map blockX).prod).degreeOf (wY i).1 = 0 := by
          clear ih htl_free hnd htl_nd hi_not
          induction tl with
          | nil => simp
          | cons j tl' ih' =>
              simp only [List.map_cons, List.prod_cons]
              have hle := MvPolynomial.degreeOf_mul_le (wY i).1 (blockX j) (tl'.map blockX).prod
              have h1 := hdeg_blockX i j
              omega
        rw [Derivation.leibniz, hpderiv_self i,
          pderiv_eq_zero_of_degreeOf_eq_zero F (wY i).1 hprod_free,
          smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_comm]
  have hofFn_eq : (List.ofFn fun i : Fin k => (wY i).1) = (List.finRange k).map fun i => (wY i).1 := by
    rw [List.ofFn_eq_map]
  have hcore_eq : hdCorePoly F hn d = ((List.finRange k).map fun i => hdBlockPoly F hn r i).prod := by
    unfold hdCorePoly; rw [← Fin.prod_univ_def]
  have hprod_mono : (∏ i : Fin k, blockX i) = MvPolynomial.monomial (hdCodeMono hn r c) (1 : F) := by
    have hpowX : ∀ (v : Fin n), (MvPolynomial.X v : MvPolynomial (Fin n) F) ^ r =
        MvPolynomial.monomial (Finsupp.single v r) (1 : F) := fun v => by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hfinset_prod_mono : ∀ {ι : Type} (s : Finset ι) (e : ι → (Fin n →₀ ℕ)),
        (∏ j ∈ s, (MvPolynomial.monomial (e j) (1 : F))) =
          MvPolynomial.monomial (∑ j ∈ s, e j) (1 : F) := by
      intro ι s e
      induction s using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
          rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, MvPolynomial.monomial_mul_monomial, mul_one]
    have hblk_eq : ∀ i : Fin k, blockX i =
        MvPolynomial.monomial
          ((∑ j : Fin hdAlpha, Finsupp.single (hdXLVar hn i j (a i)) r) +
            (∑ j : Fin hdAlpha, Finsupp.single (hdXRVar hn i j (b i)) r)) (1 : F) := fun i => by
      dsimp only [blockX]
      simp_rw [hpowX]
      rw [hfinset_prod_mono, hfinset_prod_mono, MvPolynomial.monomial_mul_monomial, mul_one]
    simp_rw [hblk_eq]
    rw [hfinset_prod_mono]
    rfl
  dsimp only
  rw [hofFn_eq, hcore_eq, hldv_list (List.finRange k) (List.nodup_finRange k), ← Fin.prod_univ_def,
    hprod_mono]
  refine sigmaY_eq_self_of_forall_isY F (hdIsY n) fun v hv => ?_
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun μ hμ => ?_)
  have hμeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  rw [hμeq]
  unfold hdCodeMono
  simp only [Finsupp.coe_finsetSum, Finsupp.coe_add, Finset.sum_apply, Pi.add_apply,
    Finsupp.single_apply]
  refine Nat.le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
  have hL0 : ∑ j : Fin hdAlpha, (if hdXLVar hn i j (c ⟨2 * i.val, by omega⟩) = v then r else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hne : hdXLVar hn i j (c ⟨2 * i.val, by omega⟩) ≠ v := fun h =>
        hdXLVar_isY_false hn i j (c ⟨2 * i.val, by omega⟩) (h ▸ hv)
      simp [hne]
  have hR0 : ∑ j : Fin hdAlpha, (if hdXRVar hn i j (c ⟨2 * i.val + 1, by omega⟩) = v then r else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hne : hdXRVar hn i j (c ⟨2 * i.val + 1, by omega⟩) ≠ v := fun h =>
        hdXRVar_isY_false hn i j (c ⟨2 * i.val + 1, by omega⟩) (h ▸ hv)
      simp [hne]
  omega

/-- Exact lower bound on the monomial-difference degree `(hdCodeMono c₂ - hdCodeMono c₁).degree`:
each differing half-block contributes `hdAlpha * r = 18 * r` distinct `x`-degree. -/
private theorem hdCodeMono_dist {n : ℕ} (hn : hdBlockSize ≤ n) (r : ℕ)
    (c₁ c₂ : Fin (2 * hdK n) → Fin hdW) :
    hammingDist c₁ c₂ * (hdAlpha * r) ≤ (hdCodeMono hn r c₂ - hdCodeMono hn r c₁).degree := by
  classical
  -- Evaluate `hdCodeMono hn r c` explicitly on any `hdXLVar` and `hdXRVar`
  have happly_L : ∀ (c : Fin (2 * hdK n) → Fin hdW) (i : Fin (hdK n)) (j : Fin hdAlpha) (a : Fin hdW),
      hdCodeMono hn r c (hdXLVar hn i j a) = if c ⟨2 * i.val, by omega⟩ = a then r else 0 := by
    intro c i j a
    unfold hdCodeMono
    simp only [Finsupp.coe_finsetSum, Finsupp.coe_add, Finset.sum_apply, Pi.add_apply,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · have hR0 : ∑ j' : Fin hdAlpha,
          (if hdXRVar hn i j' (c ⟨2 * i.val + 1, by omega⟩) = hdXLVar hn i j a then r else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          have hne := (hdXLVar_ne_hdXRVar hn i i j j' a (c ⟨2 * i.val + 1, by omega⟩)).symm
          simp [hne]
      rw [hR0, add_zero, Finset.sum_eq_single j]
      · by_cases heq : c ⟨2 * i.val, by omega⟩ = a
        · simp [heq]
        · have hne : hdXLVar hn i j (c ⟨2 * i.val, by omega⟩) ≠ hdXLVar hn i j a := fun h =>
            heq (hdXLVar_inj hn h).2.2
          simp [heq, hne]
      · intro j' _ hj'
        have hne : hdXLVar hn i j' (c ⟨2 * i.val, by omega⟩) ≠ hdXLVar hn i j a := fun h =>
          hj' (hdXLVar_inj hn h).2.1
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro i' _ hi'
      have hL0 : ∑ j' : Fin hdAlpha,
          (if hdXLVar hn i' j' (c ⟨2 * i'.val, by omega⟩) = hdXLVar hn i j a then r else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          have hne : hdXLVar hn i' j' (c ⟨2 * i'.val, by omega⟩) ≠ hdXLVar hn i j a := fun h =>
            hi' (hdXLVar_inj hn h).1
          simp [hne]
      have hR0 : ∑ j' : Fin hdAlpha,
          (if hdXRVar hn i' j' (c ⟨2 * i'.val + 1, by omega⟩) = hdXLVar hn i j a then r else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          have hne := (hdXLVar_ne_hdXRVar hn i i' j j' a (c ⟨2 * i'.val + 1, by omega⟩)).symm
          simp [hne]
      omega
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have happly_R : ∀ (c : Fin (2 * hdK n) → Fin hdW) (i : Fin (hdK n)) (j : Fin hdAlpha) (b : Fin hdW),
      hdCodeMono hn r c (hdXRVar hn i j b) = if c ⟨2 * i.val + 1, by omega⟩ = b then r else 0 := by
    intro c i j b
    unfold hdCodeMono
    simp only [Finsupp.coe_finsetSum, Finsupp.coe_add, Finset.sum_apply, Pi.add_apply,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · have hL0 : ∑ j' : Fin hdAlpha,
          (if hdXLVar hn i j' (c ⟨2 * i.val, by omega⟩) = hdXRVar hn i j b then r else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          have hne := hdXLVar_ne_hdXRVar hn i i j' j (c ⟨2 * i.val, by omega⟩) b
          simp [hne]
      rw [hL0, zero_add, Finset.sum_eq_single j]
      · by_cases heq : c ⟨2 * i.val + 1, by omega⟩ = b
        · simp [heq]
        · have hne : hdXRVar hn i j (c ⟨2 * i.val + 1, by omega⟩) ≠ hdXRVar hn i j b := fun h =>
            heq (hdXRVar_inj hn h).2.2
          simp [heq, hne]
      · intro j' _ hj'
        have hne : hdXRVar hn i j' (c ⟨2 * i.val + 1, by omega⟩) ≠ hdXRVar hn i j b := fun h =>
          hj' (hdXRVar_inj hn h).2.1
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro i' _ hi'
      have hL0 : ∑ j' : Fin hdAlpha,
          (if hdXLVar hn i' j' (c ⟨2 * i'.val, by omega⟩) = hdXRVar hn i j b then r else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          have hne := hdXLVar_ne_hdXRVar hn i' i j' j (c ⟨2 * i'.val, by omega⟩) b
          simp [hne]
      have hR0 : ∑ j' : Fin hdAlpha,
          (if hdXRVar hn i' j' (c ⟨2 * i'.val + 1, by omega⟩) = hdXRVar hn i j b then r else 0) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          have hne : hdXRVar hn i' j' (c ⟨2 * i'.val + 1, by omega⟩) ≠ hdXRVar hn i j b := fun h =>
            hi' (hdXRVar_inj hn h).1
          simp [hne]
      omega
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Map each differing coordinate `p : Fin (2 * hdK n)` and `j : Fin hdAlpha` injectively to a `Fin n` var
  let diffP := (Finset.univ : Finset (Fin (2 * hdK n))).filter fun p => c₁ p ≠ c₂ p
  let f : Fin (2 * hdK n) × Fin hdAlpha → Fin n := fun q =>
    let i : Fin (hdK n) := ⟨q.1.val / 2, by omega⟩
    if q.1.val % 2 = 0 then hdXLVar hn i q.2 (c₂ q.1)
    else hdXRVar hn i q.2 (c₂ q.1)
  have hfinj : Set.InjOn f ((diffP ×ˢ (Finset.univ : Finset (Fin hdAlpha)) : Finset _) : Set _) := by
    rintro ⟨p₁, j₁⟩ _ ⟨p₂, j₂⟩ _ heq
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · obtain ⟨hi, hj, _⟩ := hdXLVar_inj hn heq
      have hp : p₁ = p₂ := Fin.ext (by have := congrArg Fin.val hi; simp at this; omega)
      exact Prod.ext hp hj
    · exact absurd heq (hdXLVar_ne_hdXRVar hn _ _ _ _ _ _)
    · exact absurd heq.symm (hdXLVar_ne_hdXRVar hn _ _ _ _ _ _)
    · obtain ⟨hi, hj, _⟩ := hdXRVar_inj hn heq
      have hp : p₁ = p₂ := Fin.ext (by have := congrArg Fin.val hi; simp at this; omega)
      exact Prod.ext hp hj
  let hitVars := (diffP ×ˢ (Finset.univ : Finset (Fin hdAlpha))).image f
  have hhit_val : ∀ v ∈ hitVars, (hdCodeMono hn r c₂ - hdCodeMono hn r c₁) v = r := by
    intro v hv
    obtain ⟨⟨p, j⟩, hpj, rfl⟩ := Finset.mem_image.mp hv
    have hpne : c₁ p ≠ c₂ p := (Finset.mem_filter.mp (Finset.mem_product.mp hpj).1).2
    dsimp only [f]
    split_ifs with hpar
    · have hp_eq : (⟨2 * (p.val / 2), by omega⟩ : Fin (2 * hdK n)) = p :=
        Fin.ext (by dsimp only; omega)
      rw [Finsupp.tsub_apply, happly_L, happly_L, hp_eq]
      simp [hpne]
    · have hp_eq : (⟨2 * (p.val / 2) + 1, by omega⟩ : Fin (2 * hdK n)) = p :=
        Fin.ext (by dsimp only; omega)
      rw [Finsupp.tsub_apply, happly_R, happly_R, hp_eq]
      simp [hpne]
  have hdeg_eq : (hdCodeMono hn r c₂ - hdCodeMono hn r c₁).degree =
      ∑ v : Fin n, (hdCodeMono hn r c₂ - hdCodeMono hn r c₁) v := by
    rw [Finsupp.degree_eq_sum]
  rw [hdeg_eq]
  calc hammingDist c₁ c₂ * (hdAlpha * r)
      = (diffP.card * hdAlpha) * r := by unfold hammingDist diffP; ring
    _ = hitVars.card * r := by
        rw [Finset.card_image_of_injOn hfinj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = ∑ _v ∈ hitVars, r := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ v ∈ hitVars, (hdCodeMono hn r c₂ - hdCodeMono hn r c₁) v :=
        Finset.sum_congr rfl fun v hv => (hhit_val v hv).symm
    _ ≤ ∑ v : Fin n, (hdCodeMono hn r c₂ - hdCodeMono hn r c₁) v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Canonical shift degree `ℓ = (#Z * r) / 7` for `Lemma 23` / `Theorem 3`. -/
def hdEll (n d : ℕ) : ℕ := (2 * hdAlpha * hdW * hdK n * hdR n d) / 7

/-- **KST '16 Lemma 23 (`kst16_lemma23_core_sspDim_lb`):**
Over **every field `[Field F]`**, for every `n ≥ hdBlockSize` and `d ≥ n`, with `k = hdK n`,
`Z = 2 * hdAlpha * hdW * k = 36864 * k`, and `ℓ = hdEll n d`:
`2 ^ (17 * k) * Nat.choose (Z + ℓ) Z ≤ 2 * sspDim F (hdIsY n) k ℓ (hdCorePoly F hn d)`. -/
theorem kst16_lemma23_core_sspDim_lb {F : Type} [Field F] {n d : ℕ}
    (hn : hdBlockSize ≤ n) (hd : n ≤ d) :
    let k := hdK n
    let Z := 2 * hdAlpha * hdW * k
    let ℓ := hdEll n d
    2 ^ (17 * k) * Nat.choose (Z + ℓ) Z ≤ 2 * sspDim F (hdIsY n) k ℓ (hdCorePoly F hn d) := by
  classical
  have hpb := hdParams_bounds hn hd
  set k := hdK n
  set r := hdR n d
  set Zcard := 2 * hdAlpha * hdW * k
  set ℓ := hdEll n d
  have hk1 : 1 ≤ k := hpb.1
  have hr_ge : 20100 ≤ r := hpb.2.1
  obtain ⟨C, hCdist⟩ := kst16_claim25_open_ball_code hk1
  let Z := ZVars (hdIsY n)
  have hZcard : Z.card = Zcard := card_ZVars_hdIsY hn
  set dDist := (openBallRadius k + 1) * (hdAlpha * r)
  have h5R1 : k ≤ 5 * (openBallRadius k + 1) := by unfold openBallRadius; omega
  have hZ_le_ℓ : Zcard ≤ ℓ := by
    dsimp only [ℓ, hdEll]
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc Zcard * 7 = (2 * hdAlpha * hdW * k) * 7 := rfl
      _ ≤ (2 * hdAlpha * hdW * k) * r := Nat.mul_le_mul_left _ (by omega)
  have hdDist_le_ℓ : dDist ≤ ℓ := by
    dsimp only [dDist, ℓ, hdEll]
    have hR_le : openBallRadius k + 1 ≤ k := by unfold openBallRadius; omega
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (openBallRadius k + 1) * (hdAlpha * r) * 7
        ≤ k * (hdAlpha * r) * 7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR_le)
      _ = (7 * hdAlpha * k) * r := by ring
      _ ≤ (2 * hdAlpha * hdW * k) * r := by
          refine Nat.mul_le_mul_right r ?_
          calc 7 * hdAlpha * k = 7 * (hdAlpha * k) := by ring
            _ ≤ (2 * hdW) * (hdAlpha * k) := Nat.mul_le_mul_right _ (by unfold hdW; norm_num)
            _ = 2 * hdAlpha * hdW * k := by ring
  have hℓ_pos : 1 ≤ ℓ := by
    have : 1 ≤ Zcard := by unfold Zcard hdAlpha hdW; omega
    omega
  -- Prove `2 ^ (17 * k) * C(Z + ℓ - dDist, Z) ≤ C(Z + ℓ, Z)`
  have hbonf_ratio : 2 ^ (17 * k) * Nat.choose (Zcard + (ℓ - dDist)) Zcard ≤
      Nat.choose (Zcard + ℓ) Zcard := by
    have hrat := choose_ratio_ge_one_add_pow (n := Zcard) (ℓ := ℓ) (d := dDist) hℓ_pos hdDist_le_ℓ
    have h2pow_le : ((2 : ℝ) ^ (17 * k)) ≤ (1 + (Zcard : ℝ) / (ℓ : ℝ)) ^ dDist := by
      have hx0 : (0 : ℝ) ≤ (Zcard : ℝ) / (ℓ : ℝ) := by positivity
      have hx1 : (Zcard : ℝ) / (ℓ : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hℓ_pos)).mpr (by exact_mod_cast hZ_le_ℓ)
      have hexp_base := exp_half_le_one_add hx0 hx1
      have hℓ_le_R : (ℓ : ℝ) ≤ (Zcard : ℝ) * (r : ℝ) / 7 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self (Zcard * r) 7
      have hexp_ge : (12 * (k : ℝ)) ≤ (dDist : ℝ) * (((Zcard : ℝ) / (ℓ : ℝ)) / 2) := by
        have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
        have hZ_posR : (0 : ℝ) < (Zcard : ℝ) := Nat.cast_pos.mpr (by unfold Zcard hdAlpha hdW; omega)
        have h7_le : (7 : ℝ) / (r : ℝ) ≤ (Zcard : ℝ) / (ℓ : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hℓ_posR]
          have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 7)).mp hℓ_le_R
          linarith
        have hdDist_ge : (18 / 5 : ℝ) * (k : ℝ) * (r : ℝ) ≤ (dDist : ℝ) := by
          have h1 : (k : ℝ) ≤ 5 * ((openBallRadius k + 1 : ℕ) : ℝ) := by exact_mod_cast h5R1
          have h2 : (dDist : ℝ) = ((openBallRadius k + 1 : ℕ) : ℝ) * (18 * (r : ℝ)) := by
            dsimp only [dDist, hdAlpha]; push_cast; ring
          have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (18 / 5 : ℝ) * (r : ℝ) by positivity)
          linarith
        have h12 : (12 : ℝ) * (k : ℝ) ≤ ((18 / 5 : ℝ) * (k : ℝ) * (r : ℝ)) * (((7 : ℝ) / (r : ℝ)) / 2) := by
          have hr0 : (r : ℝ) ≠ 0 := by positivity
          have : ((18 / 5 : ℝ) * (k : ℝ) * (r : ℝ)) * (((7 : ℝ) / (r : ℝ)) / 2) = (63 / 5 : ℝ) * (k : ℝ) := by
            field_simp; ring
          linarith
        have hstep := mul_le_mul hdDist_ge (by linarith : ((7 : ℝ) / (r : ℝ)) / 2 ≤ ((Zcard : ℝ) / (ℓ : ℝ)) / 2)
          (by positivity) (by positivity)
        exact h12.trans hstep
      have h2_17_lt : (2 : ℝ) ^ 17 ≤ Real.exp 12 := by
        have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by
          have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 6
          simp [Finset.sum_range_succ, Nat.factorial] at h3
          norm_num at h3 ⊢; linarith
        calc (2 : ℝ) ^ 17
            ≤ (271 / 100 : ℝ) ^ 12 := by norm_num
          _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by positivity) he1 12
          _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
      calc (2 : ℝ) ^ (17 * k)
          = ((2 : ℝ) ^ 17) ^ k := by rw [pow_mul]
        _ ≤ (Real.exp 12) ^ k := pow_le_pow_left₀ (by positivity) h2_17_lt k
        _ = Real.exp (12 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp ((dDist : ℝ) * (((Zcard : ℝ) / (ℓ : ℝ)) / 2)) := Real.exp_le_exp.mpr hexp_ge
        _ = (Real.exp (((Zcard : ℝ) / (ℓ : ℝ)) / 2)) ^ dDist := by rw [Real.exp_nat_mul]
        _ ≤ (1 + (Zcard : ℝ) / (ℓ : ℝ)) ^ dDist := pow_le_pow_left₀ (Real.exp_pos _).le hexp_base dDist
    have hreal : ((2 ^ (17 * k) * Nat.choose (Zcard + (ℓ - dDist)) Zcard : ℕ) : ℝ) ≤
        (Nat.choose (Zcard + ℓ) Zcard : ℝ) := by
      push_cast
      exact (mul_le_mul_of_nonneg_right h2pow_le (Nat.cast_nonneg _)).trans hrat
    exact_mod_cast hreal
  -- Assemble Bonferroni over the `2 ^ (17 * k)` shifted cones
  let B : Fin (2 ^ (17 * k)) → Finset (Fin n →₀ ℕ) := fun idx =>
    (monosLE Z ℓ).image fun μ => μ + hdCodeMono hn r (C idx)
  have hBmem : ∀ idx : Fin (2 ^ (17 * k)), ∀ ν ∈ B idx,
      MvPolynomial.monomial ν (1 : F) ∈ sspSpace F (hdIsY n) k ℓ (hdCorePoly F hn d) := by
    intro idx ν hν
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hν
    let wY : Fin k → {v : Fin n // hdIsY n v} := fun i =>
      ⟨hdYVar hn i (C idx ⟨2 * i.val, by omega⟩) (C idx ⟨2 * i.val + 1, by omega⟩),
        hdYVar_isY_true hn i _ _⟩
    have hm := monomial_mul_sigmaY_ldv_mem_sspSpace F (hdIsY n) wY hμ (hdCorePoly F hn d)
    have hobs := hdCorePoly_ldv_y (F := F) (d := d) hn (C idx)
    change MvPolynomial.monomial μ (1 : F) *
        sigmaY F (hdIsY n) (ldv F (List.ofFn fun i => (wY i).1) (hdCorePoly F hn d)) ∈ _ at hm
    rw [hobs, MvPolynomial.monomial_mul_monomial, mul_one] at hm
    exact hm
  have hdim_ge : ((Finset.univ : Finset (Fin (2 ^ (17 * k)))).biUnion B).card ≤
      sspDim F (hdIsY n) k ℓ (hdCorePoly F hn d) := by
    refine card_le_sspDim_of_monomials_mem F (hdIsY n) k ℓ (hdCorePoly F hn d) _ fun ν hν => ?_
    obtain ⟨idx, _, hi⟩ := Finset.mem_biUnion.mp hν
    exact hBmem idx ν hi
  have hBcard : ∀ idx : Fin (2 ^ (17 * k)), (B idx).card = Nat.choose (Zcard + ℓ) Zcard := fun idx => by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), card_monosLE,
      Nat.choose_symm_add, hZcard]
  have hinter_le : ∀ a b : Fin (2 ^ (17 * k)), a ≠ b →
      (B a ∩ B b).card ≤ Nat.choose (Zcard + (ℓ - dDist)) Zcard := by
    intro a b hab
    have hdist : dDist ≤ (hdCodeMono hn r (C b) - hdCodeMono hn r (C a)).degree :=
      (Nat.mul_le_mul_right (hdAlpha * r) (hCdist a b hab)).trans (hdCodeMono_dist hn r (C a) (C b))
    have h19 := kst16_prop19_general_cone_intersection Z
      (hdCodeMono hn r (C a)) (hdCodeMono hn r (C b)) ℓ dDist hdist hdDist_le_ℓ
    rwa [hZcard] at h19
  have hbonf := bonferroni_biUnion_card_ge (Finset.univ : Finset (Fin (2 ^ (17 * k)))) B
  have hsum_B : ∑ idx : Fin (2 ^ (17 * k)), (B idx).card =
      2 ^ (17 * k) * Nat.choose (Zcard + ℓ) Zcard := by
    simp [hBcard]
  have hpair_sum : ∑ a : Fin (2 ^ (17 * k)), ∑ b ∈ Finset.univ.erase a, (B a ∩ B b).card ≤
      2 ^ (17 * k) * (2 ^ (17 * k) * Nat.choose (Zcard + (ℓ - dDist)) Zcard) := by
    calc ∑ a : Fin (2 ^ (17 * k)), ∑ b ∈ Finset.univ.erase a, (B a ∩ B b).card
        ≤ ∑ a : Fin (2 ^ (17 * k)), ∑ _b ∈ Finset.univ.erase a, Nat.choose (Zcard + (ℓ - dDist)) Zcard :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb =>
            hinter_le a b (Finset.mem_erase.mp hb).1.symm
      _ ≤ ∑ _a : Fin (2 ^ (17 * k)), ∑ _b : Fin (2 ^ (17 * k)), Nat.choose (Zcard + (ℓ - dDist)) Zcard :=
          Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum_of_subset (Finset.erase_subset a Finset.univ)
      _ = 2 ^ (17 * k) * (2 ^ (17 * k) * Nat.choose (Zcard + (ℓ - dDist)) Zcard) := by simp
  have hpair_le : ∑ a : Fin (2 ^ (17 * k)), ∑ b ∈ Finset.univ.erase a, (B a ∩ B b).card ≤
      2 ^ (17 * k) * Nat.choose (Zcard + ℓ) Zcard :=
    hpair_sum.trans (Nat.mul_le_mul_left (2 ^ (17 * k)) hbonf_ratio)
  rw [hsum_B] at hbonf
  change 2 ^ (17 * k) * Nat.choose (Zcard + ℓ) Zcard ≤ 2 * sspDim F (hdIsY n) k ℓ (hdCorePoly F hn d)
  omega

/-- **KST '16 Corollary 24 (`kst16_cor24_target_sspDim_lb`):**
By `Lemma 21` (`sspDim_mul_xPoly_eq`), multiplying `hdCorePoly F hn d` by the nonzero `Y`-free
monomial `X_0 ^ (d - hdDTilde n d)` preserves `sspDim` identically, so `hdTargetPoly F hn d`
inherits the full `Lemma 23` shifted-partial lower bound over **every field `[Field F]`**. -/
theorem kst16_cor24_target_sspDim_lb {F : Type} [Field F] {n d : ℕ}
    (hn : hdBlockSize ≤ n) (hd : n ≤ d) :
    let k := hdK n
    let Z := 2 * hdAlpha * hdW * k
    let ℓ := hdEll n d
    2 ^ (17 * k) * Nat.choose (Z + ℓ) Z ≤ 2 * sspDim F (hdIsY n) k ℓ (hdTargetPoly F hn d) := by
  have h0_false : ¬ hdIsY n ⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩ :=
    hdZero_isY_false hn
  let x0 : MvPolynomial (Fin n) F :=
    MvPolynomial.X ⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩
  have hx0_ne : x0 ^ (d - hdDTilde n d) ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  have hx0_free : ∀ v : Fin n, hdIsY n v → (x0 ^ (d - hdDTilde n d)).degreeOf v = 0 := by
    intro v hv
    have hne : (⟨0, by unfold hdBlockSize hdAlpha hdW at *; omega⟩ : Fin n) ≠ v := fun h =>
      h0_false (h ▸ hv)
    have h1 : x0.degreeOf v = 0 := by rw [MvPolynomial.degreeOf_X]; simp [hne.symm]
    induction (d - hdDTilde n d) with
    | zero => simp
    | succ m ih => rw [pow_succ]; have := MvPolynomial.degreeOf_mul_le v (x0 ^ m) x0; omega
  have heq := sspDim_mul_xPoly_eq F (hdIsY n) (hdK n) (hdEll n d)
    hx0_ne hx0_free (hdCorePoly F hn d)
  dsimp only
  unfold hdTargetPoly
  rw [heq]
  exact kst16_lemma23_core_sspDim_lb hn hd

/-- **KST '16 Theorem 3 (`kst16_theorem3_high_deg_homog_depth3_lb`):**
Over **every field `[Field F]`**, for every `n ≥ 1085440` and every `d ≥ n`, every homogeneous
depth-3 circuit `C : HomogSigmaPiSigma F n d` computing `hdTargetPoly F hn d` has top fan-in at
least `2 ^ (4 * (n / 1085440))` (`2 ^ Ω(n)`), independent of `d` — while `hdTargetPoly F hn d` is
explicitly computed by a width-`1024` `LayeredABP` of size `1048576 * d`. -/
theorem kst16_theorem3_high_deg_homog_depth3_lb {F : Type} [Field F] {n d : ℕ}
    (hn : hdBlockSize ≤ n) (hd : n ≤ d)
    (C : HomogSigmaPiSigma F n d) (hC : C.eval = hdTargetPoly F hn d) :
    2 ^ (4 * hdK n) ≤ C.size := by
  classical
  have hpb := hdParams_bounds hn hd
  set k := hdK n
  set r := hdR n d
  set Z := 2 * hdAlpha * hdW * k
  set ℓ := hdEll n d
  set t := (9 * r) / 50
  have hk1 : 1 ≤ k := hpb.1
  have hr_ge : 20100 ≤ r := hpb.2.1
  have ht_ge : 3618 ≤ t := by dsimp only [t]; omega
  have ht_pos : 1 ≤ t := by omega
  have hZ_pos : 1 ≤ Z := by unfold Z hdAlpha hdW; omega
  have hℓ_ge_Z : Z ≤ ℓ := by
    dsimp only [ℓ, hdEll]
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    exact Nat.mul_le_mul_left Z (by omega)
  have hℓ_pos : 1 ≤ ℓ := hZ_pos.trans hℓ_ge_Z
  -- Upper bound via `Lemma 22` (`homogSigmaPiSigma_sspDim_grouped_le`)
  have hub := homogSigmaPiSigma_sspDim_grouped_le F (k := k) (ℓ := ℓ) (hdIsY n) ht_pos C
  rw [hC, card_ZVars_hdIsY hn, ← Nat.add_assoc] at hub
  -- Lower bound via `Corollary 24`
  have hlb := kst16_cor24_target_sspDim_lb (F := F) hn hd
  set rBlk := (d + t - 1) / t
  have hcomb_nat : 2 ^ (17 * k) * Nat.choose (Z + ℓ) Z ≤
      2 * (C.size * (Nat.choose (max rBlk k) k * Nat.choose (Z + ℓ + k * t) Z)) :=
    hlb.trans (Nat.mul_le_mul_left 2 hub)
  have hcomb : (2 : ℝ) ^ (17 * k) * (Nat.choose (Z + ℓ) Z : ℝ) ≤
      2 * (C.size : ℝ) * (Nat.choose (max rBlk k) k : ℝ) * (Nat.choose (Z + ℓ + k * t) Z : ℝ) := by
    have hcast : ((2 ^ (17 * k) * Nat.choose (Z + ℓ) Z : ℕ) : ℝ) ≤
        ((2 * (C.size * (Nat.choose (max rBlk k) k * Nat.choose (Z + ℓ + k * t) Z)) : ℕ) : ℝ) := by
      exact_mod_cast hcomb_nat
    push_cast at hcast; linarith
  -- Bound 1: `rBlk ≤ 302 * k`, hence `C(max rBlk k, k) ≤ 2 ^ (10 * k)`
  have hd_lt : d < 54 * k * (r + 1) := by
    have hdm := Nat.div_add_mod d (3 * hdAlpha * k)
    have hmod := Nat.mod_lt d (show 0 < 3 * hdAlpha * k by unfold hdAlpha; omega)
    have h54 : 3 * hdAlpha * k = 54 * k := by unfold hdAlpha; ring
    have hmul : 54 * k * (r + 1) = 3 * hdAlpha * k * r + 3 * hdAlpha * k := by rw [h54]; ring
    have hr_eq : r = d / (3 * hdAlpha * k) := rfl
    rw [hr_eq] at hmul ⊢
    omega
  have hrBlk_le : rBlk ≤ 302 * k := by
    dsimp only [rBlk]
    rw [Nat.div_le_iff_le_mul_add_pred ht_pos]
    have ht_lo : 9 * r ≤ 50 * t + 49 := by
      have := Nat.div_add_mod (9 * r) 50
      have := Nat.mod_lt (9 * r) (by norm_num : 0 < 50)
      dsimp only [t]; omega
    have h54t : 54 * (r + 1) ≤ 302 * t := by omega
    have hmul := Nat.mul_le_mul_left k h54t
    have h1 : k * (54 * (r + 1)) = 54 * k * (r + 1) := by ring
    have h2 : k * (302 * t) = 302 * k * t := by ring
    have hcomm : 302 * k * t = t * (302 * k) := Nat.mul_comm _ _
    omega
  have hmax_le : max rBlk k ≤ 302 * k := max_le hrBlk_le (by omega)
  have hchoose_le : (Nat.choose (max rBlk k) k : ℝ) ≤ (2 : ℝ) ^ (10 * k) := by
    have h1 := choose_le_exp_mul_div_pow (r := max rBlk k) (k := k) hk1
    have hbase : Real.exp 1 * ((max rBlk k : ℕ) : ℝ) / (k : ℝ) ≤ 1024 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk1)]
      have he1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hmR : ((max rBlk k : ℕ) : ℝ) ≤ 302 * (k : ℝ) := by exact_mod_cast hmax_le
      calc Real.exp 1 * ((max rBlk k : ℕ) : ℝ)
          ≤ (272 / 100 : ℝ) * (302 * (k : ℝ)) :=
            mul_le_mul he1.le hmR (Nat.cast_nonneg _) (by positivity)
        _ ≤ 1024 * (k : ℝ) := by linarith
    calc (Nat.choose (max rBlk k) k : ℝ)
        ≤ (Real.exp 1 * ((max rBlk k : ℕ) : ℝ) / (k : ℝ)) ^ k := h1
      _ ≤ (1024 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = (2 : ℝ) ^ (10 * k) := by rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_mul]
  -- Bound 2: `C(Z + ℓ + k * t, Z) ≤ 4 ^ k * C(Z + ℓ, Z)`
  have hshift_le : (Nat.choose (Z + ℓ + k * t) Z : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (Nat.choose (Z + ℓ) Z : ℝ) := by
    have h1 := choose_add_le_exp_mul (n := Z) (ℓ := ℓ) (m := k * t) hℓ_pos
    have hexp_le : ((k * t : ℕ) : ℝ) * (Z : ℝ) / (ℓ : ℝ) ≤ (13 / 10 : ℝ) * (k : ℝ) := by
      push_cast
      rw [div_le_iff₀ (Nat.cast_pos.mpr hℓ_pos)]
      have hℓ_lo : (Z : ℝ) * (r : ℝ) / 7 - 1 ≤ (ℓ : ℝ) := by
        have hdm := Nat.div_add_mod (Z * r) 7
        have hmod := Nat.mod_lt (Z * r) (by norm_num : 0 < 7)
        have hnat : Z * r ≤ 7 * ℓ + 6 := by
          have hℓ_eq : ℓ = (Z * r) / 7 := rfl
          rw [hℓ_eq]; omega
        have hR : (Z : ℝ) * (r : ℝ) ≤ 7 * (ℓ : ℝ) + 6 := by exact_mod_cast hnat
        linarith
      have hℓ_lo2 : (Z : ℝ) * (r : ℝ) / (701 / 100 : ℝ) ≤ (ℓ : ℝ) := by
        have hZr_ge : (Z : ℝ) * (r : ℝ) ≥ 700000000 := by
          have h1' : 36864 ≤ Z := by unfold Z hdAlpha hdW; omega
          have h2' : 36864 * 20100 ≤ Z * r := Nat.mul_le_mul h1' hr_ge
          have h3' : 700000000 ≤ Z * r := by omega
          exact_mod_cast h3'
        linarith
      have ht_hi : (t : ℝ) ≤ (9 / 50 : ℝ) * (r : ℝ) := by
        have hnat : 50 * t ≤ 9 * r := by
          have := Nat.div_mul_le_self (9 * r) 50; dsimp only [t]; omega
        have hR : 50 * (t : ℝ) ≤ 9 * (r : ℝ) := by exact_mod_cast hnat
        linarith
      have hlhs : (k : ℝ) * (t : ℝ) * (Z : ℝ) ≤ (9 / 50 : ℝ) * (k : ℝ) * ((Z : ℝ) * (r : ℝ)) := by
        have := mul_le_mul_of_nonneg_left ht_hi (Nat.cast_nonneg k)
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg Z)
        linarith
      have hrhs : (9 / 50 : ℝ) * (k : ℝ) * ((Z : ℝ) * (r : ℝ)) ≤ (13 / 10 : ℝ) * (k : ℝ) * (ℓ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hℓ_lo2 (show (0 : ℝ) ≤ (13 / 10 : ℝ) * (k : ℝ) by positivity)
        have hcoeff : (9 / 50 : ℝ) ≤ (13 / 10 : ℝ) / (701 / 100 : ℝ) := by norm_num
        have hstep := mul_le_mul_of_nonneg_right hcoeff
          (show (0 : ℝ) ≤ (k : ℝ) * ((Z : ℝ) * (r : ℝ)) by positivity)
        have heq : (13 / 10 : ℝ) * (k : ℝ) * ((Z : ℝ) * (r : ℝ) / (701 / 100 : ℝ)) =
            (13 / 10 : ℝ) / (701 / 100 : ℝ) * ((k : ℝ) * ((Z : ℝ) * (r : ℝ))) := by ring
        linarith
      exact hlhs.trans hrhs
    have he13 : Real.exp (13 / 10 : ℝ) ≤ 4 := by
      have he1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow10 : (Real.exp (13 / 10 : ℝ)) ^ 10 ≤ (4 : ℝ) ^ 10 := by
        rw [← Real.exp_nat_mul, show (10 : ℕ) * (13 / 10 : ℝ) = (13 : ℕ) * 1 by norm_num,
          Real.exp_nat_mul]
        calc (Real.exp 1) ^ 13
            ≤ (272 / 100 : ℝ) ^ 13 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 13
          _ ≤ (4 : ℝ) ^ 10 := by norm_num
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 10 ≠ 0)
      linarith
    have hexp_pow : Real.exp (((k * t : ℕ) : ℝ) * (Z : ℝ) / (ℓ : ℝ)) ≤ (2 : ℝ) ^ (2 * k) := by
      calc Real.exp (((k * t : ℕ) : ℝ) * (Z : ℝ) / (ℓ : ℝ))
          ≤ Real.exp ((13 / 10 : ℝ) * (k : ℝ)) := Real.exp_le_exp.mpr hexp_le
        _ = (Real.exp (13 / 10 : ℝ)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le he13 k
        _ = (2 : ℝ) ^ (2 * k) := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_pow (Nat.cast_nonneg _))
  -- Cancel `C(Z + ℓ, Z) > 0` and conclude `2 ^ (4 * k) ≤ C.size`
  have hch_pos : (0 : ℝ) < (Nat.choose (Z + ℓ) Z : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfinal_R : (2 : ℝ) ^ (17 * k) * (Nat.choose (Z + ℓ) Z : ℝ) ≤
      (2 * (C.size : ℝ) * (2 : ℝ) ^ (12 * k)) * (Nat.choose (Z + ℓ) Z : ℝ) := by
    calc (2 : ℝ) ^ (17 * k) * (Nat.choose (Z + ℓ) Z : ℝ)
        ≤ 2 * (C.size : ℝ) * (Nat.choose (max rBlk k) k : ℝ) * (Nat.choose (Z + ℓ + k * t) Z : ℝ) := hcomb
      _ ≤ 2 * (C.size : ℝ) * (2 : ℝ) ^ (10 * k) * ((2 : ℝ) ^ (2 * k) * (Nat.choose (Z + ℓ) Z : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hchoose_le (show (0 : ℝ) ≤ 2 * (C.size : ℝ) by positivity)
          exact mul_le_mul h1 hshift_le (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (C.size : ℝ) * (2 : ℝ) ^ (12 * k)) * (Nat.choose (Z + ℓ) Z : ℝ) := by
          rw [show (2 : ℝ) ^ (12 * k) = (2 : ℝ) ^ (10 * k) * (2 : ℝ) ^ (2 * k) by
            rw [← pow_add, show 10 * k + 2 * k = 12 * k by ring]]
          ring
  have hcancel : (2 : ℝ) ^ (17 * k) ≤ 2 * (C.size : ℝ) * (2 : ℝ) ^ (12 * k) :=
    le_of_mul_le_mul_right hfinal_R hch_pos
  have hpow_nat : 2 ^ (17 * k) ≤ 2 * C.size * 2 ^ (12 * k) := by exact_mod_cast hcancel
  have hsplit : 2 ^ (17 * k) = 2 * 2 ^ (5 * k - 1) * 2 ^ (12 * k) := by
    have h1 : 1 + (5 * k - 1) + 12 * k = 17 * k := by omega
    calc 2 ^ (17 * k) = 2 ^ (1 + (5 * k - 1) + 12 * k) := by rw [h1]
      _ = 2 * 2 ^ (5 * k - 1) * 2 ^ (12 * k) := by rw [pow_add, pow_add, pow_one]
  rw [hsplit] at hpow_nat
  have h1 : 2 ^ (5 * k - 1) ≤ C.size := by
    have hpos : 0 < 2 * 2 ^ (12 * k) := by positivity
    have hcomm1 : 2 * 2 ^ (5 * k - 1) * 2 ^ (12 * k) = 2 ^ (5 * k - 1) * (2 * 2 ^ (12 * k)) := by ring
    have hcomm2 : 2 * C.size * 2 ^ (12 * k) = C.size * (2 * 2 ^ (12 * k)) := by ring
    rw [hcomm1, hcomm2] at hpow_nat
    exact Nat.le_of_mul_le_mul_right hpow_nat hpos
  exact (Nat.pow_le_pow_right (by norm_num) (by omega : 4 * k ≤ 5 * k - 1)).trans h1

/-- Complete **Theorem 3 High-Degree Homogeneous Depth-3 & `LayeredABP` Package
(`kst16_theorem3_high_deg_abp_package`):**
Over **every field `[Field F]`**, for every `n ≥ 1085440` and every `d ≥ n`, there exists an
explicit `n`-variate polynomial `f = hdTargetPoly F hn d` that is:
1. homogeneous of exact degree `d`,
2. computed by a width-`1024`, `d`-layer `LayeredABP` of edge size `1048576 * d` (`poly(n, d)`),
3. yet requires size at least `2 ^ (4 * (n / 1085440))` (`2 ^ Ω(n)`) for every homogeneous
   depth-3 circuit `HomogSigmaPiSigma F n d`. -/
theorem kst16_theorem3_high_deg_abp_package (F : Type) [Field F] {n d : ℕ}
    (hn : hdBlockSize ≤ n) (hd : n ≤ d) :
    (hdTargetPoly F hn d).IsHomogeneous d ∧
    (∃ A : LayeredABP F n hdW d,
      A.eval ⟨0, by unfold hdW; omega⟩ ⟨0, by unfold hdW; omega⟩ = hdTargetPoly F hn d ∧
      A.size = d * (hdW * hdW)) ∧
    (∀ C : HomogSigmaPiSigma F n d, C.eval = hdTargetPoly F hn d → 2 ^ (4 * hdK n) ≤ C.size) :=
  ⟨hdTargetPoly_isHomogeneous F hn hd, hdTargetPoly_layeredABP F hn hd,
    fun C hC => kst16_theorem3_high_deg_homog_depth3_lb hn hd C hC⟩

end Theorem3

end PNP.KST16AlmostCubicAndHighDegLBTheorem
